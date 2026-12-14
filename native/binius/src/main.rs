//! Historical Binius64 experiments. Use only the bundled public examples.
mod edwards;
mod field;
mod migration;
mod zero_remainder;

use anyhow::{Context, Result, bail, ensure};
use binius_circuits::bignum::BigUint as Nat;
use binius_core::{ValueVec, Word};
use binius_frontend::{Circuit, CircuitBuilder, CircuitStat, Wire};
use binius_hash::StdHashSuite;
use binius_prover::{OptimalPackedB128, zk_config::ZKProver};
use binius_transcript::{ProverTranscript, VerifierTranscript};
use binius_verifier::config::StdChallenger;
use edwards::{Coordinates, digest_words, fixed_base};
use field::{Field, Reduction};
use migration::Intent;
use serde_json::{Value, json};
use sha2::{Digest, Sha512};
use std::{fs, time::Instant};

type Verifier = binius_verifier::zk_config::ZKVerifier<StdHashSuite>;

// RFC 8032 section 7.1, TEST 1, 2, 3, 1024 and SHA(abc). No wallet-input interface.
const RFC: [(&str, &str); 5] = [
    (
        "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
        "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
    ),
    (
        "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
        "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
    ),
    (
        "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
        "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
    ),
    (
        "f5e5767cf153319517630f226876b86c8160cc583bc013744c6bf255f5cc0ee5",
        "278117fc144c72340f67d0f2316e8386ceffbf2b2428c9c51fef7c597f1d426e",
    ),
    (
        "833fe62409237b9d62ec77587520911e9a759cec1d19755b7da901b96dca3d42",
        "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf",
    ),
];

#[derive(PartialEq, Copy, Clone)]
enum Task {
    Rfc,
    Root,
    Digest,
}

struct Instance {
    circuit: Circuit,
    private: Vec<Wire>,
    public: Vec<Wire>,
}

/// The upstream PoKoS labels are right-padded with zero bytes to exactly 32 bytes.
fn anza_block(b: &CircuitBuilder, label: &[u8], root: &[Wire]) -> [Wire; 8] {
    let mut tag = [0u8; 32];
    tag[..label.len()].copy_from_slice(label);
    let mut message: Vec<_> = words(&tag, true)
        .into_iter()
        .map(|w| b.add_constant_64(w))
        .collect();
    message.extend_from_slice(root);
    binius_circuits::sha512::sha512_fixed(b, &message, 64)
}

fn build(task: Task, width: usize, coords: Coordinates) -> Instance {
    let b = CircuitBuilder::new();
    let f = Field::new(
        &b,
        if task == Task::Digest {
            Reduction::Relation
        } else {
            Reduction::Zero
        },
    );
    let key = Nat::new_inout(&b, 4);
    let inputs = Nat::new_witness(&b, 4).limbs;
    let mut extra_public = Vec::new();
    let raw = if task == Task::Root {
        let committed = Nat::new_inout(&b, 8);
        for (computed, &expected) in anza_block(&b, b"ed25519-pokos/commit/v1", &inputs)
            .into_iter()
            .zip(&committed.limbs)
        {
            b.assert_eq("Anza root commitment", computed, expected);
        }
        extra_public.extend(committed.limbs);
        let derived = anza_block(&b, b"ed25519-pokos/derive-sk/v1", &inputs);
        digest_words(&b, &derived[..4])
    } else {
        digest_words(&b, &inputs)
    };

    fixed_base(&f, &raw, width, coords, &key);
    if task == Task::Digest {
        let msg = Nat::new_inout(&b, 4);
        let hx = Nat::new_inout(&b, 8);
        let data = [msg.limbs.clone(), inputs.clone()].concat();
        let hash = binius_circuits::sha512::sha512_fixed(&b, &data, 64);
        for (wire, expected) in hash.into_iter().zip(&hx.limbs) {
            b.assert_eq("R_det message/seed hash", wire, *expected);
        }
        extra_public.extend(msg.limbs);
        extra_public.extend(hx.limbs);
    }

    Instance {
        circuit: b.build(),
        private: inputs,
        public: [key.limbs, extra_public].concat(),
    }
}
fn words(bytes: &[u8], big_endian: bool) -> Vec<u64> {
    bytes
        .chunks_exact(8)
        .map(|w| {
            let w = w.try_into().unwrap();
            if big_endian {
                u64::from_be_bytes(w)
            } else {
                u64::from_le_bytes(w)
            }
        })
        .collect()
}

fn populate(instance: &Instance, private: &[u64], public: &[u64]) -> Result<ValueVec> {
    let mut w = instance.circuit.new_witness_filler();
    for (wires, values) in [(&instance.private, private), (&instance.public, public)] {
        ensure!(wires.len() == values.len(), "fixture shape");
        for (&wire, &value) in wires.iter().zip(values) {
            w[wire] = Word(value);
        }
    }
    instance.circuit.populate_wire_witness(&mut w)?;
    Ok(w.into_value_vec())
}

fn ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.0
}

fn verify(v: &Verifier, public: &[Word], message: Option<&[u8]>, proof: Vec<u8>) -> Result<()> {
    let mut transcript = VerifierTranscript::new(StdChallenger::default(), proof);
    if let Some(msg) = message {
        v.verify_sig(public, msg, &mut transcript)?;
    } else {
        v.verify(public, &mut transcript)?;
    }
    transcript.finalize()?;
    Ok(())
}

// Wire files put the compressed key last, like the other backends.
// Inside Binius64 the four little-endian key words come first.
fn statement(task: Task, data: &[u8]) -> Result<(Vec<Word>, Option<Vec<u8>>)> {
    ensure!(
        data.len()
            == match task {
                Task::Root => 96,
                Task::Rfc => 32,
                Task::Digest => 128,
            },
        "public byte count"
    );
    let (other, pk) = data.split_at(data.len() - 32);
    let mut y: [u8; 32] = pk.try_into()?;
    y[31] &= 127;
    let y = num_bigint::BigUint::from_bytes_le(&y);
    let p = field::prime();
    ensure!(
        y < p && (pk[31] < 128 || (y != 1u8.into() && y + 1u8 != p)),
        "noncanonical key"
    );
    let public = [words(pk, false), words(other, true)]
        .concat()
        .into_iter()
        .map(Word)
        .collect();
    let message = if task == Task::Digest {
        None
    } else {
        let relation: &[u8] = if task == Task::Root {
            b"anza-commit-derive-ed25519-v1"
        } else {
            b"rfc8032-full-v1"
        };
        Some(
            Intent {
                genesis: [17; 32],
                program: [18; 32],
                old_key: pk.try_into()?,
                nonce: 7,
                expires_at_slot: 12000,
                suite: 65535,
                new_key: &[19; 64],
            }
            .encode(relation)?,
        )
    };
    Ok((public, message))
}

fn fixture(task: Task, index: usize) -> Result<(Vec<u8>, Vec<u8>)> {
    ensure!((1..=5).contains(&index));
    if task == Task::Root {
        let v: Value = serde_json::from_str(
            include_str!("../../roots.jsonl")
                .lines()
                .nth(index - 1)
                .context("fixture")?,
        )?;
        let get = |k: &str| hex::decode(v[k].as_str().unwrap());
        return Ok((
            get("root")?,
            [get("commitment")?, get("public_key")?].concat(),
        ));
    }
    let (s, k) = RFC[index - 1];
    let seed = hex::decode(s)?;
    let mut data = Vec::new();
    if task == Task::Digest {
        let m = [0u8; 32];
        data.extend(m);
        data.extend(Sha512::new().chain_update(m).chain_update(&seed).finalize());
    }
    data.extend(hex::decode(k)?);
    Ok((seed, data))
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    ensure!(
        args.len() == 3 || args.len() == 4,
        "PROFILE WIDTH prove INDEX | PROFILE WIDTH verify"
    );
    let (task, coords) = match args[0].as_str() {
        "root" => (Task::Root, Coordinates::OddTorsionFree),
        "root-coset" => (Task::Root, Coordinates::Odd),
        "rfc" => (Task::Rfc, Coordinates::OddTorsionFree),
        "rfc-coset" => (Task::Rfc, Coordinates::Odd),
        "rfc-unsigned" => (Task::Rfc, Coordinates::UnsignedTorsionFree),
        "digest-coset" => (Task::Digest, Coordinates::Odd),
        _ => bail!("unknown profile"),
    };
    let width: usize = args[1].parse()?;
    ensure!(
        match task {
            Task::Root | Task::Digest => width == 5,
            Task::Rfc => (3..=6).contains(&width),
        },
        "unsupported width"
    );
    let t = Instant::now();
    let instance = build(task, width, coords);
    let build_ms = ms(t);
    let stats = CircuitStat::collect(&instance.circuit);
    let t = Instant::now();
    let verifier = Verifier::setup(instance.circuit.constraint_system().clone(), 3)?;
    let verifier_setup_ms = ms(t);
    if args[2] == "verify" {
        ensure!(args.len() == 3);
        let (public, msg) = statement(task, &fs::read("public.bin")?)?;
        let proof = fs::read("proof.bin")?;
        let t = Instant::now();
        verify(&verifier, &public, msg.as_deref(), proof)?;
        println!(
            "{}",
            json!({"verified":true,"verify_ms":ms(t),"verifier_setup_ms":verifier_setup_ms})
        );
        return Ok(());
    }
    ensure!(args[2] == "prove" && args.len() == 4);
    let index = args[3].parse()?;
    let (seed, data) = fixture(task, index)?;
    let (public, msg) = statement(task, &data)?;
    let inputs = public.iter().map(|w| w.0).collect::<Vec<_>>();
    let t = Instant::now();
    let w = populate(&instance, &words(&seed, true), &inputs)?;
    let witness_ms = ms(t);
    instance.circuit.constraint_system().verify(&w)?;
    let t = Instant::now();
    let prover = ZKProver::<OptimalPackedB128, StdHashSuite>::setup(&verifier)?;
    let prover_setup_ms = ms(t);
    let t = Instant::now();
    let mut tr = ProverTranscript::new(StdChallenger::default());
    if let Some(m) = msg.as_deref() {
        prover.prove_sig(&w, m, &mut rand::rng(), &mut tr)?
    } else {
        prover.prove(&w, &mut rand::rng(), &mut tr)?
    }
    let proof = tr.finalize();
    let prove_ms = ms(t);
    let copy = proof.clone();
    let t = Instant::now();
    verify(&verifier, &public, msg.as_deref(), copy)?;
    let verify_ms = ms(t);
    fs::write("proof.bin", &proof)?;
    fs::write("public.bin", data)?;
    println!(
        "{}",
        json!({"profile":args[0],"fixture":index,"width":width,"proof_bytes":proof.len(),"build_ms":build_ms,
        "witness_ms":witness_ms,"verifier_setup_ms":verifier_setup_ms,"prover_setup_ms":prover_setup_ms,
        "prove_ms":prove_ms,"verify_ms":verify_ms,"imul":stats.n_imul_constraints,"and":stats.n_and_constraints,
        "bmul":stats.n_bmul_constraints,"public_words":stats.n_inout,"verified":true})
    );
    Ok(())
}
