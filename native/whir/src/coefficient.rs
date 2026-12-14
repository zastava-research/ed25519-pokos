use super::*;
#[path = "public_io.rs"]
mod public_io;

use p3_challenger::FieldChallenger;
use p3_commit::MultilinearPcs;
use p3_field::{BasedVectorSpace, Field};
use p3_matrix::Matrix;
use p3_multilinear_util::{point::Point, poly::Poly};
use p3_whir::{
    parameters::{FoldingFactor, ProtocolParameters, SecurityAssumption},
    pcs::zk::{HidingWhirPcs, ZkParameters, ZkWhirConfig},
};
use serde::{Deserialize, Serialize};

type Tree = ValMmcs;
type Engine = HidingWhirPcs<Challenge, Val, Radix2DitParallel<Val>, Tree, Challenger, StdRng>;
type Cap = <Engine as MultilinearPcs<Challenge, Challenger>>::Commitment;
type Opening = <Engine as MultilinearPcs<Challenge, Challenger>>::Proof;

const D: usize = 8;

#[derive(Clone, Copy)]
struct Settings {
    bits: usize,
    log_rate: usize,
    fold: usize,
    mask_rate: usize,
    mask_len: usize,
}

impl Settings {
    fn engine(self, vars: usize) -> Engine {
        let config = ZkWhirConfig::new(
            vars,
            ProtocolParameters {
                security_level: self.bits,
                pow_bits: 0,
                round_log_inv_rates: vec![],
                folding_factor: FoldingFactor::Constant(self.fold),
                soundness_type: SecurityAssumption::UniqueDecoding,
                starting_log_inv_rate: self.log_rate,
            },
            ZkParameters {
                ell_zk: self.mask_len,
                mask_log_inv_rate: self.mask_rate,
            },
        )
        .expect("supported HVZK-WHIR profile");
        Engine::new(
            config,
            Radix2DitParallel::default(),
            Tree::new(LeafHash, NodeHash, 0, StdRng::from_rng(&mut rand::rng())),
            StdRng::from_rng(&mut rand::rng()),
        )
    }
}

#[derive(Clone, Copy)]
struct Prefix([u8; 64]);

impl Prefix {
    fn bind(&self, label: &[u8], data: &[u8]) -> Self {
        Self(sha512_parts(&[
            b"Zastava/hvzk-whir-coeff/v1\0",
            &self.0,
            &(label.len() as u64).to_le_bytes(),
            label,
            &(data.len() as u64).to_le_bytes(),
            data,
        ]))
    }
    fn challenger(&self, label: &[u8]) -> Challenger {
        Challenger::new(HashChallenger::new(
            self.bind(label, &[]).0.to_vec(),
            ByteHash,
        ))
    }
    fn draw(&self, label: &[u8]) -> Challenge {
        self.challenger(label).sample_algebra_element()
    }
}

fn base_bytes(values: &[Val]) -> Vec<u8> {
    values
        .iter()
        .flat_map(|x| x.as_canonical_u32().to_le_bytes())
        .collect()
}
fn ext_bytes(values: &[Challenge]) -> Vec<u8> {
    values
        .iter()
        .flat_map(|x| base_bytes(x.as_basis_coefficients_slice()))
        .collect()
}
fn bits(n: usize) -> usize {
    assert!(n.is_power_of_two());
    n.ilog2() as usize
}
fn subset_sums(table: &mut [Val], stride: usize) {
    let mut half = stride;
    while half < table.len() {
        for block in table.chunks_exact_mut(2 * half) {
            let (left, right) = block.split_at_mut(half);
            for (dst, src) in right.iter_mut().zip(left) {
                *dst += *src;
            }
        }
        half *= 2;
    }
}

fn column_claim(values: &[Challenge], address: &[Challenge]) -> Challenge {
    let mut t = values.to_vec();
    t.resize(1 << address.len(), Challenge::ZERO);
    for r in address.iter().rev() {
        for i in 0..t.len() / 2 {
            t[i] = t[2 * i] + *r * (t[2 * i + 1] - t[2 * i]);
        }
        t.truncate(t.len() / 2);
    }
    t[0]
}

#[path = "boolean.rs"]
pub(super) mod boolean;
