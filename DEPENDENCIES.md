# Tools and measured versions

| Component | Version or configuration | Use |
| --- | --- | --- |
| Lean | leanprover/lean4:v4.17.0, bundled Std library | Check both formal files. There are no third-party Lean packages. |
| Python | Python 3.10 or later, standard library only | Read JSONL, pair observations, compute medians and check integer carry bounds. |
| TeX | Tectonic 0.17.0, XeTeX | Build the paper from its TeX source. The first build needs the TeX bundle or an existing bundle cache. |
| Classical estimate reproduction | Rust and Cargo, p3-security 0.8.0, transitive versions in [Cargo.lock](scripts/security/Cargo.lock) | Evaluate the compact parameters without a prover. |
| Historical native experiments | Rust 1.98.1, Plonky3 0.8.0, Binius64 and WHIR profiles specified per experiment | Use the [native guide](native/README.md) for executable profiles. |

The [native builder](native/build.py) needs Python 3.12+, Rust with Cargo, a linker and POSIX patch. See the [Plonky3 lockfile](native/plonky3/Cargo.lock), [Binius64 Git revision](native/binius/Cargo.toml) and [WHIR patch and licenses](native/whir/README.md). Builds fetch public dependencies unless the cache is complete and `--offline` is set. No checkout of the original research workspace is needed.

Tectonic includes the input name in the PDF identifier. To reproduce the exact bytes of the v0.2.0 PDF, use the original job name in a temporary directory with the pinned toolchain and TeX bundle.

```sh
mkdir -p build
work=$(mktemp -d)
cp paper/ed25519-pokos.tex "$work/ed25519.tex"
TZ=UTC SOURCE_DATE_EPOCH=1796688000 tectonic --outdir "$work" "$work/ed25519.tex"
mv "$work/ed25519.pdf" build/ed25519-pokos.pdf
cmp paper/ed25519-pokos.pdf build/ed25519-pokos.pdf
```

[Measured native profiles](measurements/README.md) · [RFC environments](measurements/rfc/README.md)
