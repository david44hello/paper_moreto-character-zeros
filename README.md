# Moretó's (2021) conjecture on character-table zeros: Part I proven, Part II disproven

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v3` (December 20, 2026; 21 pages — Page-1 Lean verification summary update, mathematics and Lean source unchanged; first version December 6, 2026)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25459315](https://doi.org/10.5281/zenodo.25459315) · [Zenodo (all versions): 10.5281/zenodo.24889286](https://doi.org/10.5281/zenodo.24889286) · [Hexagon Math: 2612.00628](https://hexagonmath.org/2612.00628) · [Timestamp proofs on `main`](https://github.com/david44hello/paper_moreto-character-zeros/tree/main/timestamps)  
**Lean 4 formalization & Palomar registration:** [`v2.00/lean`](https://github.com/david44hello/paper_moreto-character-zeros/tree/v2.00/lean) · [`PALOMAR-2026-12-07-000021` (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000021&version=1)

## Abstract

For a finite group G, let m(G) denote the maximum number of zeros in a row of its character table. Extending Landau's theorem and Burnside's zero theorem, Moretó and Sangroniz (2004) conjectured that for finite solvable groups, both the Fitting index |G : F(G)| and the derived length are bounded in terms of m(G). Moretó (2021) proved that |G : F_8(G)| (where F_8(G) is the eighth Fitting subgroup) is bounded in terms of m(G) for all finite groups, and conjectured in two parts that |G : F(G)| is always bounded in terms of m(G) and that |G| itself is bounded whenever F(G) is nonabelian.

We completely resolve Moretó's (2021) conjecture — proving the first part and disproving the second — and thereby settle the Fitting-index clause of the 2004 Moretó–Sangroniz conjecture for all finite groups. First, we prove that |G : F(G)| is bounded purely in terms of m(G) for every finite group, breaking past the classical F_8(G) large-orbit barrier via a p-ary tree 2-coloring lemma and a coprime normal-closure stabilizer theorem. Second, we disprove the second part by constructing infinite families of finite solvable Frobenius groups with nonabelian Fitting subgroup, unbounded order, and constant m(G) (as small as 6). We also show that even the central index |G : Z(F(G))| can grow without bound at constant m(G) = 62, using 2-adic ring extensions and a quadratic-form parity obstruction. Finally, we prove that bounded derived length of F(G) guarantees a normal abelian subgroup of index bounded in terms of m(G) and dl(F(G)). We also establish a doubly logarithmic derived-length lower bound ⌈log_2 log_2(m(G) + 2)⌉ along m(G) = 2^d - 2 (d odd prime) via skew-power-series Frobenius groups, leaving as the main open question whether the derived length of F(G) is bounded in terms of m(G). These results are verified in Lean.

## Lean 4 Formalization & Palomar Registration

- **Palomar Registry Entry (`PALOMAR-2026-12-07-000021`, version 1):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000021&version=1 (registered snapshot: tag [`v2.03`](https://github.com/david44hello/paper_moreto-character-zeros/tree/v2.03), commit `d724ea8cf2e55a1a9c644c5db31145e058f47d46`)
  - Covers 7 unconditional targets on tag `v2.03`: Theorem 1.2(a)–(b) with both unboundedness consequences, Theorem 1.3(b)(i), the derived-length and center formulas of Theorem 1.3(b)(ii), and Lemma 3.2, proved in Lean 4.35.0 from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, checked with `lake comparator` using `nanoda 0.4.32` and `con-ron`.
- **[lean/](lean/)** (tagged snapshot: [`v2.00/lean`](https://github.com/david44hello/paper_moreto-character-zeros/tree/v2.00/lean)) — Lean 4.35.0 formalization (library `MoretoZeros`, Mathlib `v4.35.0`): all 25 compared declarations on tag `v2.00` prove Theorems 1.1–1.3 and Lemma 3.2 (`19` unconditionally from Lean's three standard axioms with zero custom axioms; `6` given four cited published inputs — Moretó's `F_8` bound, the Shalev–Jaikin-Zapirain bounded-centralizer theorem, the Isaacs–Passman abelian-index theorem, and the Hanaki–Okuyama odd-prime conjugacy and support input — for Theorems 1.1, 1.3(a), and the general odd-prime zero count of Theorem 1.3(b)(ii)). Whether the derived length of `F(G)` is bounded in terms of `m(G)` remains open. See [lean/README.md](lean/README.md).
- **[comparator/](comparator/)** — 25-target full-library `lake comparator` challenge and configuration. See [comparator/README.md](comparator/README.md).

## Contents

- `Goel_moreto_sangroniz_zeros.pdf` — preprint PDF (`v3`, 21 pages, MD5 `42326e238a31f3948a63ec036ecadedb`).
- `moreto_sangroniz_zeros.tex` — self-contained LaTeX source (`v3`, MD5 `3649a93b2563aee7fb98597edadbad26`; all TikZ/pgfplots figures inlined).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — full 25-target `lake comparator` challenge and configuration.
- `SHA256SUMS` — SHA-256 checksums for repository files (excluding `timestamps/`).
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`Goel_moreto_sangroniz_zeros.pdf`, `moreto_sangroniz_zeros.tex`):** Copyright (C) Dave Goel 2026–present. All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (45 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 18:43:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980968** (`2026-12-20 18:49:28 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
