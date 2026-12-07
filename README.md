# Moretó's (2021) conjecture on character-table zeros: Part I proven, Part II disproven

**Author:** Dave Goel  
**Version:** 2.00 (December 7, 2026; 20 pages; first version December 6, 2026)  
**Lean 4 formalization & Palomar registration:** `v2.00` (December 7, 2026; `PALOMAR-2026-12-07-000021` v1)

## Abstract

For a finite group G, let m(G) denote the maximum number of zeros in a row of its character table. Extending Landau's theorem and Burnside's zero theorem, Moretó and Sangroniz (2004) conjectured that for finite solvable groups, both the Fitting index |G : F(G)| and the derived length are bounded in terms of m(G). Moretó (2021) proved that |G : F_8(G)| (where F_8(G) is the eighth Fitting subgroup) is bounded in terms of m(G) for all finite groups, and conjectured in two parts that |G : F(G)| is always bounded in terms of m(G) and that |G| itself is bounded whenever F(G) is nonabelian.

We completely resolve Moretó's (2021) conjecture—proving the first part and disproving the second—and thereby settle the Fitting-index clause of the 2004 Moretó–Sangroniz conjecture for all finite groups. First, we prove that |G : F(G)| is bounded purely in terms of m(G) for every finite group, breaking past the classical F_8(G) large-orbit barrier via a p-ary tree 2-coloring lemma and a coprime normal-closure stabilizer theorem. Second, we disprove the second part by constructing infinite families of finite solvable Frobenius groups with nonabelian Fitting subgroup, unbounded order, and constant m(G) (as small as 6). We also show that even the central index |G : Z(F(G))| can grow without bound at constant m(G) = 62, using 2-adic ring extensions and a quadratic-form parity obstruction. Finally, we prove that bounded derived length of F(G) guarantees a normal abelian subgroup of index bounded in terms of m(G) and dl(F(G)). We also establish a doubly logarithmic derived-length lower bound ⌈log_2 log_2(m(G) + 2)⌉ along m(G) = 2^d - 2 (d odd prime) via skew-power-series Frobenius groups, leaving as the main open question whether the derived length of F(G) is bounded in terms of m(G).

## Lean 4 Formalization & Palomar Registration

- **Palomar Registry Entry (`PALOMAR-2026-12-07-000021` v1, automated review: no blocking problems identified):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000021&version=1 (registered snapshot: tag [`v2.03`](https://github.com/david44hello/paper_moreto-character-zeros/tree/v2.03), commit `d724ea8cf2e55a1a9c644c5db31145e058f47d46`)
  - Registers all seven unconditional flagship theorems (`thm_1_2a_disproof_part2`, `thm_1_2a_part2_false`, `thm_1_2b_disproof_central_index`, `thm_1_2b_central_index_unbounded`, `thm_1_3bi_d5_benchmark`, `thm_1_3bii_derived_length`, and `lem_3_2_coprime_nc`) proved in Lean 4.35.0 from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `sorry`, and zero `native_decide`, checked with `lake comparator` using `nanoda 0.4.32` and `con-ron`.
  - For the odd-prime skew-power-series family of Theorem 1.3(b), the registered Palomar comparison establishes the character-zero count unconditionally for the self-contained `d = 5` benchmark (`thm_1_3bi_d5_benchmark`, `m(G) = 30`) and the derived-length and center-index formulas for all odd primes `d >= 3` (`thm_1_3bii_derived_length`); the general odd-prime character-zero formula `m(G) = 2^d - 2` (`thm_1_3bii_max_zeros`) is verified separately in the companion library conditional on the cited Hanaki–Okuyama (1997) input (`HanakiOkuyamaProp`).
- **[lean/](lean/)** (tagged snapshot: [`v2.00/lean`](https://github.com/david44hello/paper_moreto-character-zeros/tree/v2.00/lean)) — Lean 4.35.0 formalization (library `MoretoZeros`, Mathlib `v4.35.0`): 25 mapped declarations (19 unconditional declarations from Lean's three standard axioms alone — including all seven registered theorems plus the explicit-family statements and supporting lemmas in Sections 2–6 — plus 6 companion declarations: Theorems 1.1 and 1.3(a), the general odd-prime zero count `thm_1_3bii_max_zeros` of Theorem 1.3(b)(ii), Lemma 3.4(2), Proposition 3.7, and Remark 1.4 / Conjecture 6.1 equivalences, proved given the cited published results in `MoretoZeros/Defs/ExternalInputs.lean` as explicit named `Prop` hypotheses). Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — 25-target full-library `lake comparator` challenge and configuration. See [comparator/README.md](comparator/README.md).

## Contents

- `Goel_moreto_sangroniz_zeros.pdf` — standalone focused paper (version 2.00, 20 pages; Hexagon https://hexagonmath.org/2612.00628, Zenodo v2.00 https://doi.org/10.5281/zenodo.24946696, all versions https://doi.org/10.5281/zenodo.24889286).
- `moreto_sangroniz_zeros.tex` — self-contained LaTeX source (version 2.00; all TikZ/pgfplots figures inlined).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — full 25-target `lake comparator` challenge and configuration.
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`Goel_moreto_sangroniz_zeros.pdf`, `moreto_sangroniz_zeros.tex`):** All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
