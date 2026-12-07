# Moretó's (2021) Conjecture on Character-Table Zeros: Part I Proven, Part II Disproven (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.03`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDF and LaTeX source lives on `main` and at the link below).

## Paper

- **Article:** *Moretó's (2021) conjecture on character-table zeros: Part I proven, Part II disproven*
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24889286

## What is in this repository

- [lean/](lean/) — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`, `module` mode) formalization of all 25 mapped mathematical claims in the paper, with zero custom Lean axioms, zero `native_decide`, and zero proof holes in `lean/MoretoZeros/` or `lean/RegistrySolution.lean` (`lean/RegistryChallenge.lean` serves solely as statement-side Comparator scaffolding containing 7 deliberate `sorry` placeholders for the compared targets):
  - **Palomar Registry 7-target unconditional challenge ([lean/RegistryChallenge.lean](lean/RegistryChallenge.lean), `206` lines / `10.5` KiB, vs [lean/RegistrySolution.lean](lean/RegistrySolution.lean), [lean/comparator.json](lean/comparator.json)):** compares all seven flagship unconditional theorems from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone with zero external mathematical hypotheses (the four family theorems are stated existentially over finite solvable groups with the listed numerical and character-theoretic invariants in `RegistryChallenge.lean` and witnessed in `RegistrySolution.lean` by `MoretoZeros.Part2aGroup`, `MoretoZeros.Part2bGroup`, and `MoretoZeros.SkewFrobeniusGroup`; the additional explicit-family assertions—fixed-point-free complement actions, identification of $\mathbf{F}(G)$ with the semidirect-product kernel, and the Witt-vector Fitting-subgroup membership criterion—are proved in the companion library `MoretoZeros.Paper.Statements`):
    - **Theorem 1.2(a)** (`thm_1_2a_disproof_part2`, `thm_1_2a_part2_false`): complete disproof of Moretó (2021) Conjecture 3.2 Part II via the finite solvable Suzuki 2-group Frobenius family $G_n^{(d)} = (A(d, \tau) \times \mathbb{F}_{2^d}^n) \rtimes C_{2^d - 1}$ (already at $m(G) = 6$);
    - **Theorem 1.2(b)** (`thm_1_2b_disproof_central_index`, `thm_1_2b_central_index_unbounded`): complete disproof of bounded central index $|G : Z(\mathbf{F}(G))|$ via the 2-adic truncated Witt-vector family $H_n = (R / 2^n R) \rtimes C_{62}$ ($R = \mathbb{W}(\mathbb{F}_{32})$, constant $m(H_n) = 62$);
    - **Theorem 1.3(b)(i)** (`thm_1_3bi_d5_benchmark`): self-contained $d = 5$ skew-power-series benchmark $\mathcal{F}_4(\mathbb{F}_{32}) \rtimes C_{31}$ (order $31 \cdot 2^{20}$, Fitting subgroup $\mathbf{F}(G)$ of index $31$, nilpotency class $4$, derived length $3$, and $b(\mathbf{F}(G)) = 64$, with $m(G) = 30$ and every nonlinear irreducible character zero-free on $\mathbf{F}(G)$);
    - **Theorem 1.3(b)(ii) derived length & center index** (`thm_1_3bii_derived_length`): for every odd prime $d \ge 3$, $\operatorname{dl}(\mathcal{F}_{d-1}(\mathbb{F}_{2^d})) = \lceil \log_2 d \rceil$, $|Z(Q)| = 2^d$, and $|G : Z(Q)| = (2^d - 1) 2^{d(d - 2)}$;
    - **Lemma 3.2 (`COPRIME-NC`)** (`lem_3_2_coprime_nc`): coprime normal-closure stabilizer theorem ($\operatorname{dl}(C_P(\lambda)^P) \le 1$ for odd $p$ and $\le 3$ for $p = 2$, and $C_P(\lambda) = 1$ for abelian $P$).
  - **Companion 25-target full library (`lean/MoretoZeros/Paper/Statements.lean` and [comparator/](comparator/)):** proves **19 of 25 mapped declarations** unconditionally (including all supporting unconditional equations and lemmas in Sections 2--6) plus **6 of 25 mapped declarations** (`thm_1_1_part1`, `thm_1_3a_normal_abelian_index`, `thm_1_3bii_max_zeros`, `lem_3_4_bdl_general`, `prop_3_7_descent`, `rem_1_4_conj_6_1_equiv`) proved taking the cited published external theorems `(P1)` Moretó (2021, Thm. A), `(P2)` Shalev (1993) / Jaikin-Zapirain (2000), `(P3)` Isaacs--Passman (1964) / Isaacs (1976, Thm. 12.26), and Hanaki--Okuyama (1997) as explicit named `Prop` hypotheses (`MoretoZeros/Defs/ExternalInputs.lean`, excluded from `RegistryChallenge.lean`).
  - Includes the reading guide ([lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md)), claim map ([lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv)), audit notes ([lean/AUDIT_NOTES.md](lean/AUDIT_NOTES.md)), kernel axiom report ([lean/AUDIT.md](lean/AUDIT.md)), metadata ([lean/formalization.yaml](lean/formalization.yaml)), and verification script ([lean/scripts/check.sh](lean/scripts/check.sh)).
- [comparator/](comparator/) — companion 25-target `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 25 declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
