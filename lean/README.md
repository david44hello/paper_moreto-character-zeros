# Moretó's (2021) Conjecture on Character-Table Zeros: Part I Proven, Part II Disproven

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_moreto-character-zeros).

This directory provides a Lean 4 formalization of all 25 mapped mathematical claims of the paper, with zero custom Lean axioms and zero proof holes in `lean/MoretoZeros/`. Every mapped declaration depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **19 of 25 mapped declarations** are proved unconditionally without any external mathematical hypotheses — including Theorem 1.2(a) (`thm_1_2a_disproof_part2`, `thm_1_2a_part2_false`), Theorem 1.2(b) (`thm_1_2b_disproof_central_index`, `thm_1_2b_central_index_unbounded`), Theorem 1.3(b)(i) (`thm_1_3bi_d5_benchmark`), Theorem 1.3(b)(ii)'s derived-length and center-index formulas (`thm_1_3bii_derived_length`), Lemma 3.2 `COPRIME-NC` (`lem_3_2_coprime_nc`), and every self-contained lemma and equation in Sections 2--6.
- **6 of 25 mapped declarations** (`thm_1_1_part1`, `thm_1_3a_normal_abelian_index`, `thm_1_3bii_max_zeros`, `lem_3_4_bdl_general`, `prop_3_7_descent`, `rem_1_4_conj_6_1_equiv`) are proved cleanly given explicit named `Prop` hypotheses for the cited published theorems `(P1)` Moretó (2021, Thm. A), `(P2)` Shalev (1993) / Jaikin-Zapirain (2000), `(P3)` Isaacs--Passman (1964) / Isaacs (1976, Thm. 12.26), and Hanaki--Okuyama (1997).

The [guide](WHAT_TO_READ.md) documents the exact scope of every mapped statement, the definitions, the proof routes, and the verification commands.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
