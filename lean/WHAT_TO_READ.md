# What to Read — MoretoZerosLean

This guide explains the structure, trust boundary, proof routes, imported Mathlib foundations,
and verification procedures for the Lean 4.35.0 formalization of
*Moretó's (2021) conjecture on character-table zeros: Part I proven, Part II disproven*
(Dave Goel).

---

## 1. Quick Start: What Is Proved

Every numbered theorem, proposition, lemma, equation, and substantive in-text mathematical
claim of the paper (**25 mapped declarations** in `MoretoZeros/Paper/Statements.lean`, plus
2 unmapped open problems `NC01` Conjecture 6.1 and `NC02` Open Problem 6.2 recorded in
`CLAIM_MAP.tsv`) is formalized with **zero custom Lean axioms** and **zero `sorry`** in
`lean/MoretoZeros/`. Every mapped declaration depends solely on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

- **19 of 25 mapped declarations are 100% UNCONDITIONAL** (zero external mathematical hypotheses):
  - **Theorem 1.2(a)** (`thm_1_2a_disproof_part2`, `thm_1_2a_part2_false`): Suzuki 2-group
    Frobenius family $G_n^{(d)} = (A(d, \tau) \times \mathbb{F}_{2^d}^n) \rtimes C_{2^d - 1}$
    disproving Moretó (2021) Conjecture 3.2 Part II (already at $m(G) = 6$).
  - **Theorem 1.2(b)** (`thm_1_2b_disproof_central_index`, `thm_1_2b_central_index_unbounded`):
    2-adic truncated Witt-vector family $H_n = (R / 2^n R) \rtimes C_{62}$ ($R = \mathbb{W}(\mathbb{F}_{32})$)
    disproving any bound on $|G : Z(\mathbf{F}(G))|$ in terms of $m(G)$ (already at $m(H_n) = 62$).
  - **Theorem 1.3(b)(i)** (`thm_1_3bi_d5_benchmark`): self-contained $d = 5$ skew-power-series
    benchmark $\mathcal{F}_4(\mathbb{F}_{32}) \rtimes C_{31}$ (order $31 \cdot 2^{20}$,
    Fitting subgroup $\mathbf{F}(G)$ of index $31$, nilpotency class $4$, derived length $3$,
    and $b(\mathbf{F}(G)) = 64$, with $m(G) = 30$ and every
    nonlinear irreducible character zero-free on $\mathbf{F}(G)$).
  - **Theorem 1.3(b)(ii) derived length & center index** (`thm_1_3bii_derived_length`):
    $\operatorname{dl}(\mathcal{F}_{d-1}(\mathbb{F}_{2^d})) = \lceil \log_2 d \rceil$,
    $|Z(Q)| = 2^d$, and $|G : Z(Q)| = (2^d - 1) 2^{d(d - 2)}$ for every odd prime $d \ge 3$.
  - **Lemma 3.2 (`COPRIME-NC`)** (`lem_3_2_coprime_nc`): coprime normal-closure stabilizer
    theorem breaking the $\mathbf{F}_8(G)$ barrier.
  - All supporting lemmas and equations in Sections 2--6: eq. (2.1) (`eq_2_1_quotient_mono`),
    Lemma 3.1(1)--(2) (`lem_3_1_tree_odd`, `lem_3_1_tree_two`), Lemma 3.3(1)--(2)
    (`lem_3_3_metabelian_supp`, `lem_3_3_metabelian_cent`), Lemma 3.4(1)
    (`lem_3_4_bdl_metabelian`), Lemma 3.5 (`lem_3_5_prime_bound`), Lemma 3.6
    (`lem_3_6_abelian_collapse`), eq. (4.1) (`eq_4_1_quad_sum`), Table 1 lower bound
    (`tab_1_normal_abelian_lower_bound`), and Section 6 (`sec_6_D0_le_4`, `sec_6_anz_part2a`).
- **6 of 25 mapped declarations are `PROVED-GIVEN` explicit named `Prop` hypotheses**
  defined in `MoretoZeros/Defs/ExternalInputs.lean` matching the paper's cited published theorems:
  - `(P1)` `MoretoF8BoundProp` — Moretó (2021, Thm. A): $|G : \mathbf{F}_8(G)| \le f_0(m(G))$;
  - `(P2)` `ShalevJZProp` — Shalev (1993) / Jaikin-Zapirain (2000): almost fixed-point-free
    automorphism derived-length bound for finite $p$-groups;
  - `(P3)` `IsaacsPassmanProp` — Isaacs--Passman (1964) / Isaacs (1976, Thm. 12.26): bounded
    character degree $b(P)$ implies an abelian subgroup of bounded index;
  - `HanakiOkuyamaProp` — Hanaki--Okuyama (1997, Thm. 4.1, Prop. 4.7, Thm. 4.8): conjugacy into
    $H$ and normalized character-support characterization for $\mathcal{F}_{d-1}(\mathbb{F}_{2^d})$
    (odd primes $d \ge 3$).
  - The 6 conditional declarations are `thm_1_1_part1` (`P1, P2, P3`),
    `thm_1_3a_normal_abelian_index` (`P1, P2, P3`), `rem_1_4_conj_6_1_equiv` (`P1, P2, P3`),
    `prop_3_7_descent` (`P2, P3`), `lem_3_4_bdl_general` (`P3`), and `thm_1_3bii_max_zeros`
    (`HanakiOkuyamaProp`).

---

## 2. Where to Read First (Trust Boundary)

Inspect these five files (~1,150 lines total) to verify every statement matches the paper:

1. `MoretoZeros/Defs/CharacterZeros.lean` — `IsIrrChar`, `charSupp`, `charZeroClassCount`,
   `maxCharZeros`, `maxCharDeg`, `fittingSubgroup`, `upperFittingSeries`, `derivedLength`,
   `maxNormalPSubgroup`, `maxNormalP'Subgroup`, `IsCoprimeElemAbelianProd`, `charStabilizer`.
2. `MoretoZeros/Defs/TreeWreath.lean` — `TreeLeaves`, `TreeSylow`, `LeafSwapSubgroup`, `treeStab`.
3. `MoretoZeros/Defs/Families.lean` — `Suzuki2Group`, `Part2aGroup`, `RingR2`
   (`TruncatedWittVector 2 n (GaloisField 2 5)`), `Part2bGroup`, `SkewPowerGroup`,
   `SkewFrobeniusGroup`, `skewCongruenceSubgroup`, `skewBinarySubgroup`.
4. `MoretoZeros/Defs/ExternalInputs.lean` — the four named `Prop` hypotheses for `(P1)`--`(P3)`
   and Hanaki--Okuyama (1997).
5. `MoretoZeros/Paper/Statements.lean` — all 25 mapped paper claims (identical in statement
   signatures to `comparator/Challenge.lean`).

---

## 3. Proof Architecture & Imported Mathlib Foundations

All proofs live under `MoretoZeros/Proofs/` in two clean, independently developed tracks:

### Track A — Part I Descent & Character Theory (`16` claims, `6` modules)
- `TreeColoring.lean` (`C11`, `C12`): Explicit `p`-ary and binary tree 2-colorings (`lem_3_1_tree_odd`,
  `lem_3_1_tree_two`) and Sylow maximality via cardinality comparison using `padicValNat`
  (`Mathlib.NumberTheory.Padics.PadicVal.Basic`).
- `GroupBridge.lean`: Finite group infrastructure — Fitting's theorem (`Group.IsNilpotent (fittingSubgroup G)`),
  `O_p`/`O_{p'}` characterization, upper Fitting series quotient shift, derived length calculus,
  normal core factorial index bound, and class-splitting pigeonhole.
- `CharacterCore.lean` (`C10`, `C25`): Character theory bridge on top of Mathlib's
  `Mathlib.RepresentationTheory.Character` and `Mathlib.RepresentationTheory.Irreducible` —
  quotient inflation (`eq_2_1_quotient_mono`), Clifford/Frobenius reciprocity (`exists_irr_lying_over`),
  character-degree index bounds (`maxCharDeg_le_index_of_comm`), and Table 1's lower bound
  (`tab_1_normal_abelian_lower_bound`).
- `CharacterBridge.lean` (`C22`): Character orthogonality, support-density inequalities, and
  Section 6's `D_0(4) = 1` proof (`sec_6_D0_le_4`).
- `CoprimeNC.lean` (`C13`): Complete unconditional proof of Lemma 3.2 (`lem_3_2_coprime_nc`)
  combining Maschke's theorem (`Mathlib.RepresentationTheory.Maschke`), Little Wedderburn's
  theorem (`Mathlib.RingTheory.LittleWedderburn`), isotypic decomposition
  (`Mathlib.RingTheory.SimpleModule.Isotypic`), Huppert III.7.6, `TreeColoring.lean`, and
  squarefree prime-factor decomposition.
- `Part1Descent.lean` (`C01`, `C06`, `C14`--`C20`, `C24`): Metabelian support and centralizer
  bounds (`lem_3_3_metabelian_supp`, `lem_3_3_metabelian_cent`), bounded-derived-length degree
  bounds (`lem_3_4_bdl_metabelian`, `lem_3_4_bdl_general`), nonabelian prime bound
  (`lem_3_5_prime_bound`), Frattini quotient and Schur--Zassenhaus coprime faithfulness,
  abelian Fitting-quotient collapse (`lem_3_6_abelian_collapse`), one-step descent
  (`prop_3_7_descent`), and the 7-step induction establishing Theorems 1.1, 1.3(a), and
  Remark 1.4 / Conjecture 6.1 equivalences.

### Track B — Counterexamples & Skew-Power-Series Frontier (`9` claims, `10` modules)
- `QuadSum.lean` (`C21`): Complete proof of eq. (4.1) (`eq_4_1_quad_sum`) over `(Fin (2 * k) → ZMod 2)`
  via squaring and nondegenerate bilinear orthogonality (used in `PadicTraceSum.lean` and
  `FrontierSkewD5Core.lean`).
- `FrobeniusChars.lean`: Reusable semidirect-product Clifford theory and Frobenius character
  zero-count machinery on top of Mathlib's `Representation.char_orthonormal` and
  `Representation.card_inv_mul_sum_char_mul_char_eq_finrank`.
- `Part2aSuzuki.lean` (`C02`, `C03`, `C23`): Complete unconditional proof of Theorem 1.2(a) and
  Section 6's average-zeros count (`sec_6_anz_part2a`) over `Mathlib.FieldTheory.Finite.GaloisField`,
  evaluating the Suzuki 2-group commutator radical and Frobenius character sums directly over `GF2 d`.
- `PadicTraceSum.lean` & `Part2bPadic.lean` (`C04`, `C05`): Complete unconditional proof of
  Theorem 1.2(b) using Mathlib's `Mathlib.RingTheory.WittVector.Truncated`,
  `Mathlib.RingTheory.WittVector.Teichmuller`, `Polynomial.cyclotomic.irreducible_rat`, and
  `irrational_sqrt_two` — establishing `padic_cosine_sum_ne_zero` across all 2-adic levels
  `t = 1, 2, 3, ≥ 4` (with `ZMod 16` quadratic-residue table checked in Lean's kernel via `decide`).
- `FrontierSkewGen.lean` (`C08`, `C09`): Unconditional proof of Theorem 1.3(b)(ii)'s derived
  length `dl(ℱ_{d-1}(𝔽_{2^d})) = ⌈log₂ d⌉`, center order `2^d`, and center index for every odd
  prime `d ≥ 3`, plus `thm_1_3bii_max_zeros` given `HanakiOkuyamaProp`.
- `FrontierSkewD5Core.lean`, `FrontierSkewD5L4.lean`, `FrontierSkewD5L3.lean`, and
  `FrontierSkewD5.lean` (`C07`): Complete unconditional proof of Theorem 1.3(b)(i) for
  `ℱ_4(𝔽_{32}) ⋊ C_{31}`, analyzing Level-4 (`deg = 64`) and Level-3 (`deg = 16`) characters
  via explicit subgroup Clifford induction on `H = {x ∈ {0, 1}}`, quadratic character sums over
  `ker(Tr : 𝔽_{32} → 𝔽_2)`, and descent of Levels 1--2 to `Part2aGroup 5 0`.

---

## 4. Verification Commands

From `lean/`:

```sh
bash scripts/check.sh
```

This runs:
1. `python3 -B scripts/audit.py --scan` (forbidden-construct scan across all `.lean` files and
   `CLAIM_MAP.tsv` format validation);
2. `lake --no-cache build` (builds `MoretoZeros` and every library module);
3. `python3 -B scripts/audit.py` (probes `#print axioms` on all 25 mapped declarations and
   checks byte-exact equality with `AUDIT.md`).

To run independent kernel replay and `lake comparator` against `comparator/Challenge.lean`:

```sh
bash scripts/kernel_replay.sh
```

---

## 5. Verification Status on This Release

- **Cold clean build (`bash scripts/check.sh`):** PASS (`3,755` jobs, `0` errors, `0` warnings,
  `13m 38s`, peak RSS `3.44 GiB`); all 25 mapped declarations audited in `AUDIT.md` depend solely
  on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Certified kernel replay (`bash scripts/kernel_replay.sh` + standalone `nanoda 0.4.32`):** PASS —
  all 21 declaration-bearing modules replayed by `leanchecker`; 60,904-record export (`769` safe
  names, `missing = 0`, axioms strictly `propext`, `Quot.sound`, `Classical.choice`) accepted across
  6 pre-submission export replay invocations (`leanchecker` standard and `leanchecker-paranoid`,
  both exercising Lean's default kernel, alongside `lean4lean`, bundled `nanoda`,
  `con-leche --verified`, and `con-ron --verified`) plus standalone `nanoda 0.4.32` (`63,050`
  declarations checked with zero typechecker errors).
- **3-mode 25-target `lake comparator` + negative control:** PASS in standard mode, `--paranoid`
  mode (invoking Lean default/paranoid alongside `lean4lean`, `nanoda`, `con-leche`, and `con-ron`,
  with `60,828`--`60,831` declarations on `lean4lean`/`con-leche`/`con-ron`), and external
  `nanoda 0.4.32` mode (`Your solution is okay!`); mutated negative control properly rejected.
