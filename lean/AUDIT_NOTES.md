# Audit Notes — MoretoZerosLean

This file records the exact trust boundary, definition audit, external hypothesis accounting,
and source-hygiene checks for the Lean 4.35.0 formalization of
*Moretó's (2021) conjecture on character-table zeros: Part I proven, Part II disproven*.

## 1. Axiom & Kernel Hygiene
- **Zero custom Lean axioms:** Every one of the 25 mapped declarations in
  `MoretoZeros.Paper.Statements` depends solely on Lean's three standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), verified by `scripts/audit.py` and recorded
  verbatim in `AUDIT.md`.
- **Zero proof holes:** Zero `sorry`, `admit`, `sorryAx`, `axiom`, `native_decide`, `unsafe`,
  `extern`, `implemented_by`, `csimp`, `debug.skipKernelTC`, `Lean.ofReduceBool`, or
  `Lean.trustCompiler` anywhere in `lean/MoretoZeros/`.
- **Strict Lean options:** `autoImplicit = false`, `relaxedAutoImplicit = false`, Lean 4.35.0
  `module` mode across every file, zero bare `import Mathlib`, and zero compiler warnings.
- **Zero `_proof_` / `_private` leakage:** All 25 statement types in
  `MoretoZeros.Paper.Statements` reference only public definitions from Mathlib and
  `MoretoZeros.Defs`.

## 2. Trust-Surface Definitions (`MoretoZeros/Defs/`)
1. `MoretoZeros/Defs/CharacterZeros.lean`:
   - `IsIrrChar χ`: trace character of an irreducible `ℂ`-representation on `Fin d → ℂ`
     (equivalent to arbitrary finite-dimensional irreducible `ℂ`-representations).
   - `charZeroClassCount χ`, `maxCharZeros G`, `maxCharDeg G`: number of vanishing conjugacy
     classes, maximum character-row zero count `m(G)`, and largest character degree `b(G)`.
   - `fittingSubgroup G`, `upperFittingSeries G k`, `derivedLength G`, `maxNormalPSubgroup`,
     `maxNormalP'Subgroup`, `IsCoprimeElemAbelianProd p V`, `charStabilizer φ lam`.
2. `MoretoZeros/Defs/TreeWreath.lean`:
   - `TreeLeaves p k := Fin k → Fin p`, `TreeSylow p k ≤ Equiv.Perm (TreeLeaves p k)`
     (proved maximal `p`-subgroup, i.e., Sylow `p`-subgroup, inside `lem_3_1_tree_odd` and
     `lem_3_1_tree_two`), `LeafSwapSubgroup k ◁ TreeSylow 2 k`, and `treeStab p k S`.
3. `MoretoZeros/Defs/Families.lean`:
   - `Suzuki2Group d`, `Part2aKernel d n`, `Part2aGroup d n` (`G_n^{(d)}`, Theorem 1.2(a)).
   - `RingR2 n := TruncatedWittVector 2 n (GF2 5)`, `C62 := ℤˣ × (GF2 5)ˣ`, `Part2bGroup n`
     (`H_n = (R / 2^n R) ⋊ C_{62}`, Theorem 1.2(b)).
   - `SkewPowerGroup d`, `SkewFrobeniusGroup d`, `skewCongruenceSubgroup d t`,
     `skewBinarySubgroup d` (`ℱ_{d-1}(𝔽_{2^d}) ⋊ C_{2^d - 1}`, Theorem 1.3(b)).
4. `MoretoZeros/Defs/ExternalInputs.lean`:
   - Explicit named `Prop` hypotheses for the 4 published external results used in the 6
     `PROVED-GIVEN` claims: `MoretoF8BoundProp` `(P1)`, `ShalevJZProp` `(P2)`,
     `IsaacsPassmanProp` `(P3)`, and `HanakiOkuyamaProp` (Hanaki--Okuyama 1997).
   - None of the 19 unconditional claims (nor any of the 7 Palomar flagship theorems) use any
     external `Prop` hypothesis.

## 3. Finite Kernel Checks (`decide`, Zero `native_decide`)
All small finite arithmetic/combinatorial checks (e.g., `Fin 4` / `Fin 5` index bounds,
`ZMod 2` / `ZMod 16` quadratic-residue tables in `PadicTraceSum.lean`, and `Nat.clog 2 5 = 3`
in `FrontierSkewD5.lean`) are verified inside Lean's kernel via `decide` / `omega` / `norm_num`
with zero `native_decide` or compiler trust.
