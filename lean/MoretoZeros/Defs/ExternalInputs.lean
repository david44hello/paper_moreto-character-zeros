module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Defs.CharacterZeros
public import MoretoZeros.Defs.Families

@[expose] public section

/-!
# Published External Hypotheses (Explicit Named `Prop` Predicates)

These four `Prop` predicates capture the published external theorems cited by the paper:
- `MoretoF8BoundProp` (`(P1)`, Moreto 2021, Thm. A): `|G : F_8(G)| ≤ B_8(m(G))`.
- `ShalevJZProp` (`(P2)`, Shalev 1993, Thm. A; Jaikin-Zapirain 2000, Cor. 1.3):
  bounded centralizer in a finite `p`-group bounds derived length.
- `IsaacsPassmanProp` (`(P3)`, Isaacs--Passman 1964; Isaacs 1976, Thm. 12.26):
  every finite nilpotent group `P` has an abelian subgroup `A ≤ P` with `|P : A| ≤ b(P)^4`.
- `HanakiOkuyamaProp` (Hanaki--Okuyama 1997, Thm. 4.1, Prop. 4.7, Thm. 4.8):
  conjugacy and normalized character-support characterization for skew-power-series 2-groups
  `ℱ_{d-1}(𝔽_{2^d})` (`d ≥ 3` odd prime).
-/

namespace MoretoZeros

/-- Published Input `(P1)` (Moreto 2021, Theorem A):
there exists `B₈ : ℕ → ℕ` such that `|G : F_8(G)| ≤ B₈(m(G))` for every finite group `G`. -/
def MoretoF8BoundProp : Prop :=
  ∃ B₈ : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
    (upperFittingSeries G 8).index ≤ B₈ (maxCharZeros G)

/-- Published Input `(P2)` (Shalev 1993, Theorem A; Jaikin-Zapirain 2000, Corollary 1.3):
there exists `D_Sh : ℕ → ℕ` such that if a finite `p`-group `P` contains an element `x` with
`|C_P(x)| ≤ M` (`M ≥ 1`), then `dl(P) ≤ D_Sh(M)`. -/
def ShalevJZProp : Prop :=
  ∃ D_Sh : ℕ → ℕ, ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [Finite P],
    IsPGroup p P → ∀ (M : ℕ), 1 ≤ M →
      (∃ x : P, Nat.card (Subgroup.centralizer ({x} : Set P)) ≤ M) →
      derivedLength P ≤ D_Sh M

/-- Published Input `(P3)` (Isaacs--Passman 1964; Isaacs 1976, Theorem 12.26):
every finite nilpotent group `P` contains an abelian subgroup `A ≤ P` of index `|P : A| ≤ b(P)^4`. -/
def IsaacsPassmanProp : Prop :=
  ∀ (P : Type) [Group P] [Finite P], Group.IsNilpotent P →
    ∃ A : Subgroup P, IsMulCommutative A ∧ A.index ≤ (maxCharDeg P) ^ 4

/-- Published Input from Hanaki--Okuyama (1997, Thm. 4.1, Prop. 4.7, Thm. 4.8) for
`Q = ℱ_{d-1}(𝔽_{2^d})` (`d ≥ 3` odd prime) with binary subgroup `H` and filtration `K_t`:
(1) every `g ∈ K_i \ K_{i+1}` (`1 ≤ i ≤ d - 1`) is `Q`-conjugate to `c • u` for some
`c ∈ 𝔽_{2^d}ˣ` and `u ∈ H ∩ (K_i \ K_{i+1})`;
(2) every irreducible character `θ` of `Q` of level `k` (`2 ≤ k ≤ d - 1`, meaning
`K_{k+1} ≤ ker θ` and `K_k ≰ ker θ`) has a `𝔽_{2^d}ˣ`-conjugate `θ'` whose support is
precisely the union of `Q`-conjugates of `H ⊔ K_k`. -/
def HanakiOkuyamaProp : Prop :=
  ∀ (d : ℕ), d.Prime → 3 ≤ d →
    (∀ (i : ℕ), 1 ≤ i → i ≤ d - 1 →
      ∀ g : SkewPowerGroup d,
        g ∈ skewCongruenceSubgroup d i → g ∉ skewCongruenceSubgroup d (i + 1) →
        ∃ (c : (GF2 d)ˣ) (u q : SkewPowerGroup d),
          u ∈ skewBinarySubgroup d ∧
          u ∈ skewCongruenceSubgroup d i ∧
          u ∉ skewCongruenceSubgroup d (i + 1) ∧
          q * g * q⁻¹ = skewAction d c u) ∧
    (∀ (k : ℕ), 2 ≤ k → k ≤ d - 1 →
      ∀ (θ : SkewPowerGroup d → ℂ), IsIrrChar θ →
        (∀ x ∈ skewCongruenceSubgroup d (k + 1), θ x = θ 1) →
        (∃ x ∈ skewCongruenceSubgroup d k, θ x ≠ θ 1) →
        ∃ c : (GF2 d)ˣ, ∀ x : SkewPowerGroup d,
          θ (skewAction d c x) ≠ 0 ↔
            ∃ q : SkewPowerGroup d,
              q * x * q⁻¹ ∈ skewBinarySubgroup d ⊔ skewCongruenceSubgroup d k)

end MoretoZeros
