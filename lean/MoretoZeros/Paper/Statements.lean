module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Defs.CharacterZeros
public import MoretoZeros.Defs.TreeWreath
public import MoretoZeros.Defs.Families
public import MoretoZeros.Defs.ExternalInputs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import MoretoZeros.Proofs.QuadSum
import MoretoZeros.Proofs.Part2aSuzuki
import MoretoZeros.Proofs.Part2bPadic
import MoretoZeros.Proofs.FrontierSkewGen
import MoretoZeros.Proofs.FrontierSkewD5
import MoretoZeros.Proofs.TreeColoring
import MoretoZeros.Proofs.CharacterCore
import MoretoZeros.Proofs.CharacterBridge
import MoretoZeros.Proofs.CoprimeNC
import MoretoZeros.Proofs.Part1Descent

@[expose] public section

/-!
# Frozen Statements of All Claims in the Paper

Canonical statement file. Every numbered theorem, proposition, lemma, equation,
and substantive in-text mathematical claim of the paper is stated cleanly against
`MoretoZeros.Defs`. All self-contained results (19 of 25 mapped claims, including
Theorems 1.2(a), 1.2(b), 1.3(b)(i), the derived-length formula of Theorem 1.3(b)(ii),
Lemma 3.1, Lemma 3.2, Lemma 3.3, Lemma 3.4(1), Lemma 3.5, Lemma 3.6, eq. (2.1),
eq. (4.1), Table 1's normal-abelian lower bound, and the Section 6 propositions)
are stated unconditionally from Lean's three standard foundations alone; the 6 claims
depending on the paper's published external inputs `(P1)`--`(P3)` or Hanaki--Okuyama
(1997) take those inputs as explicit named `Prop` hypotheses.
-/

namespace MoretoZeros.Paper

open MoretoZeros

/-! ### Section 1: Main Theorems (Theorems 1.1, 1.2, and 1.3) -/

/-- Theorem 1.1 (Proof of Part I):
given published inputs `(P1)` Moreto (2021, Thm. A), `(P2)` Shalev (1993) / Jaikin-Zapirain (2000),
and `(P3)` Isaacs--Passman (1964) / Isaacs (1976, Thm. 12.26), there exists a function
`f₁ : ℕ → ℕ` such that `|G : F(G)| ≤ f₁(m(G))` for every finite group `G`. -/
theorem thm_1_1_part1
    (hP1 : MoretoF8BoundProp) (hP2 : ShalevJZProp) (hP3 : IsaacsPassmanProp) :
    ∃ f₁ : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
      (fittingSubgroup G).index ≤ f₁ (maxCharZeros G) :=
  MoretoZeros.Proofs.thm_1_1_part1_proved hP1 hP2 hP3

/-- Theorem 1.2(a) (Disproof of Part II via Suzuki 2-group Frobenius families):
for every odd integer `d ≥ 3` and every `n : ℕ`, the finite solvable Frobenius group
`G_n^{(d)} = (A(d, τ) × 𝔽_{2^d}^n) ⋊ C_{2^d - 1}` has nonabelian Fitting subgroup
equal to its kernel, order `(2^d - 1) · 2^{(n + 2) d}`, derived length `2` on `F(G)`,
a normal abelian subgroup `A ◁ G` (`A ≤ F(G)`) of constant index `2^d (2^d - 1)`,
and constant maximum character-row zero count `m(G_n^{(d)}) = 2^d - 2`. -/
theorem thm_1_2a_disproof_part2 (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) (n : ℕ) :
    Group.IsSolvable (Part2aGroup d n) ∧
    (∀ u : (GF2 d)ˣ, u ≠ 1 → ∀ x : Part2aKernel d n, part2aAction d n u x = x → x = 1) ∧
    fittingSubgroup (Part2aGroup d n) = MonoidHom.range (SemidirectProduct.inl) ∧
    ¬ IsMulCommutative (fittingSubgroup (Part2aGroup d n)) ∧
    Nat.card (Part2aGroup d n) = (2 ^ d - 1) * 2 ^ ((n + 2) * d) ∧
    ((Subgroup.center (fittingSubgroup (Part2aGroup d n))).map
      (fittingSubgroup (Part2aGroup d n)).subtype).index = 2 ^ d * (2 ^ d - 1) ∧
    maxCharZeros (Part2aGroup d n) = 2 ^ d - 2 ∧
    derivedLength (fittingSubgroup (Part2aGroup d n)) = 2 ∧
    ∃ A : Subgroup (Part2aGroup d n),
      A.Normal ∧ A ≤ fittingSubgroup (Part2aGroup d n) ∧
      IsMulCommutative A ∧ A.index = 2 ^ d * (2 ^ d - 1) :=
  MoretoZeros.Proofs.thm_1_2a_disproof_part2_proved d hd hodd n

/-- Theorem 1.2(a) consequence: Moreto's (2021) Conjecture 3.2 Part II is false
(even restricting to finite solvable groups with `m(G) = 6`). -/
theorem thm_1_2a_part2_false :
    ¬ ∃ f : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
      Group.IsSolvable G → ¬ IsMulCommutative (fittingSubgroup G) →
      Nat.card G ≤ f (maxCharZeros G) :=
  MoretoZeros.Proofs.thm_1_2a_part2_false_proved

/-- Theorem 1.2(b) (Disproof of bounded central index `|G : Z(F(G))|`):
for every `n ≥ 2`, the finite solvable group `H_n = (R / 2^n R) ⋊ C_{62}`
(`R = ℤ_2[ζ_{31}] = 𝕎(𝔽_{32})`) has nonabelian Fitting subgroup of derived length `2`,
constant center order `|Z(F(H_n))| = 32`, central index `62 · 2^{5n - 5}`,
a normal abelian subgroup `A ◁ H_n` (`A ≤ F(H_n)`) of index `62`, and constant
maximum character-row zero count `m(H_n) = 62`. -/
theorem thm_1_2b_disproof_central_index (n : ℕ) (hn : 2 ≤ n) :
    Group.IsSolvable (Part2bGroup n) ∧
    Nat.card (Part2bGroup n) = 62 * 2 ^ (5 * n) ∧
    (∀ x : Part2bGroup n, x ∈ fittingSubgroup (Part2bGroup n) ↔ x.right.2 = 1) ∧
    (fittingSubgroup (Part2bGroup n)).index = 31 ∧
    ¬ IsMulCommutative (fittingSubgroup (Part2bGroup n)) ∧
    Nat.card (Subgroup.center (fittingSubgroup (Part2bGroup n))) = 32 ∧
    ((Subgroup.center (fittingSubgroup (Part2bGroup n))).map
      (fittingSubgroup (Part2bGroup n)).subtype).index = 62 * 2 ^ (5 * n - 5) ∧
    maxCharZeros (Part2bGroup n) = 62 ∧
    derivedLength (fittingSubgroup (Part2bGroup n)) = 2 ∧
    ∃ A : Subgroup (Part2bGroup n),
      A.Normal ∧ A ≤ fittingSubgroup (Part2bGroup n) ∧
      IsMulCommutative A ∧ A.index = 62 :=
  MoretoZeros.Proofs.thm_1_2b_disproof_central_index_proved n hn

/-- Theorem 1.2(b) consequence: the central index `|G : Z(F(G))|` is not bounded
in terms of `m(G)` when `F(G)` is nonabelian (even at constant `m(G) = 62`). -/
theorem thm_1_2b_central_index_unbounded :
    ¬ ∃ f : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
      Group.IsSolvable G → ¬ IsMulCommutative (fittingSubgroup G) →
      ((Subgroup.center (fittingSubgroup G)).map (fittingSubgroup G).subtype).index ≤
        f (maxCharZeros G) :=
  MoretoZeros.Proofs.thm_1_2b_central_index_unbounded_proved

/-- Theorem 1.3(a) (Normal-abelian index bound at bounded derived length):
for every `d : ℕ`, there exists `f₂ : ℕ → ℕ` such that every finite group `G`
with `dl(F(G)) ≤ d` contains a normal abelian subgroup `A ◁ G` (`A ≤ F(G)`)
of index `|G : A| ≤ f₂(m(G))`. -/
theorem thm_1_3a_normal_abelian_index
    (hP1 : MoretoF8BoundProp) (hP2 : ShalevJZProp) (hP3 : IsaacsPassmanProp) (d : ℕ) :
    ∃ f₂ : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
      derivedLength (fittingSubgroup G) ≤ d →
      ∃ A : Subgroup G, A.Normal ∧ A ≤ fittingSubgroup G ∧
        IsMulCommutative A ∧ A.index ≤ f₂ (maxCharZeros G) :=
  MoretoZeros.Proofs.thm_1_3a_normal_abelian_index_proved hP1 hP2 hP3 d

/-- Theorem 1.3(b)(i) (Self-contained `d = 5` skew-power-series benchmark):
the Frobenius group `G = ℱ_4(𝔽_{32}) ⋊ C_{31}` has order `31 · 2^{20}`,
Fitting subgroup `F(G) = ℱ_4(𝔽_{32})` of nilpotency class `4`, derived length `3`,
largest irreducible character degree `b(F(G)) = 64`, exact `m(G) = 30`,
and every nonlinear irreducible character of `G` is zero-free on `F(G)`. -/
theorem thm_1_3bi_d5_benchmark :
    Nat.card (SkewFrobeniusGroup 5) = 31 * 2 ^ 20 ∧
    fittingSubgroup (SkewFrobeniusGroup 5) = MonoidHom.range (SemidirectProduct.inl) ∧
    Group.nilpotencyClass (fittingSubgroup (SkewFrobeniusGroup 5)) = 4 ∧
    derivedLength (fittingSubgroup (SkewFrobeniusGroup 5)) = 3 ∧
    maxCharDeg (fittingSubgroup (SkewFrobeniusGroup 5)) = 64 ∧
    maxCharZeros (SkewFrobeniusGroup 5) = 30 ∧
    ∀ χ : SkewFrobeniusGroup 5 → ℂ, IsIrrChar χ → χ 1 ≠ 1 →
      ∀ x : SkewPowerGroup 5, χ (SemidirectProduct.inl x) ≠ 0 :=
  MoretoZeros.Proofs.thm_1_3bi_d5_benchmark_proved

/-- Theorem 1.3(b)(ii) (Derived length and center index along odd primes `d ≥ 3`):
for every odd prime `d ≥ 3`, `Q = ℱ_{d-1}(𝔽_{2^d})` satisfies `dl(Q) = ⌈log₂ d⌉`,
`|Z(Q)| = 2^d`, and `|G : Z(Q)| = (2^d - 1) · 2^{d(d - 2)}`. -/
theorem thm_1_3bii_derived_length (d : ℕ) (hd_prime : d.Prime) (hd3 : 3 ≤ d) :
    (∀ u : (GF2 d)ˣ, u ≠ 1 → ∀ x : SkewPowerGroup d, skewAction d u x = x → x = 1) ∧
    Nat.card (SkewFrobeniusGroup d) = (2 ^ d - 1) * 2 ^ (d * (d - 1)) ∧
    fittingSubgroup (SkewFrobeniusGroup d) = MonoidHom.range (SemidirectProduct.inl) ∧
    derivedLength (SkewPowerGroup d) = Nat.clog 2 d ∧
    Nat.card (Subgroup.center (SkewPowerGroup d)) = 2 ^ d ∧
    ((Subgroup.center (SkewPowerGroup d)).map
      (SemidirectProduct.inl : SkewPowerGroup d →* SkewFrobeniusGroup d)).index =
      (2 ^ d - 1) * 2 ^ (d * (d - 2)) :=
  MoretoZeros.Proofs.thm_1_3bii_derived_length_proved d hd_prime hd3

/-- Theorem 1.3(b)(ii) (Zero count along odd primes `d ≥ 3` given Hanaki--Okuyama 1997):
for every odd prime `d ≥ 3`, `m(ℱ_{d-1}(𝔽_{2^d}) ⋊ C_{2^d - 1}) = 2^d - 2`. -/
theorem thm_1_3bii_max_zeros (hHO : HanakiOkuyamaProp)
    (d : ℕ) (hd_prime : d.Prime) (hd3 : 3 ≤ d) :
    maxCharZeros (SkewFrobeniusGroup d) = 2 ^ d - 2 :=
  MoretoZeros.Proofs.thm_1_3bii_max_zeros_proved hHO d hd_prime hd3

/-! ### Section 2: Quotient Monotonicity -/

/-- Equation (2.1) (Quotient monotonicity of `m(G)`):
`m(G / N) ≤ m(G)` for every finite group `G` and normal subgroup `N ◁ G`. -/
theorem eq_2_1_quotient_mono (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    maxCharZeros (G ⧸ N) ≤ maxCharZeros G :=
  MoretoZeros.Proofs.eq_2_1_quotient_mono_proved G N

/-! ### Section 3: Collapsing `F_8(G)` to `F(G)` -/

/-- Lemma 3.1(1) (`p`-ary tree 2-coloring for odd primes `p ≥ 3`):
`W_k = TreeSylow p k` is a Sylow `p`-subgroup of `Equiv.Perm (TreeLeaves p k)`, and for
every `k ≥ 1` there exist two subsets `S₁, S₂ ⊆ Ω_k` with `|S₁| < |S₂|` and trivial
stabilizers in `W_k`. -/
theorem lem_3_1_tree_odd (p k : ℕ) [Fact p.Prime] (hodd : 3 ≤ p) (hk : 1 ≤ k) :
    IsPGroup p (TreeSylow p k) ∧
    (∀ Q : Subgroup (Equiv.Perm (TreeLeaves p k)),
      IsPGroup p Q → TreeSylow p k ≤ Q → TreeSylow p k = Q) ∧
    ∃ S₁ S₂ : Finset (TreeLeaves p k),
      S₁.card < S₂.card ∧ treeStab p k S₁ = ⊥ ∧ treeStab p k S₂ = ⊥ :=
  MoretoZeros.Proofs.lem_3_1_tree_odd_proved p k hodd hk

/-- Lemma 3.1(2) (Binary tree 2-coloring for `p = 2`):
`W_k = TreeSylow 2 k` is a Sylow 2-subgroup of `Equiv.Perm (TreeLeaves 2 k)`,
`E_k = LeafSwapSubgroup k` is an elementary abelian normal subgroup of `W_k` of order
`2^{2^{k-1}}`, and for every `k ≥ 2` there exist three subsets `S₁, S₂, S₃ ⊆ Ω_k`
with `|S₁| < |S₂| < |S₃|` whose stabilizers in `W_k` all lie in `E_k`. -/
theorem lem_3_1_tree_two (k : ℕ) (hk : 2 ≤ k) :
    IsPGroup 2 (TreeSylow 2 k) ∧
    (∀ Q : Subgroup (Equiv.Perm (TreeLeaves 2 k)),
      IsPGroup 2 Q → TreeSylow 2 k ≤ Q → TreeSylow 2 k = Q) ∧
    (LeafSwapSubgroup k).Normal ∧
    IsMulCommutative (LeafSwapSubgroup k) ∧
    (∀ σ : LeafSwapSubgroup k, σ ^ 2 = 1) ∧
    Nat.card (LeafSwapSubgroup k) = 2 ^ (2 ^ (k - 1)) ∧
    ∃ S₁ S₂ S₃ : Finset (TreeLeaves 2 k),
      S₁.card < S₂.card ∧ S₂.card < S₃.card ∧
      treeStab 2 k S₁ ≤ LeafSwapSubgroup k ∧
      treeStab 2 k S₂ ≤ LeafSwapSubgroup k ∧
      treeStab 2 k S₃ ≤ LeafSwapSubgroup k :=
  MoretoZeros.Proofs.lem_3_1_tree_two_proved k hk

/-- Lemma 3.2 (Coprime normal-closure stabilizer theorem):
for any finite `p`-group `P` acting faithfully on a finite abelian `p'`-group `V`
that is a direct product of elementary abelian `r`-groups (`r ≠ p`), there exists
`λ : V →* ℂˣ` whose normal-closure stabilizer `C_P(λ)^P ◁ P` has derived length
`≤ 1` (`p` odd) or `≤ 3` (`p = 2`), and `C_P(λ) = 1` whenever `P` is abelian. -/
theorem lem_3_2_coprime_nc (p : ℕ) [Fact p.Prime]
    (P V : Type) [Group P] [Finite P] [Group V] [Finite V]
    (hP : IsPGroup p P) (hV : IsCoprimeElemAbelianProd p V)
    (φ : P →* MulAut V) (hfaith : Function.Injective φ) :
    (∃ lam : V →* ℂˣ,
      derivedLength (Subgroup.normalClosure (charStabilizer φ lam : Set P)) ≤
        if p = 2 then 3 else 1) ∧
    (IsMulCommutative P → ∃ lam : V →* ℂˣ, charStabilizer φ lam = ⊥) :=
  MoretoZeros.Proofs.lem_3_2_coprime_nc_proved p P V hP hV φ hfaith

/-- Lemma 3.3(1) (Metabelian support-density bound):
for any finite metabelian group `P` (`P'' = 1`) and any irreducible complex
representation `ρ` of degree `d`, `|supp(ρ.character)| / |P| ≤ d^{-2/3}`. -/
theorem lem_3_3_metabelian_supp (P : Type) [Group P] [Finite P]
    (hmeta : derivedSeries P 2 = ⊥)
    (d : ℕ) (ρ : Representation ℂ P (Fin d → ℂ)) (hirr : ρ.IsIrreducible) :
    (Nat.card (charSupp ρ.character) : ℝ) / (Nat.card P : ℝ) ≤
      (d : ℝ) ^ (-(2 / 3 : ℝ)) :=
  MoretoZeros.Proofs.lem_3_3_metabelian_supp_proved P hmeta d ρ hirr

/-- Lemma 3.3(2) (Metabelian centralizer-to-degree bound):
for any finite metabelian group `P` and any `x ∈ P`, `b(P) ≤ |P : P'| ≤ |C_P(x)|`. -/
theorem lem_3_3_metabelian_cent (P : Type) [Group P] [Finite P]
    (hmeta : derivedSeries P 2 = ⊥) (x : P) :
    maxCharDeg P ≤ (commutator P).index ∧
    (commutator P).index ≤ Nat.card (Subgroup.centralizer ({x} : Set P)) :=
  MoretoZeros.Proofs.lem_3_3_metabelian_cent_proved P hmeta x

/-- Lemma 3.4(1) (Metabelian character-degree bound):
if `P ◁ H` is a normal metabelian subgroup with `|H : P| ≤ B` and `m(H) ≤ m`, then
`b(P) ≤ max((2 B)^{3/2}, 2 B m)`. -/
theorem lem_3_4_bdl_metabelian (H : Type) [Group H] [Finite H]
    (P : Subgroup H) [P.Normal] (hmeta : derivedSeries P 2 = ⊥)
    (B m : ℕ) (hB : P.index ≤ B) (hm : maxCharZeros H ≤ m) :
    (maxCharDeg P : ℝ) ≤
      max ((2 * (B : ℝ)) ^ (3 / 2 : ℝ)) (2 * (B : ℝ) * (m : ℝ)) :=
  MoretoZeros.Proofs.lem_3_4_bdl_metabelian_proved H P hmeta B m hB hm

/-- Lemma 3.4(2) (General bounded-derived-length character-degree bound):
given `(P3)` Isaacs--Passman, for every `d ≥ 1` there exists `F_d : ℕ → ℕ → ℕ` such that
any normal `p`-subgroup `P ◁ H` with `dl(P) ≤ d`, `|H : P| ≤ B`, and `m(H) ≤ m` satisfies
`b(P) ≤ F_d(B, m)`. -/
theorem lem_3_4_bdl_general (hP3 : IsaacsPassmanProp) (d : ℕ) (hd : 1 ≤ d) :
    ∃ F : ℕ → ℕ → ℕ, ∀ (p : ℕ) [Fact p.Prime] (H : Type) [Group H] [Finite H]
      (P : Subgroup H) [P.Normal],
      IsPGroup p P → derivedLength P ≤ d →
      ∀ B m : ℕ, P.index ≤ B → maxCharZeros H ≤ m →
        maxCharDeg P ≤ F B m :=
  MoretoZeros.Proofs.lem_3_4_bdl_general_proved hP3 d hd

/-- Lemma 3.5 (Nonabelian prime bound):
if `P ◁ H` is a normal nonabelian `p`-subgroup with `|H : P| ≤ B` and `m(H) ≤ m`,
then `p ≤ max(2 B, 2 B m)`. -/
theorem lem_3_5_prime_bound (p : ℕ) [Fact p.Prime] (H : Type) [Group H] [Finite H]
    (P : Subgroup H) [P.Normal] (hP : IsPGroup p P) (hnonab : ¬ IsMulCommutative P)
    (B m : ℕ) (hB : P.index ≤ B) (hm : maxCharZeros H ≤ m) :
    p ≤ max (2 * B) (2 * B * m) :=
  MoretoZeros.Proofs.lem_3_5_prime_bound_proved p H P hP hnonab B m hB hm

/-- Lemma 3.6 (Abelian Fitting-quotient collapse):
if `F = F(G) ≤ M ◁ G` with `|G : M| ≤ B'`, `m(G) ≤ m`, and `M / F` abelian, then
`|M : F| ≤ (B' m + 1)^{B' m + 1}`. -/
theorem lem_3_6_abelian_collapse (G : Type) [Group G] [Finite G]
    (M : Subgroup G) [M.Normal] (hFM : fittingSubgroup G ≤ M)
    (hab : IsMulCommutative (M ⧸ (fittingSubgroup G).subgroupOf M))
    (B' m : ℕ) (hB' : M.index ≤ B') (hm : maxCharZeros G ≤ m) :
    (fittingSubgroup G).relIndex M ≤ (B' * m + 1) ^ (B' * m + 1) :=
  MoretoZeros.Proofs.lem_3_6_abelian_collapse_proved G M hFM hab B' m hB' hm

/-- Proposition 3.7 (One-step Fitting descent):
given `(P2)` and `(P3)`, for all `B ≥ 1` and `m : ℕ` there exists `B'` such that
any finite group `G` with `m(G) ≤ m` and `|G : F_2(G)| ≤ B` satisfies `|G : F(G)| ≤ B'`. -/
theorem prop_3_7_descent (hP2 : ShalevJZProp) (hP3 : IsaacsPassmanProp)
    (B m : ℕ) (hB : 1 ≤ B) :
    ∃ B' : ℕ, ∀ (G : Type) [Group G] [Finite G],
      maxCharZeros G ≤ m → (upperFittingSeries G 2).index ≤ B →
      (fittingSubgroup G).index ≤ B' :=
  MoretoZeros.Proofs.prop_3_7_descent_proved hP2 hP3 B m hB

/-! ### Section 4: Quadratic-Form Character Sum Identity -/

/-- Equation (4.1) (Nondegenerate quadratic character sum over `𝔽_2^{2k}`):
for any quadratic form `Q : (Fin (2 * k) → ZMod 2) → ZMod 2` whose alternating polarization
`B(x, y) = Q(x + y) + Q(x) + Q(y)` is bilinear and nondegenerate, and any linear functional
`L : (Fin (2 * k) → ZMod 2) →+ ZMod 2`, the character sum
`W = ∑_x (-1)^{Q(x) + L(x)}` satisfies `W² = 2^{2k}`. -/
theorem eq_4_1_quad_sum (k : ℕ) (Q : (Fin (2 * k) → ZMod 2) → ZMod 2)
    (hQ0 : Q 0 = 0)
    (hbilin : ∀ x y z : Fin (2 * k) → ZMod 2,
      Q (x + y + z) + Q (x + y) + Q (x + z) + Q (y + z) + Q x + Q y + Q z = 0)
    (hnondeg : ∀ z : Fin (2 * k) → ZMod 2,
      (∀ x : Fin (2 * k) → ZMod 2, Q (x + z) + Q x + Q z = 0) → z = 0)
    (L : (Fin (2 * k) → ZMod 2) →+ ZMod 2) :
    (∑ x : Fin (2 * k) → ZMod 2,
      if Q x + L x = 0 then (1 : ℤ) else -1) ^ 2 = (2 : ℤ) ^ (2 * k) :=
  MoretoZeros.Proofs.eq_4_1_quad_sum_proved k Q hQ0 hbilin hnondeg L

/-! ### Section 6: Discussion Propositions -/

/-- Section 6 (`D_0(4) = 1`): if `Q ◁ G` is a finite `p`-group with `|G : Q| ≤ 4`
such that every `θ ∈ Irr(Q)` has `⋃_{g ∈ G} supp(θ^g) = Q`, then `Q` is abelian. -/
theorem sec_6_D0_le_4 (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup p Q) (hidx : Q.index ≤ 4)
    (hcov : ∀ θ : Q → ℂ, IsIrrChar θ → ∀ x : Q, ∃ g : G,
      θ ⟨g * (x : G) * g⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⟩ ≠ 0) :
    IsMulCommutative Q :=
  MoretoZeros.Proofs.sec_6_D0_le_4_proved p G Q hQ hidx hcov

/-- Section 6 (Average-zeros variant on `G_n^{(d)}`):
for every odd `d ≥ 3` and `n : ℕ`, every nonlinear irreducible character of `G_n^{(d)}`
vanishes on precisely `2^d - 2` conjugacy classes. -/
theorem sec_6_anz_part2a (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) (n : ℕ)
    (χ : Part2aGroup d n → ℂ) (hirr : IsIrrChar χ) (hnonlin : χ 1 ≠ 1) :
    charZeroClassCount χ = 2 ^ d - 2 :=
  MoretoZeros.Proofs.sec_6_anz_part2a_proved d hd hodd n χ hirr hnonlin

/-- Remark 1.4 & Conjecture 6.1 equivalences:
given `(P1)`--`(P3)`:
(1) bounding `dl(F(G))` purely in terms of `m(G)` across all finite groups is equivalent to
the existence of a normal abelian subgroup `A ◁ G` of index bounded purely in terms of `m(G)`;
(2) for finite solvable groups, bounding `dl(G)` in terms of `m(G)` is equivalent to bounding
`dl(F(G))` in terms of `m(G)`. -/
theorem rem_1_4_conj_6_1_equiv
    (hP1 : MoretoF8BoundProp) (hP2 : ShalevJZProp) (hP3 : IsaacsPassmanProp) :
    ((∃ f : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
        derivedLength (fittingSubgroup G) ≤ f (maxCharZeros G)) ↔
      (∃ g : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
        ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ g (maxCharZeros G))) ∧
    ((∃ f : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
        Group.IsSolvable G → derivedLength G ≤ f (maxCharZeros G)) ↔
      (∃ f : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
        Group.IsSolvable G → derivedLength (fittingSubgroup G) ≤ f (maxCharZeros G))) :=
  MoretoZeros.Proofs.rem_1_4_conj_6_1_equiv_proved hP1 hP2 hP3

/-- Table 1 caption lower bound:
for any finite group `G` and normal abelian subgroup `A ◁ G`, we have `A ≤ F(G)` and
`|G : F(G)| · b(F(G)) ≤ |G : A|`. -/
theorem tab_1_normal_abelian_lower_bound (G : Type) [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (hab : IsMulCommutative A) :
    A ≤ fittingSubgroup G ∧
    (fittingSubgroup G).index * maxCharDeg (fittingSubgroup G) ≤ A.index :=
  MoretoZeros.Proofs.tab_1_normal_abelian_lower_bound_proved G A hab

end MoretoZeros.Paper
