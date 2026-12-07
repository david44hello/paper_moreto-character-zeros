module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Defs.CharacterZeros
public import MoretoZeros.Defs.Families
public import MoretoZeros.Proofs.FrobeniusChars
public import MoretoZeros.Proofs.Part2aSuzuki
public import MoretoZeros.Proofs.PadicTraceSum
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem 1.2(b): Unbounded Central Index via the 2-Adic Ring Extension Group `H_n`

Proves `thm_1_2b_disproof_central_index_proved` (`C04`) and
`thm_1_2b_central_index_unbounded_proved` (`C05`) unconditionally from Lean's standard axioms:
- `Part2bGroup n = Multiplicative (RingR2 n) ⋊ C62` (`n ≥ 2`) is solvable of order `62 · 2^{5n}`.
- Its Fitting subgroup is `F(H_n) = {x : x.right.2 = 1} ≃* Multiplicative (RingR2 n) ⋊ ℤˣ`,
  nonabelian of index `31` and derived length `2`.
- Its center `Z(F(H_n))` is `{⟨ofAdd a, (1, 1)⟩ : 2 * a = 0}` of constant order `32`, giving
  central index `|H_n : Z(F(H_n))| = 62 · 2^{5n - 5}`.
- Its normal abelian subgroup `A_n = range inl ≤ F(H_n)` has index `62`, with exactly `62`
  conjugacy classes of `H_n` outside `A_n` (`60` for `u ≠ 1`, `2` for `(-1, 1)`).
- Every `χ ∈ Irr(H_n)` is nonvanishing on `A_n` (Clifford restriction + odd `±1` sum for order-2
  characters and `padic_cosine_sum_ne_zero` for order `≥ 4`), while `Ind_{A_n}^{H_n}(λ₀)` vanishes
  on all `62` classes outside `A_n`, yielding exact `m(H_n) = 62`.
-/

namespace MoretoZeros.Proofs

open MoretoZeros
open scoped commutatorElement

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Part 1: Constant-Coefficient Homomorphism and `RingR2 n` Helpers -/

/-- Ring homomorphism `a ↦ a.coeff 0 : RingR2 n →+* GF2 5` for `n ≥ 1`. -/
noncomputable def ringR2ConstantCoeff (n : ℕ) (hn : 1 ≤ n) : RingR2 n →+* GF2 5 where
  toFun a := a.coeff ⟨0, by omega⟩
  map_one' := by
    have h1 : (1 : RingR2 n) = WittVector.truncate n (1 : WittVector 2 (GF2 5)) := (map_one _).symm
    rw [h1, WittVector.coeff_truncate]
    exact map_one (WittVector.constantCoeff (p := 2) (R := GF2 5))
  map_mul' a b := by
    obtain ⟨x, rfl⟩ := WittVector.truncateFun_surjective (p := 2) (n := n) (R := GF2 5) a
    obtain ⟨y, rfl⟩ := WittVector.truncateFun_surjective (p := 2) (n := n) (R := GF2 5) b
    change (WittVector.truncate n x * WittVector.truncate n y).coeff ⟨0, by omega⟩ =
      (WittVector.truncate n x).coeff ⟨0, by omega⟩ * (WittVector.truncate n y).coeff ⟨0, by omega⟩
    rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact map_mul (WittVector.constantCoeff (p := 2) (R := GF2 5)) x y
  map_zero' := TruncatedWittVector.coeff_zero 2 n (GF2 5) ⟨0, by omega⟩
  map_add' a b := by
    obtain ⟨x, rfl⟩ := WittVector.truncateFun_surjective (p := 2) (n := n) (R := GF2 5) a
    obtain ⟨y, rfl⟩ := WittVector.truncateFun_surjective (p := 2) (n := n) (R := GF2 5) b
    change (WittVector.truncate n x + WittVector.truncate n y).coeff ⟨0, by omega⟩ =
      (WittVector.truncate n x).coeff ⟨0, by omega⟩ + (WittVector.truncate n y).coeff ⟨0, by omega⟩
    rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact map_add (WittVector.constantCoeff (p := 2) (R := GF2 5)) x y

lemma c62ToRingR2_neg_one (n : ℕ) : c62ToRingR2 n (-1, 1) = -1 := by
  have h1 : c62ToRingR2 n (1, 1) = 1 := map_one (c62ToRingR2 n)
  have hrel : c62ToRingR2 n (-1, 1) = -c62ToRingR2 n (1, 1) := by
    change (((-1 : ℤˣ) : ℤ) : RingR2 n) * WittVector.truncate n (WittVector.teichmuller 2 ((1 : (GF2 5)ˣ) : GF2 5)) =
      -((((1 : ℤˣ) : ℤ) : RingR2 n) * WittVector.truncate n (WittVector.teichmuller 2 ((1 : (GF2 5)ˣ) : GF2 5)))
    simp
  rw [hrel, h1]

lemma ringR2_two_ne_zero {n : ℕ} (hn : 2 ≤ n) : (2 : RingR2 n) ≠ 0 := by
  intro h2
  have h1 : (2 : RingR2 n) * 1 = 0 := by simpa using h2
  have hc0 : (1 : RingR2 n).coeff ⟨0, by omega⟩ = 0 :=
    (ringR2_two_mul_eq_zero_iff (1 : RingR2 n)).mp h1 ⟨0, by omega⟩ (by show 0 + 1 < n; omega)
  have h1c : (1 : RingR2 n).coeff ⟨0, by omega⟩ = 1 :=
    map_one (ringR2ConstantCoeff n (by omega))
  rw [h1c] at hc0
  exact one_ne_zero hc0

lemma ringR2_one_sub_c62_isUnit {n : ℕ} (hn : 1 ≤ n) (ε : ℤˣ) {u : (GF2 5)ˣ} (hu : u ≠ 1) :
    IsUnit (1 - c62ToRingR2 n (ε, u)) := by
  apply ringR2_isUnit_of_coeff_zero_ne_zero hn
  change ringR2ConstantCoeff n hn (1 - c62ToRingR2 n (ε, u)) ≠ 0
  rw [map_sub, map_one]
  change (1 : GF2 5) - (c62ToRingR2 n (ε, u)).coeff ⟨0, by omega⟩ ≠ 0
  rw [ringR2_coeff_zero_c62 hn ε u]
  intro hsub
  have hu1 : (u : GF2 5) = 1 := (sub_eq_zero.mp hsub).symm
  exact hu (Units.ext hu1)

lemma ringR2_c62_sub_one_isUnit {n : ℕ} (hn : 1 ≤ n) (ε : ℤˣ) {u : (GF2 5)ˣ} (hu : u ≠ 1) :
    IsUnit (c62ToRingR2 n (ε, u) - 1) := by
  have h := ringR2_one_sub_c62_isUnit hn ε hu
  have hneg : c62ToRingR2 n (ε, u) - 1 = -(1 - c62ToRingR2 n (ε, u)) := by ring
  rw [hneg]
  exact h.neg

lemma zmodExpUnit_injective (n : ℕ) : Function.Injective (zmodExpUnit n) := by
  intro a b hab
  have hval : (zmodExpUnit n a : ℂ) = (zmodExpUnit n b : ℂ) := congr_arg Units.val hab
  simp only [zmodExpUnit_val, Complex.exp_eq_exp_iff_exists_int] at hval
  obtain ⟨k, hk⟩ := hval
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  have h2n_pos : (0 : ℕ) < 2 ^ n := pow_pos (by norm_num) n
  have h2n_ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  have hdiv : ((a.val : ℂ) / (2 ^ n : ℂ)) = ((b.val : ℂ) / (2 ^ n : ℂ)) + (k : ℂ) := by
    have hk' : (2 * Real.pi * Complex.I) * ((a.val : ℂ) / (2 ^ n : ℂ)) =
        (2 * Real.pi * Complex.I) * ((b.val : ℂ) / (2 ^ n : ℂ) + (k : ℂ)) := by
      have : (2 * Real.pi * Complex.I) * ((b.val : ℂ) / (2 ^ n : ℂ) + (k : ℂ)) =
          2 * Real.pi * Complex.I * (b.val : ℂ) / (2 ^ n : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        ring
      rw [this, ← hk]
      ring
    exact mul_left_cancel₀ h2piI hk'
  have hmul : (a.val : ℂ) = (b.val : ℂ) + (k : ℂ) * (2 ^ n : ℂ) := by
    have h1 := congr_arg (fun z : ℂ => z * (2 ^ n : ℂ)) hdiv
    rw [div_mul_cancel₀ _ h2n_ne, add_mul, div_mul_cancel₀ _ h2n_ne] at h1
    exact h1
  have hint_c : ((a.val : ℤ) : ℂ) = (((b.val : ℤ) + k * (2 ^ n : ℤ) : ℤ) : ℂ) := by
    push_cast
    exact hmul
  have hint : (a.val : ℤ) = (b.val : ℤ) + k * (2 ^ n : ℤ) := Int.cast_injective hint_c
  have ha_lt : (a.val : ℤ) < (2 ^ n : ℤ) := by exact_mod_cast a.val_lt
  have hb_lt : (b.val : ℤ) < (2 ^ n : ℤ) := by exact_mod_cast b.val_lt
  have ha_nn : (0 : ℤ) ≤ a.val := Int.natCast_nonneg _
  have hb_nn : (0 : ℤ) ≤ b.val := Int.natCast_nonneg _
  have hk0 : k = 0 := by nlinarith
  have hval_eq : a.val = b.val := by
    subst hk0
    omega
  have : NeZero (2 ^ n) := ⟨Nat.ne_of_gt h2n_pos⟩
  exact (ZMod.val_injective (2 ^ n)) hval_eq

lemma c62_card : Nat.card C62 = 62 := by
  rw [Nat.card_prod]
  have h1 : Nat.card ℤˣ = 2 := by
    rw [Nat.card_eq_fintype_card]
    exact (by decide : Fintype.card ℤˣ = 2)
  have h2 : Nat.card (GF2 5)ˣ = 31 := by
    rw [gf2_units_card (d := 5) (by norm_num)]
    norm_num
  rw [h1, h2]

lemma part2bGroup_card (n : ℕ) : Nat.card (Part2bGroup n) = 62 * 2 ^ (5 * n) := by
  rw [Nat.card_congr (semidirectEquivProd (part2bAction n)), Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, ringR2_card n, c62_card, mul_comm]

/-! ### Part 2: Fitting Subgroup, Center, Derived Length, and Normal Abelian Subgroup -/

/-- Action of `ℤˣ = {±1}` on `Multiplicative (RingR2 n)` by sign multiplication. -/
noncomputable def part2bInvAction (n : ℕ) : ℤˣ →* MulAut (Multiplicative (RingR2 n)) :=
  (part2bAction n).comp
    { toFun := fun ε => (ε, 1)
      map_one' := rfl
      map_mul' := fun _ _ => by ext <;> simp }

/-- The Sylow 2-subgroup `F(H_n) ≅ Multiplicative (RingR2 n) ⋊ ℤˣ` of `Part2bGroup n`. -/
abbrev Part2bFit (n : ℕ) : Type :=
  Multiplicative (RingR2 n) ⋊[part2bInvAction n] ℤˣ

/-- Action of `𝔽_{32}ˣ` on `Part2bFit n` acting on the `RingR2 n` factor and trivially on `ℤˣ`. -/
noncomputable def part2bOddAction (n : ℕ) : (GF2 5)ˣ →* MulAut (Part2bFit n) where
  toFun u :=
    { toFun := fun x => ⟨part2bAction n (1, u) x.left, x.right⟩
      invFun := fun x => ⟨part2bAction n (1, u⁻¹) x.left, x.right⟩
      left_inv := fun ⟨a, ε⟩ => by
        apply SemidirectProduct.ext
        · change part2bAction n (1, u⁻¹) (part2bAction n (1, u) a) = a
          rw [← MulAut.mul_apply, ← map_mul]
          have h1 : ((1 : ℤˣ), u⁻¹) * ((1 : ℤˣ), u) = 1 := by ext <;> simp
          rw [h1, map_one, MulAut.one_apply]
        · rfl
      right_inv := fun ⟨a, ε⟩ => by
        apply SemidirectProduct.ext
        · change part2bAction n (1, u) (part2bAction n (1, u⁻¹) a) = a
          rw [← MulAut.mul_apply, ← map_mul]
          have h1 : ((1 : ℤˣ), u) * ((1 : ℤˣ), u⁻¹) = 1 := by ext <;> simp
          rw [h1, map_one, MulAut.one_apply]
        · rfl
      map_mul' := fun ⟨a₁, ε₁⟩ ⟨a₂, ε₂⟩ => by
        apply SemidirectProduct.ext
        · change part2bAction n (1, u) (a₁ * part2bAction n (ε₁, 1) a₂) =
            part2bAction n (1, u) a₁ * part2bAction n (ε₁, 1) (part2bAction n (1, u) a₂)
          rw [map_mul, ← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul]
          have hcomm : ((1 : ℤˣ), u) * (ε₁, (1 : (GF2 5)ˣ)) = (ε₁, (1 : (GF2 5)ˣ)) * ((1 : ℤˣ), u) := by
            ext <;> simp
          rw [hcomm]
        · rfl }
  map_one' := by
    apply MulEquiv.ext; rintro ⟨a, ε⟩
    apply SemidirectProduct.ext
    · change part2bAction n (1, 1) a = a
      have h1 : ((1 : ℤˣ), (1 : (GF2 5)ˣ)) = 1 := rfl
      rw [h1, map_one, MulAut.one_apply]
    · rfl
  map_mul' u v := by
    apply MulEquiv.ext; rintro ⟨a, ε⟩
    apply SemidirectProduct.ext
    · change part2bAction n (1, u * v) a = part2bAction n (1, u) (part2bAction n (1, v) a)
      rw [← MulAut.mul_apply, ← map_mul]
      have h1 : ((1 : ℤˣ), u) * ((1 : ℤˣ), v) = ((1 : ℤˣ), u * v) := by ext <;> simp
      rw [h1]
    · rfl

/-- Canonical isomorphism `Part2bGroup n ≃* Part2bFit n ⋊ (GF2 5)ˣ`. -/
noncomputable def part2bReassocEquiv (n : ℕ) :
    Part2bGroup n ≃* (Part2bFit n ⋊[part2bOddAction n] (GF2 5)ˣ) where
  toFun x := ⟨⟨x.left, x.right.1⟩, x.right.2⟩
  invFun y := ⟨y.left.left, (y.left.right, y.right)⟩
  left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  map_mul' := fun ⟨a₁, ⟨ε₁, u₁⟩⟩ ⟨a₂, ⟨ε₂, u₂⟩⟩ => by
    apply SemidirectProduct.ext
    · apply SemidirectProduct.ext
      · change a₁ * part2bAction n (ε₁, u₁) a₂ =
          a₁ * part2bAction n (ε₁, 1) (part2bAction n (1, u₁) a₂)
        rw [← MulAut.mul_apply, ← map_mul]
        have h1 : (ε₁, (1 : (GF2 5)ˣ)) * ((1 : ℤˣ), u₁) = (ε₁, u₁) := by ext <;> simp
        rw [h1]
      · rfl
    · rfl

private lemma part2b_fittingSubgroup_map_le {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (fittingSubgroup G).map e.toMonoidHom ≤ fittingSubgroup H := by
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le fun N ⟨hNn, hNnil⟩ => ?_
  have : N.Normal := hNn
  have : Group.IsNilpotent N := hNnil
  have hmap_norm : (N.map e.toMonoidHom).Normal :=
    { conj_mem := fun y hy g => by
        rcases hy with ⟨x, hx, rfl⟩
        refine ⟨e.symm g * x * (e.symm g)⁻¹, hNn.conj_mem x hx (e.symm g), ?_⟩
        simp [map_mul, map_inv] }
  have hmap_nil : Group.IsNilpotent (N.map e.toMonoidHom) :=
    Group.nilpotent_of_mulEquiv (MulEquiv.subgroupMap e N)
  have hle : N.map e.toMonoidHom ≤ fittingSubgroup H := le_sSup ⟨hmap_norm, hmap_nil⟩
  exact Subgroup.map_le_iff_le_comap.mp hle

private lemma part2b_fittingSubgroup_map_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (fittingSubgroup G).map e.toMonoidHom = fittingSubgroup H := by
  apply le_antisymm (part2b_fittingSubgroup_map_le e)
  have h2 := part2b_fittingSubgroup_map_le e.symm
  intro y hy
  exact ⟨e.symm y, h2 ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

lemma part2bFit_card (n : ℕ) : Nat.card (Part2bFit n) = 2 * 2 ^ (5 * n) := by
  rw [Nat.card_congr (semidirectEquivProd (part2bInvAction n)), Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, ringR2_card n]
  have h1 : Nat.card ℤˣ = 2 := by
    rw [Nat.card_eq_fintype_card]
    exact (by decide : Fintype.card ℤˣ = 2)
  rw [h1, mul_comm]

lemma part2b_mem_fittingSubgroup_iff {n : ℕ} (hn : 1 ≤ n) (x : Part2bGroup n) :
    x ∈ fittingSubgroup (Part2bGroup n) ↔ x.right.2 = 1 := by
  have hP : IsPGroup 2 (Part2bFit n) := by
    apply IsPGroup.of_card
    rw [part2bFit_card n, show 2 * 2 ^ (5 * n) = 2 ^ (5 * n + 1) by ring]
  have hcop : Nat.Coprime (Nat.card (GF2 5)ˣ) 2 := by
    rw [gf2_units_card (d := 5) (by norm_num)]
    norm_num
  have hfaith : Function.Injective (part2bOddAction n) := by
    intro u v huv
    have h1 := congr_arg (fun f : MulAut (Part2bFit n) =>
      (Multiplicative.toAdd (f ⟨Multiplicative.ofAdd 1, 1⟩).left).coeff ⟨0, by omega⟩) huv
    have hu_eq : (Multiplicative.toAdd ((part2bOddAction n u) ⟨Multiplicative.ofAdd 1, 1⟩).left).coeff
        ⟨0, by omega⟩ = (u : GF2 5) := by
      change (c62ToRingR2 n (1, u) * 1).coeff ⟨0, by omega⟩ = (u : GF2 5)
      rw [mul_one, ringR2_coeff_zero_c62 hn 1 u]
    have hv_eq : (Multiplicative.toAdd ((part2bOddAction n v) ⟨Multiplicative.ofAdd 1, 1⟩).left).coeff
        ⟨0, by omega⟩ = (v : GF2 5) := by
      change (c62ToRingR2 n (1, v) * 1).coeff ⟨0, by omega⟩ = (v : GF2 5)
      rw [mul_one, ringR2_coeff_zero_c62 hn 1 v]
    rw [hu_eq, hv_eq] at h1
    exact Units.ext h1
  have hfit_eq := fittingSubgroup_semidirectProduct_eq_inl (part2bOddAction n) hP hcop hfaith
  have hmap := part2b_fittingSubgroup_map_mulEquiv (part2bReassocEquiv n)
  rw [hfit_eq] at hmap
  constructor
  · intro hx
    have hmem : part2bReassocEquiv n x ∈ MonoidHom.range SemidirectProduct.inl := by
      rw [← hmap]; exact ⟨x, hx, rfl⟩
    rcases hmem with ⟨q, hq⟩
    simpa [part2bReassocEquiv] using congr_arg SemidirectProduct.right hq.symm
  · intro hx
    have hmem : part2bReassocEquiv n x ∈ (fittingSubgroup (Part2bGroup n)).map
        (part2bReassocEquiv n).toMonoidHom := by
      rw [hmap]
      refine ⟨⟨x.left, x.right.1⟩, ?_⟩
      apply SemidirectProduct.ext
      · rfl
      · exact hx.symm
    rcases hmem with ⟨y, hy, hyx⟩
    rwa [← (part2bReassocEquiv n).injective hyx]

/-- Isomorphism `fittingSubgroup (Part2bGroup n) ≃* Part2bFit n`. -/
noncomputable def part2bFittingEquiv (n : ℕ) (hn : 1 ≤ n) :
    fittingSubgroup (Part2bGroup n) ≃* Part2bFit n where
  toFun x := ⟨x.1.left, x.1.right.1⟩
  invFun y := ⟨⟨y.left, (y.right, 1)⟩, (part2b_mem_fittingSubgroup_iff hn _).mpr rfl⟩
  left_inv x := by
    apply Subtype.ext
    have hx : x.1.right.2 = 1 := (part2b_mem_fittingSubgroup_iff hn x.1).mp x.2
    apply SemidirectProduct.ext
    · rfl
    · exact Prod.ext rfl hx.symm
  right_inv _ := rfl
  map_mul' := fun ⟨⟨a₁, ⟨ε₁, u₁⟩⟩, h₁⟩ ⟨⟨a₂, ⟨ε₂, u₂⟩⟩, h₂⟩ => by
    have hu₁ : u₁ = 1 := (part2b_mem_fittingSubgroup_iff hn _).mp h₁
    apply SemidirectProduct.ext
    · change a₁ * part2bAction n (ε₁, u₁) a₂ = a₁ * part2bAction n (ε₁, 1) a₂
      rw [hu₁]
    · rfl

lemma part2bFit_noncomm {n : ℕ} (hn : 2 ≤ n) : ¬ IsMulCommutative (Part2bFit n) := by
  intro hcomm
  let a : Part2bFit n := ⟨Multiplicative.ofAdd 1, 1⟩
  let b : Part2bFit n := ⟨1, -1⟩
  have hmul : a * b = b * a := hcomm.is_comm.comm a b
  have hleft := congr_arg (fun z : Part2bFit n => Multiplicative.toAdd z.left) hmul
  change (1 : RingR2 n) + c62ToRingR2 n (1, 1) * 0 =
    0 + c62ToRingR2 n (-1, 1) * 1 at hleft
  rw [c62ToRingR2_neg_one n, mul_zero, add_zero, zero_add, mul_one] at hleft
  have h2 : (2 : RingR2 n) = 0 := by
    calc (2 : RingR2 n) = (1 : RingR2 n) - (-1 : RingR2 n) := by ring
      _ = 0 := sub_eq_zero.mpr hleft
  exact ringR2_two_ne_zero hn h2

lemma part2bFit_mem_center_iff {n : ℕ} (hn : 2 ≤ n) (x : Part2bFit n) :
    x ∈ Subgroup.center (Part2bFit n) ↔ x.right = 1 ∧ 2 * Multiplicative.toAdd x.left = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx
    have h1 := hx ⟨Multiplicative.ofAdd 1, 1⟩
    have h1L := congr_arg (fun z : Part2bFit n => Multiplicative.toAdd z.left) h1
    change (1 : RingR2 n) + c62ToRingR2 n (1, 1) * Multiplicative.toAdd x.left =
      Multiplicative.toAdd x.left + c62ToRingR2 n (x.right, 1) * 1 at h1L
    have h11 : c62ToRingR2 n (1, 1) = 1 := map_one (c62ToRingR2 n)
    have heps : x.right = 1 := by
      rcases Int.units_eq_one_or x.right with h | h
      · exact h
      · exfalso
        rw [h, h11, c62ToRingR2_neg_one n, one_mul, mul_one] at h1L
        have h2 : (2 : RingR2 n) = 0 := by linear_combination h1L
        exact ringR2_two_ne_zero hn h2
    have h2 := hx ⟨1, -1⟩
    have h2L := congr_arg (fun z : Part2bFit n => Multiplicative.toAdd z.left) h2
    change (0 : RingR2 n) + c62ToRingR2 n (-1, 1) * Multiplicative.toAdd x.left =
      Multiplicative.toAdd x.left + c62ToRingR2 n (x.right, 1) * 0 at h2L
    rw [c62ToRingR2_neg_one n, zero_add, neg_one_mul, mul_zero, add_zero] at h2L
    refine ⟨heps, ?_⟩
    linear_combination -h2L
  · rintro ⟨heps, h2x⟩ ⟨a, δ⟩
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd a + c62ToRingR2 n (δ, 1) * Multiplicative.toAdd x.left =
        Multiplicative.toAdd x.left + c62ToRingR2 n (x.right, 1) * Multiplicative.toAdd a
      have h11 : c62ToRingR2 n (1, 1) = 1 := map_one (c62ToRingR2 n)
      rw [heps, h11, one_mul]
      rcases Int.units_eq_one_or δ with rfl | rfl
      · rw [h11, one_mul, add_comm]
      · rw [c62ToRingR2_neg_one n, neg_one_mul]
        linear_combination -h2x
    · change δ * x.right = x.right * δ
      rw [mul_comm]

lemma part2bFit_center_card {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Subgroup.center (Part2bFit n)) = 32 := by
  let e : Subgroup.center (Part2bFit n) ≃ GF2 5 :=
    { toFun := fun z => (Multiplicative.toAdd z.1.left).coeff ⟨n - 1, by omega⟩
      invFun := fun c =>
        let a : RingR2 n := TruncatedWittVector.mk 2 (fun i => if i.val + 1 = n then c else 0)
        ⟨⟨Multiplicative.ofAdd a, 1⟩, (part2bFit_mem_center_iff hn _).mpr ⟨rfl, by
          rw [toAdd_ofAdd, ringR2_two_mul_eq_zero_iff]
          intro i hi
          rw [TruncatedWittVector.coeff_mk]
          have hne : i.val + 1 ≠ n := by omega
          simp [hne]⟩⟩
      left_inv := fun ⟨⟨a, ε⟩, hz⟩ => by
        obtain ⟨heps, h2a⟩ := (part2bFit_mem_center_iff hn ⟨a, ε⟩).mp hz
        have hzero := (ringR2_two_mul_eq_zero_iff (Multiplicative.toAdd a)).mp h2a
        apply Subtype.ext
        apply SemidirectProduct.ext
        · apply Multiplicative.toAdd.injective
          rw [toAdd_ofAdd]
          ext i
          rw [TruncatedWittVector.coeff_mk]
          by_cases hi : i.val + 1 = n
          · simp only [hi, ↓reduceIte]
            congr 1
            exact Fin.ext (show n - 1 = i.val by omega)
          · simp only [hi, ↓reduceIte]
            have hlt : i.val < n := i.isLt
            exact (hzero i (by omega)).symm
        · exact heps.symm
      right_inv := fun c => by
        change (TruncatedWittVector.mk 2 (fun i : Fin n => if i.val + 1 = n then c else 0)).coeff
          ⟨n - 1, by omega⟩ = c
        rw [TruncatedWittVector.coeff_mk]
        have h1 : n - 1 + 1 = n := by omega
        simp [h1] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, gf2_fintype_card (d := 5) (by norm_num)]
  norm_num

lemma part2bFit_derivedLength {n : ℕ} (hn : 2 ≤ n) : derivedLength (Part2bFit n) = 2 := by
  apply derivedLength_eq_of_derivedSeries (n := 2) (by norm_num)
  · have h1 : derivedSeries (Part2bFit n) 1 ≤
        MonoidHom.ker (SemidirectProduct.rightHom (N := Multiplicative (RingR2 n))
          (G := ℤˣ) (φ := part2bInvAction n)) := by
      rw [derivedSeries_one]
      change ⁅(⊤ : Subgroup (Part2bFit n)), ⊤⁆ ≤ _
      rw [Subgroup.commutator_le]
      intro x _ y _
      rw [MonoidHom.mem_ker, commutatorElement_def]
      change x.right * y.right * x.right⁻¹ * y.right⁻¹ = 1
      rw [mul_comm x.right y.right, mul_assoc y.right, mul_inv_cancel, mul_one, mul_inv_cancel]
    have hker_ab : ∀ x y : Part2bFit n,
        x ∈ MonoidHom.ker (SemidirectProduct.rightHom (N := Multiplicative (RingR2 n))
          (G := ℤˣ) (φ := part2bInvAction n)) →
        y ∈ MonoidHom.ker (SemidirectProduct.rightHom (N := Multiplicative (RingR2 n))
          (G := ℤˣ) (φ := part2bInvAction n)) →
        ⁅x, y⁆ = 1 := by
      intro ⟨a, ε⟩ ⟨b, δ⟩ hx hy
      have hε : ε = 1 := hx
      have hδ : δ = 1 := hy
      subst hε; subst hδ
      rw [commutatorElement_eq_one_iff_mul_comm]
      apply SemidirectProduct.ext
      · change a * part2bInvAction n 1 b = b * part2bInvAction n 1 a
        simp [mul_comm]
      · rfl
    rw [eq_bot_iff]
    rw [show derivedSeries (Part2bFit n) 2 = ⁅derivedSeries (Part2bFit n) 1, derivedSeries (Part2bFit n) 1⁆ from rfl]
    rw [Subgroup.commutator_le]
    intro x hx y hy
    rw [Subgroup.mem_bot]
    exact hker_ab x y (h1 hx) (h1 hy)
  · intro h1
    apply part2bFit_noncomm hn
    refine ⟨⟨fun x y => ?_⟩⟩
    have hcomm : ⁅x, y⁆ ∈ derivedSeries (Part2bFit n) 1 := by
      rw [derivedSeries_one]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    rw [h1, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm
    exact hcomm

/-! ### Part 3: Exact Conjugacy Class Count Outside `A_n` (`60 + 2 = 62`) -/

lemma part2b_conj_eq (n : ℕ) (b a : RingR2 n) (h k : C62) :
    (⟨Multiplicative.ofAdd b, h⟩ : Part2bGroup n) *
      ⟨Multiplicative.ofAdd a, k⟩ *
      (⟨Multiplicative.ofAdd b, h⟩ : Part2bGroup n)⁻¹ =
    ⟨Multiplicative.ofAdd (c62ToRingR2 n h * a + (1 - c62ToRingR2 n k) * b), k⟩ := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd (Multiplicative.ofAdd b *
      part2bAction n h (Multiplicative.ofAdd a) *
      part2bAction n (h * k) (part2bAction n h⁻¹ (Multiplicative.ofAdd b)⁻¹)) =
      c62ToRingR2 n h * a + (1 - c62ToRingR2 n k) * b
    have hinv : (Multiplicative.ofAdd b)⁻¹ = Multiplicative.ofAdd (-b) := rfl
    rw [hinv]
    change b + c62ToRingR2 n h * a + c62ToRingR2 n (h * k) * (c62ToRingR2 n h⁻¹ * (-b)) =
      c62ToRingR2 n h * a + (1 - c62ToRingR2 n k) * b
    have hhk : c62ToRingR2 n (h * k) * c62ToRingR2 n h⁻¹ = c62ToRingR2 n k := by
      rw [← map_mul]
      have : h * k * h⁻¹ = k := by
        rw [mul_comm h k, mul_assoc, mul_inv_cancel, mul_one]
      rw [this]
    calc b + c62ToRingR2 n h * a + c62ToRingR2 n (h * k) * (c62ToRingR2 n h⁻¹ * (-b))
        = b + c62ToRingR2 n h * a + (c62ToRingR2 n (h * k) * c62ToRingR2 n h⁻¹) * (-b) := by ring
      _ = b + c62ToRingR2 n h * a + c62ToRingR2 n k * (-b) := by rw [hhk]
      _ = c62ToRingR2 n h * a + (1 - c62ToRingR2 n k) * b := by ring
  · change h * k * h⁻¹ = k
    rw [mul_comm h k, mul_assoc, mul_inv_cancel, mul_one]

/-- Exact bijection between conjugacy classes of `Part2bGroup n` outside `A_n = range inl`
and `{p : C62 // p.2 ≠ 1} ⊕ Bool` (`60 + 2 = 62` classes). -/
lemma part2b_conjClasses_outside_card {n : ℕ} (hn : 1 ≤ n) :
    Nat.card {c : ConjClasses (Part2bGroup n) //
      ∀ a : Multiplicative (RingR2 n), ConjClasses.mk (SemidirectProduct.inl a) ≠ c} = 62 := by
  let _ : Fintype C62 := Fintype.ofFinite C62
  classical
  have hright_eq : ∀ {x y : Part2bGroup n}, IsConj x y → x.right = y.right := by
    intro x y hxy
    obtain ⟨g, hg⟩ := isConj_iff.mp hxy
    have hr := congr_arg SemidirectProduct.right hg
    change g.right * x.right * g.right⁻¹ = y.right at hr
    rw [mul_comm g.right x.right, mul_assoc, mul_inv_cancel, mul_one] at hr
    exact hr
  have h1m_neg1 : (1 : RingR2 n) - c62ToRingR2 n (-1, 1) = 2 := by
    rw [c62ToRingR2_neg_one n]; ring
  have hcoeff0_neg1 : ∀ (a b : RingR2 n) (h : C62),
      ((c62ToRingR2 n h * a + (1 - c62ToRingR2 n (-1, 1)) * b).coeff ⟨0, by omega⟩ = 0) ↔
        a.coeff ⟨0, by omega⟩ = 0 := by
    intro a b ⟨δ, v⟩
    rw [h1m_neg1]
    have h2c : (2 * b).coeff ⟨0, by omega⟩ = 0 :=
      (ringR2_coeff_zero_eq_zero_iff_two_mul hn (2 * b)).mpr ⟨b, rfl⟩
    have hsum : (c62ToRingR2 n (δ, v) * a + 2 * b).coeff ⟨0, by omega⟩ =
        (v : GF2 5) * a.coeff ⟨0, by omega⟩ := by
      change ringR2ConstantCoeff n hn (c62ToRingR2 n (δ, v) * a + 2 * b) =
        (v : GF2 5) * a.coeff ⟨0, by omega⟩
      rw [map_add, map_mul]
      change (c62ToRingR2 n (δ, v)).coeff ⟨0, by omega⟩ * a.coeff ⟨0, by omega⟩ +
        (2 * b).coeff ⟨0, by omega⟩ = (v : GF2 5) * a.coeff ⟨0, by omega⟩
      rw [ringR2_coeff_zero_c62 hn δ v, h2c, add_zero]
    rw [hsum, mul_eq_zero]
    simp [Units.ne_zero]
  have hneg1_not_conj : ¬ IsConj (⟨1, (-1, 1)⟩ : Part2bGroup n) ⟨Multiplicative.ofAdd 1, (-1, 1)⟩ := by
    intro hconj
    obtain ⟨⟨b, h⟩, hgh⟩ := isConj_iff.mp hconj
    have hconj' := part2b_conj_eq n (Multiplicative.toAdd b) 0 h (-1, 1)
    have hL : c62ToRingR2 n h * 0 + (1 - c62ToRingR2 n (-1, 1)) * Multiplicative.toAdd b = 1 :=
      Multiplicative.ofAdd.injective (congr_arg SemidirectProduct.left (hconj'.symm.trans hgh))
    have h0 : (1 : RingR2 n).coeff ⟨0, by omega⟩ = 0 := by
      rw [← hL, hcoeff0_neg1 0 (Multiplicative.toAdd b) h]
      exact TruncatedWittVector.coeff_zero 2 n (GF2 5) ⟨0, by omega⟩
    have h1 : (1 : RingR2 n).coeff ⟨0, by omega⟩ = 1 := map_one (ringR2ConstantCoeff n hn)
    rw [h1] at h0
    exact one_ne_zero h0
  let toOut : ({p : C62 // p.2 ≠ 1} ⊕ Bool) →
      {c : ConjClasses (Part2bGroup n) //
        ∀ a : Multiplicative (RingR2 n), ConjClasses.mk (SemidirectProduct.inl a) ≠ c}
    | Sum.inl ⟨p, hp⟩ =>
      ⟨ConjClasses.mk ⟨1, p⟩, fun a heq => by
        have hr := hright_eq (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
        have : (1 : (GF2 5)ˣ) = p.2 := congr_arg Prod.snd hr
        exact hp this.symm⟩
    | Sum.inr false =>
      ⟨ConjClasses.mk ⟨1, (-1, 1)⟩, fun a heq => by
        have hr := hright_eq (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
        exact (by decide : (1 : ℤˣ) ≠ -1) (congr_arg Prod.fst hr)⟩
    | Sum.inr true =>
      ⟨ConjClasses.mk ⟨Multiplicative.ofAdd 1, (-1, 1)⟩, fun a heq => by
        have hr := hright_eq (ConjClasses.mk_eq_mk_iff_isConj.mp heq)
        exact (by decide : (1 : ℤˣ) ≠ -1) (congr_arg Prod.fst hr)⟩
  have hbij : Function.Bijective toOut := by
    constructor
    · intro x y hxy
      have hmk : (toOut x).1 = (toOut y).1 := congr_arg Subtype.val hxy
      rcases x with ⟨⟨ε₁, u₁⟩, hu₁⟩ | b₁ <;> rcases y with ⟨⟨ε₂, u₂⟩, hu₂⟩ | b₂
      · have hr := hright_eq (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
        exact congr_arg Sum.inl (Subtype.ext hr)
      · cases b₂ <;> exact absurd (congr_arg Prod.snd (hright_eq (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))) hu₁
      · cases b₁ <;> exact absurd (congr_arg Prod.snd (hright_eq (ConjClasses.mk_eq_mk_iff_isConj.mp hmk))).symm hu₂
      · cases b₁ <;> cases b₂
        · rfl
        · exact absurd (ConjClasses.mk_eq_mk_iff_isConj.mp hmk) hneg1_not_conj
        · exact absurd (ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm) hneg1_not_conj
        · rfl
    · rintro ⟨c, hc⟩
      rcases ConjClasses.exists_rep c with ⟨g, rfl⟩
      rcases g with ⟨a, ⟨ε, u⟩⟩
      by_cases hu : u = 1
      · subst hu
        rcases Int.units_eq_one_or ε with rfl | rfl
        · exact absurd rfl (hc a)
        · by_cases ha0 : (Multiplicative.toAdd a).coeff ⟨0, by omega⟩ = 0
          · refine ⟨Sum.inr false, Subtype.ext ?_⟩
            change ConjClasses.mk (⟨1, (-1, 1)⟩ : Part2bGroup n) = ConjClasses.mk (⟨a, (-1, 1)⟩ : Part2bGroup n)
            rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
            obtain ⟨b, hb⟩ := (ringR2_coeff_zero_eq_zero_iff_two_mul hn (Multiplicative.toAdd a)).mp ha0
            refine ⟨⟨Multiplicative.ofAdd b, 1⟩, ?_⟩
            have hc' := part2b_conj_eq n b 0 1 (-1, 1)
            rw [h1m_neg1, mul_zero, zero_add, hb] at hc'
            exact hc'
          · refine ⟨Sum.inr true, Subtype.ext ?_⟩
            change ConjClasses.mk (⟨Multiplicative.ofAdd 1, (-1, 1)⟩ : Part2bGroup n) = ConjClasses.mk (⟨a, (-1, 1)⟩ : Part2bGroup n)
            rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
            let v : (GF2 5)ˣ := Units.mk0 ((Multiplicative.toAdd a).coeff ⟨0, by omega⟩) ha0
            have hdiff0 : (Multiplicative.toAdd a - c62ToRingR2 n (1, v)).coeff ⟨0, by omega⟩ = 0 := by
              change ringR2ConstantCoeff n hn (Multiplicative.toAdd a - c62ToRingR2 n (1, v)) = 0
              rw [map_sub]
              change (Multiplicative.toAdd a).coeff ⟨0, by omega⟩ -
                (c62ToRingR2 n (1, v)).coeff ⟨0, by omega⟩ = 0
              rw [ringR2_coeff_zero_c62 hn 1 v]
              simp [v]
            obtain ⟨b, hb⟩ := (ringR2_coeff_zero_eq_zero_iff_two_mul hn _).mp hdiff0
            refine ⟨⟨Multiplicative.ofAdd b, (1, v)⟩, ?_⟩
            have hc' := part2b_conj_eq n b 1 (1, v) (-1, 1)
            rw [h1m_neg1, mul_one, hb] at hc'
            have hsum : c62ToRingR2 n (1, v) + (Multiplicative.toAdd a - c62ToRingR2 n (1, v)) =
                Multiplicative.toAdd a := by ring
            rw [hsum] at hc'
            exact hc'
      · refine ⟨Sum.inl ⟨(ε, u), hu⟩, Subtype.ext ?_⟩
        change ConjClasses.mk (⟨1, (ε, u)⟩ : Part2bGroup n) = ConjClasses.mk (⟨a, (ε, u)⟩ : Part2bGroup n)
        rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
        obtain ⟨w, hw⟩ := ringR2_one_sub_c62_isUnit hn ε hu
        refine ⟨⟨Multiplicative.ofAdd (((w⁻¹ : (RingR2 n)ˣ) : RingR2 n) * Multiplicative.toAdd a), 1⟩, ?_⟩
        have hc' := part2b_conj_eq n (((w⁻¹ : (RingR2 n)ˣ) : RingR2 n) * Multiplicative.toAdd a) 0 1 (ε, u)
        rw [mul_zero, zero_add, ← hw, ← mul_assoc, Units.mul_inv, one_mul] at hc'
        exact hc'
  rw [← Nat.card_congr (Equiv.ofBijective toOut hbij), Nat.card_sum]
  have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hsub : Nat.card {p : C62 // p.2 ≠ 1} = 60 := by
    let e : {p : C62 // p.2 ≠ 1} ≃ ℤˣ × {u : (GF2 5)ˣ // u ≠ 1} :=
      { toFun := fun ⟨⟨ε, u⟩, hu⟩ => (ε, ⟨u, hu⟩)
        invFun := fun ⟨ε, ⟨u, hu⟩⟩ => ⟨(ε, u), hu⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Nat.card_congr e, Nat.card_prod]
    have hZ : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
    have hU : Nat.card {u : (GF2 5)ˣ // u ≠ 1} = 30 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        ← Nat.card_eq_fintype_card, gf2_units_card (d := 5) (by norm_num)]
      norm_num
    rw [hZ, hU]
  rw [hsub, hbool]

/-! ### Part 4: Nonvanishing of Every `χ ∈ Irr(H_n)` on `A_n` and Exact `m(H_n) = 62` -/

lemma part2b_char_ne_zero_on_An {n : ℕ} (hn : 1 ≤ n)
    {χ : Part2bGroup n → ℂ} (hχ : IsIrrChar χ) (a : Multiplicative (RingR2 n)) :
    χ (SemidirectProduct.inl a) ≠ 0 := by
  classical
  rcases clifford_semidirectProduct (part2bAction n) hχ with ⟨_, hnz⟩ | ⟨_, _, θ, e, O, hθ, hθ_nt, he, hO, hsum, _⟩
  · exact hnz _
  · have hθ1 : θ 1 = 1 := isIrrChar_abelian_one hθ
    obtain ⟨hmul, hθnz⟩ := isIrrChar_linear_mul hθ hθ1
    let lam : Multiplicative (RingR2 n) →* ℂˣ :=
      { toFun := fun q => Units.mk0 (θ q) (hθnz q)
        map_one' := Units.ext hθ1
        map_mul' := fun q₁ q₂ => Units.ext (hmul q₁ q₂) }
    obtain ⟨b, hb⟩ := ringR2_char_eq_trace_exp n lam
    have hθ_eq : ∀ x : RingR2 n,
        θ (Multiplicative.ofAdd x) = (zmodExpUnit n (ringR2Trace n (b * x)) : ℂ) := by
      intro x
      exact hb x
    have hact_eq : ∀ (h : C62) (x : RingR2 n),
        θ (part2bAction n h (Multiplicative.ofAdd x)) =
          (zmodExpUnit n (ringR2Trace n ((c62ToRingR2 n h * b) * x)) : ℂ) := by
      intro h x
      change θ (Multiplicative.ofAdd (c62ToRingR2 n h * x)) = _
      rw [hθ_eq]
      congr 2; congr 1; ring
    have hstab_iff : ∀ h₁ h₂ : C62,
        (fun q => θ (part2bAction n h₁ q)) = (fun q => θ (part2bAction n h₂ q)) ↔
          (c62ToRingR2 n h₁ - c62ToRingR2 n h₂) * b = 0 := by
      intro h₁ h₂
      constructor
      · intro heq
        have htr : ∀ x : RingR2 n,
            ringR2Trace n ((c62ToRingR2 n h₁ * b) * x) =
              ringR2Trace n ((c62ToRingR2 n h₂ * b) * x) := by
          intro x
          have hx := congr_fun heq (Multiplicative.ofAdd x)
          rw [hact_eq h₁ x, hact_eq h₂ x] at hx
          exact zmodExpUnit_injective n (Units.ext hx)
        obtain ⟨_, _, huniq⟩ := ringR2_dual_trace n
          { toFun := fun x => ringR2Trace n ((c62ToRingR2 n h₁ * b) * x)
            map_zero' := by simp
            map_add' := fun x y => by rw [mul_add, map_add] }
        have h1eq := huniq (c62ToRingR2 n h₁ * b) (fun _ => rfl)
        have h2eq := huniq (c62ToRingR2 n h₂ * b) (fun x => htr x)
        have heqb : c62ToRingR2 n h₁ * b = c62ToRingR2 n h₂ * b := h1eq.trans h2eq.symm
        linear_combination heqb
      · intro hdiff
        funext q
        have hmul_eq : c62ToRingR2 n h₁ * b = c62ToRingR2 n h₂ * b := by linear_combination hdiff
        rw [show q = Multiplicative.ofAdd (Multiplicative.toAdd q) from rfl,
          hact_eq h₁, hact_eq h₂, hmul_eq]
    have hb_ne : b ≠ 0 := by
      intro hb0
      obtain ⟨q, hq⟩ := hθ_nt
      apply hq
      rw [hθ1, show q = Multiplicative.ofAdd (Multiplicative.toAdd q) from rfl,
        hθ_eq, hb0, zero_mul, map_zero]
      simp [zmodExpUnit_val]
    have he_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum a]
    refine mul_ne_zero he_ne ?_
    by_cases h2b : 2 * b = 0
    · -- Order-2 orbit: |O| = 31 (odd), every term is ±1
      have hneg_eq : ∀ (u : (GF2 5)ˣ),
          (fun q => θ (part2bAction n (-1, u) q)) = (fun q => θ (part2bAction n (1, u) q)) := by
        intro u
        rw [hstab_iff]
        have hsub : c62ToRingR2 n (-1, u) - c62ToRingR2 n (1, u) =
            -(2 * WittVector.truncate n (WittVector.teichmuller 2 (u : GF2 5))) := by
          change (((-1 : ℤˣ) : ℤ) : RingR2 n) * WittVector.truncate n (WittVector.teichmuller 2 (u : GF2 5)) -
            (((1 : ℤˣ) : ℤ) : RingR2 n) * WittVector.truncate n (WittVector.teichmuller 2 (u : GF2 5)) = _
          simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
          ring
        rw [hsub]
        calc -(2 * WittVector.truncate n (WittVector.teichmuller 2 (u : GF2 5))) * b
            = -(WittVector.truncate n (WittVector.teichmuller 2 (u : GF2 5)) * (2 * b)) := by ring
          _ = 0 := by rw [h2b, mul_zero, neg_zero]
      let g : (GF2 5)ˣ → (Multiplicative (RingR2 n) → ℂ) :=
        fun u q => θ (part2bAction n (1, u) q)
      have hO_eq : O = Finset.univ.image g := by
        ext ψ
        rw [hO, Finset.mem_image]
        constructor
        · rintro ⟨⟨ε, u⟩, rfl⟩
          refine ⟨u, Finset.mem_univ u, ?_⟩
          rcases Int.units_eq_one_or ε with rfl | rfl
          · rfl
          · exact (hneg_eq u).symm
        · rintro ⟨u, _, rfl⟩
          exact ⟨(1, u), rfl⟩
      have hg_inj : Function.Injective g := by
        intro u₁ u₂ hu
        have hdiff := (hstab_iff (1, u₁) (1, u₂)).mp hu
        by_contra hne
        have hu12 : u₁ * u₂⁻¹ ≠ 1 := fun h1 => hne (mul_inv_eq_one.mp h1)
        have hfac : c62ToRingR2 n (1, u₁) - c62ToRingR2 n (1, u₂) =
            c62ToRingR2 n (1, u₂) * (c62ToRingR2 n (1, u₁ * u₂⁻¹) - 1) := by
          rw [mul_sub, mul_one, ← map_mul]
          have h1 : ((1 : ℤˣ), u₂) * ((1 : ℤˣ), u₁ * u₂⁻¹) = ((1 : ℤˣ), u₁) := by
            ext
            · simp
            · simp [mul_comm u₁ u₂⁻¹, ← mul_assoc]
          rw [h1]
        have hu_u2 : IsUnit (c62ToRingR2 n (1, u₂)) :=
          ringR2_isUnit_of_coeff_zero_ne_zero hn (by
            rw [ringR2_coeff_zero_c62 hn 1 u₂]; exact Units.ne_zero u₂)
        have hu_diff : IsUnit (c62ToRingR2 n (1, u₁ * u₂⁻¹) - 1) :=
          ringR2_c62_sub_one_isUnit hn 1 hu12
        have hunit : IsUnit (c62ToRingR2 n (1, u₁) - c62ToRingR2 n (1, u₂)) := by
          rw [hfac]; exact hu_u2.mul hu_diff
        obtain ⟨w, hw⟩ := hunit
        rw [← hw] at hdiff
        have hb0 : b = 0 := by
          have := congr_arg (fun z : RingR2 n => ((w⁻¹ : (RingR2 n)ˣ) : RingR2 n) * z) hdiff
          simpa [← mul_assoc] using this
        exact hb_ne hb0
      rw [hO_eq, Finset.sum_image (fun x _ y _ h => hg_inj h)]
      apply sum_pm_one_odd_ne_zero
      · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, gf2_units_card (d := 5) (by norm_num)]
        exact ⟨15, by norm_num⟩
      · intro u _
        have hsq : (g u a) ^ 2 = 1 := by
          change θ (part2bAction n (1, u) a) ^ 2 = 1
          rw [sq, ← hmul, ← map_mul]
          have ha2 : a * a = Multiplicative.ofAdd (2 * Multiplicative.toAdd a) := by
            apply Multiplicative.toAdd.injective
            simp [two_mul]
          rw [ha2, hact_eq]
          have hzero : (c62ToRingR2 n (1, u) * b) * (2 * Multiplicative.toAdd a) = 0 := by
            calc (c62ToRingR2 n (1, u) * b) * (2 * Multiplicative.toAdd a)
                = c62ToRingR2 n (1, u) * (2 * b) * Multiplicative.toAdd a := by ring
              _ = 0 := by rw [h2b, mul_zero, zero_mul]
          rw [hzero, map_zero]
          simp [zmodExpUnit_val]
        have hfac : (g u a - 1) * (g u a + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with h1 | hm1
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left hm1)
    · -- Order ≥ 4 orbit: |O| = 62, apply padic_cosine_sum_ne_zero!
      let g : C62 → (Multiplicative (RingR2 n) → ℂ) :=
        fun h q => θ (part2bAction n h q)
      have hO_eq : O = Finset.univ.image g := by
        ext ψ
        rw [hO, Finset.mem_image]
        constructor
        · rintro ⟨h, rfl⟩; exact ⟨h, Finset.mem_univ h, rfl⟩
        · rintro ⟨h, _, rfl⟩; exact ⟨h, rfl⟩
      have hg_inj : Function.Injective g := by
        intro h₁ h₂ h12
        have hdiff := (hstab_iff h₁ h₂).mp h12
        have hfac : c62ToRingR2 n h₁ - c62ToRingR2 n h₂ =
            c62ToRingR2 n h₂ * (c62ToRingR2 n (h₁ * h₂⁻¹) - 1) := by
          rw [mul_sub, mul_one, ← map_mul]
          have : h₂ * (h₁ * h₂⁻¹) = h₁ := by
            rw [mul_comm h₁ h₂⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
          rw [this]
        have hu2 : IsUnit (c62ToRingR2 n h₂) :=
          ringR2_isUnit_of_coeff_zero_ne_zero hn (by
            rw [ringR2_coeff_zero_c62 hn h₂.1 h₂.2]; exact Units.ne_zero h₂.2)
        obtain ⟨w, hw⟩ := hu2
        rw [hfac, ← hw, mul_assoc] at hdiff
        have hdiff' : (c62ToRingR2 n (h₁ * h₂⁻¹) - 1) * b = 0 := by
          have := congr_arg (fun z : RingR2 n => ((w⁻¹ : (RingR2 n)ˣ) : RingR2 n) * z) hdiff
          simpa [← mul_assoc] using this
        rcases h12_prod : h₁ * h₂⁻¹ with ⟨ε, u⟩
        rw [h12_prod] at hdiff'
        by_cases hu : u = 1
        · subst hu
          rcases Int.units_eq_one_or ε with rfl | rfl
          · exact mul_inv_eq_one.mp h12_prod
          · exfalso
            have hneg2 : c62ToRingR2 n (-1, 1) - 1 = -2 := by
              rw [c62ToRingR2_neg_one n]; ring
            rw [hneg2] at hdiff'
            exact h2b (by linear_combination -hdiff')
        · exfalso
          obtain ⟨v, hv⟩ := ringR2_c62_sub_one_isUnit hn ε hu
          rw [← hv] at hdiff'
          have hb0 : b = 0 := by
            have := congr_arg (fun z : RingR2 n => ((v⁻¹ : (RingR2 n)ˣ) : RingR2 n) * z) hdiff'
            simpa [← mul_assoc] using this
          exact hb_ne hb0
      rw [hO_eq, Finset.sum_image (fun x _ y _ h => hg_inj h)]
      have hsplit : (∑ h : C62, g h a) =
          ∑ u : (GF2 5)ˣ,
            (Complex.exp (2 * Real.pi * Complex.I *
                ((ringR2Trace n (c62ToRingR2 n (1, u) * (b * Multiplicative.toAdd a))).val : ℂ) / (2 ^ n : ℂ)) +
             Complex.exp (2 * Real.pi * Complex.I *
                ((ringR2Trace n (c62ToRingR2 n (-1, u) * (b * Multiplicative.toAdd a))).val : ℂ) / (2 ^ n : ℂ))) := by
        change (∑ h : ℤˣ × (GF2 5)ˣ, g h a) = _
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hZuniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
        rw [hZuniv, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
        change θ (part2bAction n (1, u) (Multiplicative.ofAdd (Multiplicative.toAdd a))) +
            θ (part2bAction n (-1, u) (Multiplicative.ofAdd (Multiplicative.toAdd a))) = _
        rw [hact_eq (1, u), hact_eq (-1, u)]
        simp only [zmodExpUnit_val, mul_assoc]
      rw [hsplit]
      exact padic_cosine_sum_ne_zero hn b (Multiplicative.toAdd a)

lemma part2b_maxCharZeros {n : ℕ} (hn : 2 ≤ n) : maxCharZeros (Part2bGroup n) = 62 := by
  classical
  have : Finite (ConjClasses (Part2bGroup n)) := Quotient.finite _
  have hle : ∀ χ : Part2bGroup n → ℂ, IsIrrChar χ → charZeroClassCount χ ≤ 62 := by
    intro χ hχ
    rw [← part2b_conjClasses_outside_card (n := n) (by omega)]
    let f : {c : ConjClasses (Part2bGroup n) // ∀ g : Part2bGroup n, ConjClasses.mk g = c → χ g = 0} →
        {c : ConjClasses (Part2bGroup n) //
          ∀ a : Multiplicative (RingR2 n), ConjClasses.mk (SemidirectProduct.inl a) ≠ c} :=
      fun ⟨c, hc⟩ => ⟨c, fun a heq => part2b_char_ne_zero_on_An (by omega) hχ a (hc _ heq)⟩
    have hf : Function.Injective f := fun ⟨c₁, _⟩ ⟨c₂, _⟩ h => by
      have hc : c₁ = c₂ := congr_arg Subtype.val h
      exact Subtype.ext hc
    exact Nat.card_le_card_of_injective f hf
  -- Lower bound via induced linear character lam₀ (b = 1)
  let lam₀ : Multiplicative (RingR2 n) →* ℂˣ :=
    { toFun := fun a => zmodExpUnit n (ringR2Trace n (Multiplicative.toAdd a))
      map_one' := by
        change zmodExpUnit n (ringR2Trace n 0) = 1
        rw [map_zero]
        apply Units.ext
        simp [zmodExpUnit_val]
      map_mul' := fun x y => by
        change zmodExpUnit n (ringR2Trace n (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
        rw [map_add, zmodExpUnit_add] }
  have hfree : ∀ h : C62, h ≠ 1 → ∃ q : Multiplicative (RingR2 n),
      lam₀ (part2bAction n h q) ≠ lam₀ q := by
    intro ⟨ε, u⟩ hne
    have hdiff_ne : c62ToRingR2 n (ε, u) - 1 ≠ 0 := by
      by_cases hu : u = 1
      · subst hu
        rcases Int.units_eq_one_or ε with rfl | rfl
        · exact absurd rfl hne
        · have hneg2 : c62ToRingR2 n (-1, 1) - 1 = -2 := by
            rw [c62ToRingR2_neg_one n]; ring
          rw [hneg2, neg_ne_zero]
          exact ringR2_two_ne_zero hn
      · have : Nontrivial (RingR2 n) := nontrivial_of_ne 2 0 (ringR2_two_ne_zero hn)
        exact (ringR2_c62_sub_one_isUnit (by omega) ε hu).ne_zero
    by_contra hall
    push Not at hall
    have htr : ∀ x : RingR2 n, ringR2Trace n (c62ToRingR2 n (ε, u) * x) = ringR2Trace n (1 * x) := by
      intro x
      have hx := hall (Multiplicative.ofAdd x)
      simpa [lam₀, part2bAction] using zmodExpUnit_injective n hx
    obtain ⟨_, _, huniq⟩ := ringR2_dual_trace n (ringR2Trace n)
    have h1 := huniq (c62ToRingR2 n (ε, u)) (fun x => by simpa using (htr x).symm)
    have h2 := huniq 1 (fun x => by simp)
    exact hdiff_ne (sub_eq_zero.mpr (h1.trans h2.symm))
  let χ₀ : Part2bGroup n → ℂ := fun g =>
    if g.right = 1 then ∑ k : C62, (lam₀ (part2bAction n k⁻¹ g.left) : ℂ) else 0
  have hχ₀_irr : IsIrrChar χ₀ := indLinear_isIrrChar (part2bAction n) lam₀ hfree
  have hχ₀_ge : 62 ≤ charZeroClassCount χ₀ := by
    rw [← part2b_conjClasses_outside_card (n := n) (by omega)]
    let f : {c : ConjClasses (Part2bGroup n) //
          ∀ a : Multiplicative (RingR2 n), ConjClasses.mk (SemidirectProduct.inl a) ≠ c} →
        {c : ConjClasses (Part2bGroup n) // ∀ g : Part2bGroup n, ConjClasses.mk g = c → χ₀ g = 0} :=
      fun ⟨c, hc⟩ => ⟨c, fun g hg => by
        have hne : g.right ≠ 1 := by
          intro hr
          have hginl : g = SemidirectProduct.inl g.left := by
            apply SemidirectProduct.ext <;> simp [hr]
          rw [hginl] at hg
          exact hc g.left hg
        simp [χ₀, hne]⟩
    have hf : Function.Injective f := fun ⟨c₁, _⟩ ⟨c₂, _⟩ h => by
      have hc : c₁ = c₂ := congr_arg Subtype.val h
      exact Subtype.ext hc
    exact Nat.card_le_card_of_injective f hf
  have hχ₀_eq : charZeroClassCount χ₀ = 62 := le_antisymm (hle χ₀ hχ₀_irr) hχ₀_ge
  rw [maxCharZeros]
  apply le_antisymm
  · refine csSup_le ⟨62, χ₀, hχ₀_irr, hχ₀_eq.symm⟩ ?_
    rintro k ⟨χ, hχ, rfl⟩
    exact hle χ hχ
  · refine le_csSup ?_ ⟨χ₀, hχ₀_irr, hχ₀_eq.symm⟩
    refine ⟨62, ?_⟩
    rintro k ⟨χ, hχ, rfl⟩
    exact hle χ hχ

/-! ### Part 5: Master Theorems `C04` and `C05` -/

/-- Proof of Theorem 1.2(b) (`C04`): for every `n ≥ 2`, `H_n = Part2bGroup n` is solvable of order
`62 · 2^{5n}`, has nonabelian Fitting subgroup `F(H_n) = {x : x.right.2 = 1}` of index `31` and
derived length `2`, center `|Z(F(H_n))| = 32`, central index `62 · 2^{5n - 5}`, normal abelian
subgroup `A_n ≤ F(H_n)` of index `62`, and exact `m(H_n) = 62`. -/
theorem thm_1_2b_disproof_central_index_proved (n : ℕ) (hn : 2 ≤ n) :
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
      IsMulCommutative A ∧ A.index = 62 := by
  have hsolv : Group.IsSolvable (Part2bGroup n) := isSolvable_semidirectProduct (part2bAction n)
  have hcard : Nat.card (Part2bGroup n) = 62 * 2 ^ (5 * n) := part2bGroup_card n
  have hfit_mem : ∀ x : Part2bGroup n, x ∈ fittingSubgroup (Part2bGroup n) ↔ x.right.2 = 1 :=
    part2b_mem_fittingSubgroup_iff (by omega)
  let eF := part2bFittingEquiv n (by omega)
  have hfit_card : Nat.card (fittingSubgroup (Part2bGroup n)) = 2 * 2 ^ (5 * n) := by
    rw [Nat.card_congr eF.toEquiv, part2bFit_card n]
  have hfit_idx : (fittingSubgroup (Part2bGroup n)).index = 31 := by
    apply index_eq_of_card_mul
    rw [hfit_card, hcard]
    ring
  have hfit_noncomm : ¬ IsMulCommutative (fittingSubgroup (Part2bGroup n)) := by
    intro hcomm
    apply part2bFit_noncomm hn
    refine ⟨⟨fun x y => ?_⟩⟩
    have h := congr_arg eF (hcomm.is_comm.comm (eF.symm x) (eF.symm y))
    simpa [map_mul] using h
  have hcent_card : Nat.card (Subgroup.center (fittingSubgroup (Part2bGroup n))) = 32 := by
    let eZ : Subgroup.center (fittingSubgroup (Part2bGroup n)) ≃ Subgroup.center (Part2bFit n) :=
      { toFun := fun z => ⟨eF z.1, Subgroup.mem_center_iff.mpr fun g => by
          have h := Subgroup.mem_center_iff.mp z.2 (eF.symm g)
          have h' := congr_arg eF h
          simpa [map_mul] using h'⟩
        invFun := fun z => ⟨eF.symm z.1, Subgroup.mem_center_iff.mpr fun g => by
          have h := Subgroup.mem_center_iff.mp z.2 (eF g)
          have h' := congr_arg eF.symm h
          simpa [map_mul] using h'⟩
        left_inv := fun ⟨_, _⟩ => Subtype.ext (eF.symm_apply_apply _)
        right_inv := fun ⟨_, _⟩ => Subtype.ext (eF.apply_symm_apply _) }
    rw [Nat.card_congr eZ, part2bFit_center_card hn]
  have hcent_idx : ((Subgroup.center (fittingSubgroup (Part2bGroup n))).map
      (fittingSubgroup (Part2bGroup n)).subtype).index = 62 * 2 ^ (5 * n - 5) := by
    apply index_eq_of_card_mul
    have hmap_card : Nat.card ((Subgroup.center (fittingSubgroup (Part2bGroup n))).map
        (fittingSubgroup (Part2bGroup n)).subtype) = 32 := by
      let eM : Subgroup.center (fittingSubgroup (Part2bGroup n)) ≃
          ((Subgroup.center (fittingSubgroup (Part2bGroup n))).map
            (fittingSubgroup (Part2bGroup n)).subtype) :=
        { toFun := fun z => ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩
          invFun := fun w =>
            ⟨⟨w.1, by rcases w.2 with ⟨z, _, hzw⟩; exact hzw ▸ z.2⟩, by
              rcases w.2 with ⟨z, hz, hzw⟩
              have hsub : (⟨w.1, by rcases w.2 with ⟨z', _, hzw'⟩; exact hzw' ▸ z'.2⟩ :
                  fittingSubgroup (Part2bGroup n)) = z := Subtype.ext hzw.symm
              rwa [hsub]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Nat.card_congr eM, hcent_card]
    rw [hmap_card, hcard]
    have hpow : 2 ^ 5 * 2 ^ (5 * n - 5) = 2 ^ (5 * n) := by
      rw [← pow_add]
      congr 1
      omega
    calc 32 * (62 * 2 ^ (5 * n - 5)) = 62 * (2 ^ 5 * 2 ^ (5 * n - 5)) := by ring
      _ = 62 * 2 ^ (5 * n) := by rw [hpow]
  have hdl : derivedLength (fittingSubgroup (Part2bGroup n)) = 2 := by
    rw [derivedLength_mulEquiv eF, part2bFit_derivedLength hn]
  have hmax : maxCharZeros (Part2bGroup n) = 62 := part2b_maxCharZeros hn
  -- Normal abelian subgroup A_n = range inl
  let A : Subgroup (Part2bGroup n) := MonoidHom.range (SemidirectProduct.inl (φ := part2bAction n))
  have hA_ker : A = MonoidHom.ker (SemidirectProduct.rightHom (φ := part2bAction n)) := by
    ext ⟨a, h⟩
    simp only [A, MonoidHom.mem_range, MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right]
    constructor
    · rintro ⟨a', ha'⟩; simpa using congr_arg SemidirectProduct.right ha'.symm
    · intro hh; exact ⟨a, by apply SemidirectProduct.ext <;> simp [hh]⟩
  have hA_norm : A.Normal := by rw [hA_ker]; exact MonoidHom.normal_ker _
  have hA_le : A ≤ fittingSubgroup (Part2bGroup n) := by
    rintro x ⟨a, rfl⟩
    exact (hfit_mem _).mpr rfl
  have hA_comm : IsMulCommutative A := by
    refine ⟨⟨fun x y => ?_⟩⟩
    rcases x with ⟨_, a, rfl⟩
    rcases y with ⟨_, b, rfl⟩
    apply Subtype.ext
    change SemidirectProduct.inl a * SemidirectProduct.inl b =
      SemidirectProduct.inl b * SemidirectProduct.inl a
    rw [← map_mul, ← map_mul, mul_comm]
  have hA_card : Nat.card A = 2 ^ (5 * n) := by
    let eA : Multiplicative (RingR2 n) ≃ A :=
      { toFun := fun a => ⟨SemidirectProduct.inl a, ⟨a, rfl⟩⟩
        invFun := fun x => x.1.left
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, a, ha⟩ => by apply Subtype.ext; simp [← ha] }
    rw [← Nat.card_congr eA, Nat.card_congr Multiplicative.toAdd, ringR2_card n]
  have hA_idx : A.index = 62 := by
    apply index_eq_of_card_mul
    rw [hA_card, hcard, mul_comm]
  exact ⟨hsolv, hcard, hfit_mem, hfit_idx, hfit_noncomm, hcent_card, hcent_idx, hmax, hdl,
    A, hA_norm, hA_le, hA_comm, hA_idx⟩

/-- Proof of Theorem 1.2(b) consequence (`C05`): the central index `|G : Z(F(G))|` is not bounded
in terms of `m(G)` when `F(G)` is nonabelian (even at constant `m(G) = 62`). -/
theorem thm_1_2b_central_index_unbounded_proved :
    ¬ ∃ f : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
      Group.IsSolvable G → ¬ IsMulCommutative (fittingSubgroup G) →
      ((Subgroup.center (fittingSubgroup G)).map (fittingSubgroup G).subtype).index ≤
        f (maxCharZeros G) := by
  rintro ⟨f, hf⟩
  let n : ℕ := f 62 + 2
  have hn : 2 ≤ n := by omega
  obtain ⟨hsolv, _, _, _, hnoncomm, _, hcent_idx, hmax, _, _⟩ :=
    thm_1_2b_disproof_central_index_proved n hn
  have hbd := hf (Part2bGroup n) hsolv hnoncomm
  rw [hcent_idx, hmax] at hbd
  have hpow : 5 * n - 5 < 2 ^ (5 * n - 5) := Nat.lt_two_pow_self
  have hlt : f 62 < 62 * 2 ^ (5 * n - 5) := by
    have : f 62 < 5 * n - 5 := by omega
    omega
  omega

end MoretoZeros.Proofs
