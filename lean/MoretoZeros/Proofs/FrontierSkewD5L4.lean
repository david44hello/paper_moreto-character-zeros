module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Proofs.FrontierSkewD5Core
public import Mathlib.Tactic

@[expose] public section

namespace MoretoZeros.Proofs

open MoretoZeros
open scoped commutatorElement

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

set_option maxHeartbeats 800000

private lemma mkQ5_mem_K4 (w : GF2 5) : mkQ5 0 0 0 w ∈ skewCongruenceSubgroup 5 4 := by
  intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide)

private lemma mkQ5_mem_K3 (z w : GF2 5) : mkQ5 0 0 z w ∈ skewCongruenceSubgroup 5 3 := by
  intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide)

private lemma mkQ5_mem_K2 (y z w : GF2 5) : mkQ5 0 y z w ∈ skewCongruenceSubgroup 5 2 := by
  intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide)

private lemma mkQ5_conj_y_0 (b y z w : GF2 5) :
    mkQ5 0 b 0 0 * mkQ5 0 y z w * (mkQ5 0 b 0 0)⁻¹ =
      mkQ5 0 y z w * mkQ5 0 0 0 (b * y ^ 4 + y * b ^ 4) := by
  rw [mkQ5_inv_y, mkQ5_mul, mkQ5_mul, mkQ5_mul]
  congr 1
  · simp
  · calc b + y + 0 * 0 ^ 2 + b + (0 + 0) * 0 ^ 2 = y + (b + b) := by ring
      _ = y := by rw [gf2_add_self, add_zero]
      _ = y + 0 + 0 * 0 ^ 2 := by ring
  · simp
  · simp only [zero_add, add_zero, zero_mul, mul_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_pow (by norm_num : (4 : ℕ) ≠ 0),
      zero_pow (by norm_num : (8 : ℕ) ≠ 0)]
    calc w + b * y ^ 4 + b ^ 5 + (b + y) * b ^ 4
        = w + (b * y ^ 4 + y * b ^ 4) + (b ^ 5 + b ^ 5) := by ring
      _ = w + (b * y ^ 4 + y * b ^ 4) := by rw [gf2_add_self, add_zero]

/-- **Level 4 Complete Analysis (`K_4 ≰ ker ρ`)**:
Every irreducible representation `ρ` of `SkewPowerGroup 5` nontrivial on `K_4 = Z(Q)` has
exact degree `m = 64` AND satisfies `∑ u : (GF2 5)ˣ, ρ.character (skewAction 5 u g) ≠ 0` for all `g`. -/
theorem skew5_level4_deg_and_sum_ne_zero {m : ℕ}
    (ρ : Representation ℂ (SkewPowerGroup 5) (Fin m → ℂ)) (hρ_irr : ρ.IsIrreducible)
    (hnt4 : ∃ w : SkewPowerGroup 5, w ∈ skewCongruenceSubgroup 5 4 ∧ ρ.character w ≠ ρ.character 1) :
    m = 64 ∧ ∀ g : SkewPowerGroup 5, ∑ u : (GF2 5)ˣ, ρ.character (skewAction 5 u g) ≠ 0 := by
  classical
  have hm_pos : 0 < m := by
    by_contra h0
    have h0' : m = 0 := by omega
    subst h0'
    have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := hρ_irr.bot_ne_top
    apply hne
    exact le_antisymm bot_le (fun v _ => by rw [Subsingleton.elim v 0]; exact Submodule.zero_mem _)
  -- Step 1: Central character on K_4 = Z(Q) is (-1)^{Tr(c * w)} with c ≠ 0
  have hK4_cent : skewCongruenceSubgroup 5 4 = Subgroup.center (SkewPowerGroup 5) :=
    (skew_center_eq (by decide) (by norm_num)).symm
  have hρ_K4_scalar : ∀ w : GF2 5, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ρ (mkQ5 0 0 0 w) = ε • 1 ∧ ρ.character (mkQ5 0 0 0 w) = ε * ρ.character 1 := by
    intro w
    have hw_mem : mkQ5 0 0 0 w ∈ Subgroup.center (SkewPowerGroup 5) := by
      rw [← hK4_cent]; intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide)
    have : ρ.IsIrreducible := hρ_irr
    obtain ⟨ε, hε, _, _⟩ := isIrreducible_central_scalar ρ hw_mem
    have hsq : mkQ5 0 0 0 w * mkQ5 0 0 0 w = 1 := by
      rw [mkQ5_mul, mkQ5_one]; simp [gf2_add_self]
    have hε2 : ε ^ 2 = 1 := by
      have h1 : ρ (mkQ5 0 0 0 w) * ρ (mkQ5 0 0 0 w) = 1 := by rw [← map_mul, hsq, map_one]
      rw [hε, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul, ← sq] at h1
      simpa using congr_fun (congr_arg (fun f : Module.End ℂ (Fin m → ℂ) => f (fun _ => 1)) h1) ⟨0, hm_pos⟩
    have hpm : ε = 1 ∨ ε = -1 := by
      rcases mul_eq_zero.mp (show (ε - 1) * (ε + 1) = 0 by linear_combination hε2) with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hch : ρ.character (mkQ5 0 0 0 w) = ε * ρ.character 1 := by
      rw [Representation.character, hε, map_smul, smul_eq_mul, ← map_one ρ, ← Representation.character]
    exact ⟨ε, hpm, hε, hch⟩
  let fK4 : GF2 5 →+ ZMod 2 :=
    { toFun := fun w => if ρ.character (mkQ5 0 0 0 w) = ρ.character 1 then 0 else 1
      map_zero' := by rw [← mkQ5_one]; simp
      map_add' := fun w₁ w₂ => by
        obtain ⟨ε₁, h1, hρ1, hch1⟩ := hρ_K4_scalar w₁
        obtain ⟨ε₂, h2, hρ2, hch2⟩ := hρ_K4_scalar w₂
        have hmul : mkQ5 0 0 0 (w₁ + w₂) = mkQ5 0 0 0 w₁ * mkQ5 0 0 0 w₂ := by
          rw [mkQ5_mul]; simp
        have hch12 : ρ.character (mkQ5 0 0 0 (w₁ + w₂)) = (ε₁ * ε₂) * ρ.character 1 := by
          rw [hmul, Representation.character, map_mul, hρ1, hρ2, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, mul_one, smul_smul, map_smul, smul_eq_mul, ← map_one ρ,
            ← Representation.character]
        have hθ1_ne : ρ.character 1 ≠ 0 := by
          rw [Representation.character, map_one, LinearMap.trace_one, Module.finrank_fin_fun]
          exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
        have hneg_ne : -ρ.character 1 ≠ ρ.character 1 := by
          intro h; apply hθ1_ne
          have : (2 : ℂ) * ρ.character 1 = 0 := by linear_combination -h
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        change (if ρ.character (mkQ5 0 0 0 (w₁ + w₂)) = ρ.character 1 then (0 : ZMod 2) else 1) =
          (if ρ.character (mkQ5 0 0 0 w₁) = ρ.character 1 then 0 else 1) +
          (if ρ.character (mkQ5 0 0 0 w₂) = ρ.character 1 then 0 else 1)
        rw [hch1, hch2, hch12]
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · simp
        · simp only [one_mul, neg_mul, ↓reduceIte, hneg_ne, zero_add]
        · simp only [one_mul, neg_mul, ↓reduceIte, hneg_ne, add_zero]
        · simp only [neg_mul, mul_neg, one_mul, mul_one, neg_neg, ↓reduceIte, hneg_ne]; decide }
  obtain ⟨cK4, hcK4_eq, _⟩ := gf2_dual_trace (d := 5) (by norm_num) fK4
  have hcK4_ne : cK4 ≠ 0 := by
    intro h0
    obtain ⟨w, hw_mem, hw_ne⟩ := hnt4
    have hw_eq : w = mkQ5 0 0 0 (w.coeff 3) := by
      ext i; fin_cases i
      · exact hw_mem 0 (by decide)
      · exact hw_mem 1 (by decide)
      · exact hw_mem 2 (by decide)
      · rfl
    have hf0 : fK4 (w.coeff 3) = 0 := by rw [hcK4_eq, h0, zero_mul, map_zero]
    change (if ρ.character (mkQ5 0 0 0 (w.coeff 3)) = ρ.character 1 then (0 : ZMod 2) else 1) = 0 at hf0
    rw [← hw_eq] at hf0
    simp only [hw_ne, ↓reduceIte] at hf0
    exact one_ne_zero hf0
  -- Normalize cK4 = 1 via C_{31}-conjugation (u ↦ u^{15} is bijective on (GF2 5)ˣ)
  obtain ⟨u₀, hu₀⟩ := (gf2_pow_mersenne_bijective (d := 5) (k := 4) (by decide) (by norm_num) (by norm_num)).2
    (Units.mk0 cK4⁻¹ (inv_ne_zero hcK4_ne))
  let ρ' : Representation ℂ (SkewPowerGroup 5) (Fin m → ℂ) := ρ.comp (skewAction 5 u₀).toMonoidHom
  have hρ'_irr : ρ'.IsIrreducible := by
    let oiso : Subrepresentation ρ' ≃o Subrepresentation ρ :=
      { toFun := fun W =>
          { toSubmodule := W.toSubmodule
            apply_mem_toSubmodule := fun g v hv => by
              have h := W.apply_mem_toSubmodule ((skewAction 5 u₀).symm g) hv
              simpa [ρ'] using h }
        invFun := fun W =>
          { toSubmodule := W.toSubmodule
            apply_mem_toSubmodule := fun g v hv => W.apply_mem_toSubmodule (skewAction 5 u₀ g) hv }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact oiso.isSimpleOrder_iff.mpr hρ_irr
  have hρ'_K4 : ∀ w : GF2 5, ρ' (mkQ5 0 0 0 w) = gf2_5_trSign w • 1 := by
    intro w
    have hact : skewAction 5 u₀ (mkQ5 0 0 0 w) = mkQ5 0 0 0 (cK4⁻¹ * w) := by
      have hu₀_val : (u₀ : GF2 5) ^ (2 ^ 4 - 1) = cK4⁻¹ := by
        have := congr_arg Units.val hu₀; simpa using this
      ext i; fin_cases i
      · change (u₀ : GF2 5) ^ _ * 0 = 0; rw [mul_zero]
      · change (u₀ : GF2 5) ^ _ * 0 = 0; rw [mul_zero]
      · change (u₀ : GF2 5) ^ _ * 0 = 0; rw [mul_zero]
      · change (u₀ : GF2 5) ^ (2 ^ 4 - 1) * w = cK4⁻¹ * w; rw [hu₀_val]
    change ρ (skewAction 5 u₀ (mkQ5 0 0 0 w)) = _
    rw [hact]
    obtain ⟨ε, hpm, hρε, hchε⟩ := hρ_K4_scalar (cK4⁻¹ * w)
    rw [hρε]
    congr 1
    have hf : fK4 (cK4⁻¹ * w) = gf2TraceZ2 5 (by norm_num) w := by
      rw [hcK4_eq, ← mul_assoc, mul_inv_cancel₀ hcK4_ne, one_mul]
    change (if ρ.character (mkQ5 0 0 0 (cK4⁻¹ * w)) = ρ.character 1 then (0 : ZMod 2) else 1) =
      gf2TraceZ2 5 (by norm_num) w at hf
    have hθ1_ne : ρ.character 1 ≠ 0 := by
      rw [Representation.character, map_one, LinearMap.trace_one, Module.finrank_fin_fun]
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
    have hneg_ne : -ρ.character 1 ≠ ρ.character 1 := by
      intro h; apply hθ1_ne
      have : (2 : ℂ) * ρ.character 1 = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rw [hchε] at hf
    rcases hpm with rfl | rfl
    · simp only [one_mul, ↓reduceIte] at hf
      simp [gf2_5_trSign, ← hf, zmod2Sign_zero]
    · simp only [neg_mul, one_mul, hneg_ne, ↓reduceIte] at hf
      simp [gf2_5_trSign, ← hf, zmod2Sign_one]
  -- Step 2: Apply clifford_normal_induced_char to abelian A4 = K_3 ◁ Q on ρ'
  let A4 : Subgroup (SkewPowerGroup 5) := skewCongruenceSubgroup 5 3
  have hA4_comm : IsMulCommutative A4 := by
    refine ⟨⟨fun x y => ?_⟩⟩
    apply Subtype.ext
    have hc : ⁅x.1, y.1⁆ ∈ skewCongruenceSubgroup 5 (3 + 3) := skew_comm_mem_K x.2 y.2
    rw [skewCongruenceSubgroup_ge_d (by norm_num), Subgroup.mem_bot,
      commutatorElement_eq_one_iff_mul_comm] at hc
    exact hc
  have hnt_V : Nontrivial (Fin m → ℂ) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congr_fun h ⟨0, hm_pos⟩)⟩⟩
  obtain ⟨U4, hU4_irr⟩ := exists_irr_subrep_of_nontrivial (ρ'.comp A4.subtype) hnt_V
  have hU4_dim1 : Module.finrank ℂ U4.toSubmodule = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (ρ := U4.toRepresentation)
  let bU4 := Module.finBasisOfFinrankEq ℂ U4.toSubmodule hU4_dim1
  let v0 : Fin m → ℂ := (bU4 0).1
  have hv0_ne : v0 ≠ 0 := fun h => bU4.ne_zero 0 (Subtype.ext h)
  have heig4 : ∀ a : A4, ∃ c : ℂ, ρ' a.1 v0 = c • v0 := by
    intro a
    refine ⟨bU4.repr (U4.toRepresentation a (bU4 0)) 0, ?_⟩
    have h1 := congr_arg Subtype.val (bU4.sum_repr (U4.toRepresentation a (bU4 0)))
    simp only [Fin.sum_univ_one, Fin.isValue, Submodule.coe_smul] at h1
    exact h1.symm
  let lamFun : A4 → ℂ := fun a => Classical.choose (heig4 a)
  have hlamFun : ∀ a : A4, ρ' a.1 v0 = lamFun a • v0 := fun a => Classical.choose_spec (heig4 a)
  let μ : A4 →* ℂˣ :=
    { toFun := fun a => Units.mk0 (lamFun a) (by
        intro h0
        have h1 : ρ' (a⁻¹).1 (ρ' a.1 v0) = v0 := by
          rw [← Module.End.mul_apply, ← map_mul, Subgroup.coe_inv, inv_mul_cancel, map_one, Module.End.one_apply]
        rw [hlamFun a, h0, zero_smul, map_zero] at h1
        exact hv0_ne h1.symm)
      map_one' := by
        apply Units.ext
        have h1 := hlamFun 1
        simp only [Subgroup.coe_one, map_one, Module.End.one_apply] at h1
        exact (smul_left_injective ℂ hv0_ne (h1.symm.trans (one_smul ℂ v0).symm))
      map_mul' := fun a₁ a₂ => by
        apply Units.ext
        have h1 := hlamFun (a₁ * a₂)
        rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply, hlamFun a₂, map_smul, hlamFun a₁,
          smul_smul, mul_comm] at h1
        exact (smul_left_injective ℂ hv0_ne h1).symm }
  have hμ_eig : ∃ v : Fin m → ℂ, v ≠ 0 ∧ ∀ a : A4, ρ' a.1 v = (μ a : ℂ) • v :=
    ⟨v0, hv0_ne, hlamFun⟩
  -- Explicit formula μ(0, 0, z, w) = (-1)^{Tr(e * z + w)}
  have hμ_K4 : ∀ (w : GF2 5) (hw : mkQ5 0 0 0 w ∈ A4), (μ ⟨mkQ5 0 0 0 w, hw⟩ : ℂ) = gf2_5_trSign w := by
    intro w hw
    have h1 := hlamFun ⟨mkQ5 0 0 0 w, hw⟩
    rw [hρ'_K4 w] at h1
    exact (smul_left_injective ℂ hv0_ne h1).symm
  have hμ_z_pm : ∀ (z : GF2 5) (hz : mkQ5 0 0 z 0 ∈ A4),
      (μ ⟨mkQ5 0 0 z 0, hz⟩ : ℂ) = 1 ∨ (μ ⟨mkQ5 0 0 z 0, hz⟩ : ℂ) = -1 := by
    intro z hz
    have hsq : (⟨mkQ5 0 0 z 0, hz⟩ : A4) * ⟨mkQ5 0 0 z 0, hz⟩ = 1 := by
      apply Subtype.ext; change mkQ5 0 0 z 0 * mkQ5 0 0 z 0 = 1
      rw [mkQ5_mul, mkQ5_one]; simp [gf2_add_self]
    have h2 : (μ ⟨mkQ5 0 0 z 0, hz⟩ : ℂ) ^ 2 = 1 := by
      rw [sq, ← Units.val_mul, ← map_mul, hsq, map_one, Units.val_one]
    rcases mul_eq_zero.mp (show ((μ ⟨mkQ5 0 0 z 0, hz⟩ : ℂ) - 1) * ((μ ⟨mkQ5 0 0 z 0, hz⟩ : ℂ) + 1) = 0 by
      linear_combination h2) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hmk_z_mem : ∀ z : GF2 5, mkQ5 0 0 z 0 ∈ A4 := fun z => mkQ5_mem_K3 z 0
  have hmk_w_mem : ∀ w : GF2 5, mkQ5 0 0 0 w ∈ A4 := fun w => mkQ5_mem_K3 0 w
  let fZ : GF2 5 →+ ZMod 2 :=
    { toFun := fun z => if (μ ⟨mkQ5 0 0 z 0, hmk_z_mem z⟩ : ℂ) = 1 then 0 else 1
      map_zero' := by
        have h1 : (⟨mkQ5 0 0 0 0, hmk_z_mem 0⟩ : A4) = 1 := Subtype.ext mkQ5_one.symm
        rw [h1, map_one]; simp
      map_add' := fun z₁ z₂ => by
        have hmul : (⟨mkQ5 0 0 (z₁ + z₂) 0, hmk_z_mem (z₁ + z₂)⟩ : A4) =
            ⟨mkQ5 0 0 z₁ 0, hmk_z_mem z₁⟩ * ⟨mkQ5 0 0 z₂ 0, hmk_z_mem z₂⟩ := by
          apply Subtype.ext; change mkQ5 0 0 (z₁ + z₂) 0 = mkQ5 0 0 z₁ 0 * mkQ5 0 0 z₂ 0
          rw [mkQ5_mul]; simp
        change (if (μ ⟨mkQ5 0 0 (z₁ + z₂) 0, hmk_z_mem (z₁ + z₂)⟩ : ℂ) = 1 then (0 : ZMod 2) else 1) = _
        rw [hmul, map_mul, Units.val_mul]
        rcases hμ_z_pm z₁ (hmk_z_mem z₁) with h1 | h1 <;>
        rcases hμ_z_pm z₂ (hmk_z_mem z₂) with h2 | h2 <;>
        simp only [h1, h2, mul_neg, mul_one, neg_neg, show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte, add_zero, zero_add]
        try decide }
  obtain ⟨e, he_eq, _⟩ := gf2_dual_trace (d := 5) (by norm_num) fZ
  have hμ_formula : ∀ (z w : GF2 5) (hzw : mkQ5 0 0 z w ∈ A4),
      (μ ⟨mkQ5 0 0 z w, hzw⟩ : ℂ) = gf2_5_trSign (e * z + w) := by
    intro z w hzw
    have hmul : (⟨mkQ5 0 0 z w, hzw⟩ : A4) =
        ⟨mkQ5 0 0 z 0, hmk_z_mem z⟩ * ⟨mkQ5 0 0 0 w, hmk_w_mem w⟩ := by
      apply Subtype.ext; change mkQ5 0 0 z w = mkQ5 0 0 z 0 * mkQ5 0 0 0 w
      rw [mkQ5_mul]; simp
    rw [hmul, map_mul, Units.val_mul, hμ_K4 w (hmk_w_mem w), gf2_5_trSign_add]
    congr 1
    have hf := he_eq z
    change (if (μ ⟨mkQ5 0 0 z 0, hmk_z_mem z⟩ : ℂ) = 1 then (0 : ZMod 2) else 1) =
      gf2TraceZ2 5 (by norm_num) (e * z) at hf
    rcases hμ_z_pm z (hmk_z_mem z) with h1 | hm1
    · rw [h1]; simp only [h1, ↓reduceIte] at hf
      simp [gf2_5_trSign, ← hf, zmod2Sign_zero]
    · rw [hm1]; simp only [hm1, show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte] at hf
      simp [gf2_5_trSign, ← hf, zmod2Sign_one]
  -- Step 3: Exact inertia subgroup inertiaSubgroup A4 μ = skew5SubgroupH!
  have hinert_eq : inertiaSubgroup A4 μ = skew5SubgroupH := by
    ext g
    constructor
    · intro hg
      change g.coeff 0 = 0 ∨ g.coeff 0 = 1
      have hconj_z : ∀ z : GF2 5, gf2Trace 5 (g.coeff 0 * z ^ 2 + z * (g.coeff 0) ^ 8) = 0 := by
        intro z
        have h1 := hg ⟨mkQ5 0 0 z 0, hmk_z_mem z⟩
        have hcomm_mem : ⁅g⁻¹, mkQ5 0 0 z 0⁆ ∈ skewCongruenceSubgroup 5 4 := by
          have hg1 : g⁻¹ ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
          exact skew_comm_mem_K hg1 (hmk_z_mem z)
        have hcomm_c3 : ⁅g⁻¹, mkQ5 0 0 z 0⁆.coeff 3 =
            g⁻¹.coeff 0 * z ^ 2 + z * (g⁻¹.coeff 0) ^ 8 := by
          have hg1 : g⁻¹ ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
          have h := skew_comm_coeff_eq (d := 5) (s := 1) (t := 3) le_rfl (by omega) hg1 (hmk_z_mem z) 3 rfl
          simpa [mkQ5] using h
        have hgi0 : g⁻¹.coeff 0 = g.coeff 0 := by
          have hg1 : g ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
          have hgi1 : g⁻¹ ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
          have hm := skew_mul_coeff_lt_add hgi1 hg1 0 (by decide)
          rw [inv_mul_cancel] at hm
          change (0 : GF2 5) = g⁻¹.coeff 0 + g.coeff 0 at hm
          have := congr_arg (· + g.coeff 0) hm.symm
          rwa [add_assoc, gf2_add_self, add_zero, zero_add] at this
        have hconj_eq : g⁻¹ * mkQ5 0 0 z 0 * g =
            mkQ5 0 0 z (g.coeff 0 * z ^ 2 + z * (g.coeff 0) ^ 8) := by
          have hsp : g⁻¹ * mkQ5 0 0 z 0 * g = ⁅g⁻¹, mkQ5 0 0 z 0⁆ * mkQ5 0 0 z 0 := by
            rw [commutatorElement_def]; group
          have hcm : ⁅g⁻¹, mkQ5 0 0 z 0⁆ = mkQ5 0 0 0 (g.coeff 0 * z ^ 2 + z * (g.coeff 0) ^ 8) := by
            ext i; fin_cases i
            · exact hcomm_mem 0 (by decide)
            · exact hcomm_mem 1 (by decide)
            · exact hcomm_mem 2 (by decide)
            · change ⁅g⁻¹, mkQ5 0 0 z 0⁆.coeff 3 = g.coeff 0 * z ^ 2 + z * g.coeff 0 ^ 8
              rw [hcomm_c3, hgi0]
          rw [hsp, hcm, mkQ5_mul]; simp
        have hval := congr_arg Units.val h1
        have hsub : (⟨g⁻¹ * mkQ5 0 0 z 0 * g, by simpa using Subgroup.Normal.conj_mem inferInstance _ (hmk_z_mem z) g⁻¹⟩ : A4) =
            ⟨mkQ5 0 0 z (g.coeff 0 * z ^ 2 + z * (g.coeff 0) ^ 8), by
              rw [← hconj_eq]; simpa using Subgroup.Normal.conj_mem inferInstance _ (hmk_z_mem z) g⁻¹⟩ :=
          Subtype.ext hconj_eq
        rw [hsub, hμ_formula, hμ_formula, add_zero, gf2_5_trSign_add] at hval
        have hsign1 : gf2_5_trSign (g.coeff 0 * z ^ 2 + z * (g.coeff 0) ^ 8) = 1 :=
          mul_left_cancel₀ (gf2_5_trSign_ne_zero (e * z)) (by simpa using hval)
        exact (gf2_5_trSign_eq_one_iff _).mp hsign1
      have htr_lin : ∀ z : GF2 5, gf2Trace 5 (z * ((g.coeff 0) ^ 16 + (g.coeff 0) ^ 8)) = 0 := by
        intro z
        have h16 : gf2Trace 5 (g.coeff 0 * z ^ 2) = gf2Trace 5 (z * (g.coeff 0) ^ 16) := by
          rw [← gf2_5_trace_pow16 (g.coeff 0 * z ^ 2), mul_pow, ← pow_mul]
          norm_num; rw [gf2_5_pow_32_eq, mul_comm]
        have h0 := hconj_z z
        rw [gf2Trace_add, h16, ← gf2Trace_add, ← mul_add] at h0
        exact h0
      have hzero : (g.coeff 0) ^ 16 + (g.coeff 0) ^ 8 = 0 :=
        gf2_5_trace_nondeg fun z => by rw [mul_comm]; exact htr_lin z
      have h84 : ((g.coeff 0) ^ 8 + (g.coeff 0) ^ 4) ^ 2 = 0 := by
        rw [gf2_add_sq]; simpa [← pow_mul] using hzero
      exact (gf2_5_pow4_add_pow8_ker (g.coeff 0)).mp (eq_zero_of_pow_eq_zero h84)
    · intro hg a
      have ha_eq : a.1 = mkQ5 0 0 (a.1.coeff 2) (a.1.coeff 3) := by
        ext i; fin_cases i
        · exact a.2 0 (by decide)
        · exact a.2 1 (by decide)
        · rfl
        · rfl
      have hgi0 : g⁻¹.coeff 0 = g.coeff 0 := by
        have hg1 : g ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
        have hgi1 : g⁻¹ ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
        have hm := skew_mul_coeff_lt_add hgi1 hg1 0 (by decide)
        rw [inv_mul_cancel] at hm
        change (0 : GF2 5) = g⁻¹.coeff 0 + g.coeff 0 at hm
        have := congr_arg (· + g.coeff 0) hm.symm
        rwa [add_assoc, gf2_add_self, add_zero, zero_add] at this
      have hcomm_mem : ⁅g⁻¹, a.1⁆ ∈ skewCongruenceSubgroup 5 4 := by
        have hg1 : g⁻¹ ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
        exact skew_comm_mem_K hg1 a.2
      have hcomm_c3 : ⁅g⁻¹, a.1⁆.coeff 3 = g.coeff 0 * (a.1.coeff 2) ^ 2 + a.1.coeff 2 * (g.coeff 0) ^ 8 := by
        have hg1 : g⁻¹ ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
        have h := skew_comm_coeff_eq (d := 5) (s := 1) (t := 3) le_rfl (by omega) hg1 a.2 3 rfl
        simpa [hgi0] using h
      have hconj_eq : g⁻¹ * a.1 * g =
          mkQ5 0 0 (a.1.coeff 2) (a.1.coeff 3 + (g.coeff 0 * (a.1.coeff 2) ^ 2 + a.1.coeff 2 * (g.coeff 0) ^ 8)) := by
        set az := a.1.coeff 2
        set aw := a.1.coeff 3
        have hsp : g⁻¹ * a.1 * g = ⁅g⁻¹, a.1⁆ * a.1 := by rw [commutatorElement_def]; group
        have hcm : ⁅g⁻¹, a.1⁆ = mkQ5 0 0 0 (g.coeff 0 * az ^ 2 + az * (g.coeff 0) ^ 8) := by
          ext i; fin_cases i
          · exact hcomm_mem 0 (by decide)
          · exact hcomm_mem 1 (by decide)
          · exact hcomm_mem 2 (by decide)
          · exact hcomm_c3
        rw [hsp, hcm, ha_eq, mkQ5_mul]
        congr 1 <;> ring
      have htr0 : gf2Trace 5 (g.coeff 0 * (a.1.coeff 2) ^ 2 + a.1.coeff 2 * (g.coeff 0) ^ 8) = 0 := by
        rcases hg with h0 | h1
        · rw [h0]; simp [gf2Trace_zero]
        · rw [h1, one_mul, one_pow, mul_one, gf2Trace_add, gf2_5_trace_sq, gf2_add_self]
      apply Units.ext
      have hsub1 : (⟨g⁻¹ * a.1 * g, by simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 g⁻¹⟩ : A4) =
          ⟨mkQ5 0 0 (a.1.coeff 2) (a.1.coeff 3 + (g.coeff 0 * (a.1.coeff 2) ^ 2 + a.1.coeff 2 * (g.coeff 0) ^ 8)),
            by rw [← hconj_eq]; simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 g⁻¹⟩ :=
        Subtype.ext hconj_eq
      have hsub2 : a = ⟨mkQ5 0 0 (a.1.coeff 2) (a.1.coeff 3), ha_eq ▸ a.2⟩ := Subtype.ext ha_eq
      rw [hsub1, hμ_formula]
      conv_rhs => rw [hsub2]
      rw [hμ_formula]
      have hadd : e * a.1.coeff 2 + (a.1.coeff 3 + (g.coeff 0 * (a.1.coeff 2) ^ 2 + a.1.coeff 2 * (g.coeff 0) ^ 8)) =
          (e * a.1.coeff 2 + a.1.coeff 3) + (g.coeff 0 * (a.1.coeff 2) ^ 2 + a.1.coeff 2 * (g.coeff 0) ^ 8) := by ring
      rw [hadd, gf2_5_trSign_add, (gf2_5_trSign_eq_one_iff _).mpr htr0, mul_one]
  have hT4_norm : (inertiaSubgroup A4 μ).Normal := by rw [hinert_eq]; exact skew5SubgroupH_normal
  obtain ⟨d₀, η₀, hAT4, hη₀_irr, hm_eq, hη₀_A4, hη₀_mulA4, hρ'_out, hρ'_in⟩ :=
    clifford_normal_induced_char A4 ρ' hρ'_irr μ hμ_eig
  -- Transport η₀ along MulEquiv (inertiaSubgroup A4 μ ≃* skew5SubgroupH)
  let eH : skew5SubgroupH ≃* inertiaSubgroup A4 μ :=
    MulEquiv.subgroupCongr hinert_eq.symm
  let η : Representation ℂ skew5SubgroupH (Fin d₀ → ℂ) := η₀.comp eH.toMonoidHom
  have hη_irr : η.IsIrreducible := by
    let oiso : Subrepresentation η ≃o Subrepresentation η₀ :=
      { toFun := fun W =>
          { toSubmodule := W.toSubmodule
            apply_mem_toSubmodule := fun t v hv => by
              have h := W.apply_mem_toSubmodule (eH.symm t) hv
              simpa [η] using h }
        invFun := fun W =>
          { toSubmodule := W.toSubmodule
            apply_mem_toSubmodule := fun t v hv => W.apply_mem_toSubmodule (eH t) hv }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact oiso.isSimpleOrder_iff.mpr hη₀_irr
  have hm_16 : m = 16 * d₀ := by rw [hm_eq, hinert_eq, skew5SubgroupH_index]
  have hη_A4 : ∀ (z w : GF2 5) (hmem : mkQ5 0 0 z w ∈ skew5SubgroupH),
      η ⟨mkQ5 0 0 z w, hmem⟩ = gf2_5_trSign (e * z + w) • 1 := by
    intro z w hmem
    have hzw : mkQ5 0 0 z w ∈ A4 := by intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide)
    have h1 := hη₀_A4 ⟨mkQ5 0 0 z w, hzw⟩ (hinert_eq.symm ▸ hmem)
    rw [hμ_formula z w hzw] at h1
    exact h1
  have hη_mulA4 : ∀ (t : skew5SubgroupH) (z w : GF2 5) (hmem : mkQ5 0 0 z w ∈ skew5SubgroupH),
      η.character (t * ⟨mkQ5 0 0 z w, hmem⟩) = gf2_5_trSign (e * z + w) * η.character t := by
    intro t z w hmem
    have hzw : mkQ5 0 0 z w ∈ A4 := by intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide)
    have h1 := hη₀_mulA4 (eH t) ⟨mkQ5 0 0 z w, hzw⟩ (hinert_eq.symm ▸ hmem)
    rw [hμ_formula z w hzw] at h1
    exact h1
  have hρ'_char_out : ∀ g : SkewPowerGroup 5, g ∉ skew5SubgroupH → ρ'.character g = 0 := fun g hg =>
    hρ'_out g (hinert_eq ▸ hg)
  have hρ'_char_in : ∀ (g : SkewPowerGroup 5) (hg : g ∈ skew5SubgroupH),
      ρ'.character g = ∑ a : gf2_5_kerTr,
        η.character ⟨mkQ5 a.1 0 0 0 * g * (mkQ5 a.1 0 0 0)⁻¹,
          Subgroup.Normal.conj_mem inferInstance g hg (mkQ5 a.1 0 0 0)⟩ := by
    intro g hg
    have h1 := hρ'_in g (hinert_eq.symm ▸ hg)
    rw [h1]
    let _ : Fintype (SkewPowerGroup 5 ⧸ inertiaSubgroup A4 μ) := Fintype.ofFinite _
    let _ : Fintype (SkewPowerGroup 5 ⧸ skew5SubgroupH) := Fintype.ofFinite _
    let eqQ : (SkewPowerGroup 5 ⧸ inertiaSubgroup A4 μ) ≃ (SkewPowerGroup 5 ⧸ skew5SubgroupH) :=
      (QuotientGroup.quotientMulEquivOfEq hinert_eq).toEquiv
    have hsum_eq : (∑ q : SkewPowerGroup 5 ⧸ inertiaSubgroup A4 μ,
        η₀.character ⟨q.out⁻¹ * g * q.out, by
          simpa using Subgroup.Normal.conj_mem inferInstance g (hinert_eq.symm ▸ hg) q.out⁻¹⟩) =
        ∑ q : SkewPowerGroup 5 ⧸ skew5SubgroupH,
          η.character ⟨q.out⁻¹ * g * q.out, by
            simpa using Subgroup.Normal.conj_mem inferInstance g hg q.out⁻¹⟩ := by
      refine Fintype.sum_equiv eqQ _ _ fun q => ?_
      have hq_eq : (QuotientGroup.mk q.out : SkewPowerGroup 5 ⧸ skew5SubgroupH) =
          QuotientGroup.mk (eqQ q).out := by
        rw [QuotientGroup.out_eq' (eqQ q)]
        have h2' : (QuotientGroup.mk q.out : SkewPowerGroup 5 ⧸ inertiaSubgroup A4 μ) = q :=
          QuotientGroup.out_eq' q
        conv_rhs => rw [← h2']
        rfl
      rw [QuotientGroup.eq] at hq_eq
      let t : skew5SubgroupH := ⟨q.out⁻¹ * (eqQ q).out, hq_eq⟩
      have hconj : (⟨q.out⁻¹ * g * q.out, by simpa using Subgroup.Normal.conj_mem inferInstance g hg q.out⁻¹⟩ :
          skew5SubgroupH) = t * ⟨(eqQ q).out⁻¹ * g * (eqQ q).out,
            by simpa using Subgroup.Normal.conj_mem inferInstance g hg (eqQ q).out⁻¹⟩ * t⁻¹ := by
        apply Subtype.ext
        change q.out⁻¹ * g * q.out =
          (q.out⁻¹ * (eqQ q).out) * ((eqQ q).out⁻¹ * g * (eqQ q).out) * (q.out⁻¹ * (eqQ q).out)⁻¹
        group
      change η.character ⟨q.out⁻¹ * g * q.out, by simpa using Subgroup.Normal.conj_mem inferInstance g hg q.out⁻¹⟩ = _
      rw [hconj]; exact rep_char_conj η t _
    rw [hsum_eq, skew5_sum_quotH_eq η g hg]
  -- Step 4: (0, 1, 0, 0) is central in H / ker(μ), hence η(0, 1, 0, 0) = ε₁ • 1 (ε₁ = ±1)!
  have hy1_memH : mkQ5 0 1 0 0 ∈ skew5SubgroupH := Or.inl rfl
  have hη_y1_comm : ∀ h : skew5SubgroupH, η ⟨mkQ5 0 1 0 0, hy1_memH⟩ * η h = η h * η ⟨mkQ5 0 1 0 0, hy1_memH⟩ := by
    intro ⟨h, hh⟩
    rw [← map_mul, ← map_mul]
    have hrel : (⟨mkQ5 0 1 0 0, hy1_memH⟩ : skew5SubgroupH) * ⟨h, hh⟩ =
        ⟨h, hh⟩ * ⟨mkQ5 0 1 0 0, hy1_memH⟩ *
          ⟨mkQ5 0 0 0 ((h.coeff 1) ^ 4 + h.coeff 1), Or.inl rfl⟩ := by
      apply Subtype.ext
      change mkQ5 0 1 0 0 * h = h * mkQ5 0 1 0 0 * mkQ5 0 0 0 ((h.coeff 1) ^ 4 + h.coeff 1)
      set hy := h.coeff 1
      set hz := h.coeff 2
      set hw := h.coeff 3
      have heta : h = mkQ5 (h.coeff 0) hy hz hw := skew5_eta h
      rcases hh with hx0 | hx1
      · rw [heta, hx0, mkQ5_mul, mkQ5_mul, mkQ5_mul]
        congr 1
        · simp
        · ring
        · ring
        · calc 0 + hw + 0 * hz ^ 2 + 1 * hy ^ 4 + 0 * 0 ^ 8
              = hw + hy ^ 4 := by ring
            _ = hw + hy ^ 4 + (hy + hy) := by rw [gf2_add_self, add_zero]
            _ = _ := by ring
      · rw [heta, hx1, mkQ5_mul, mkQ5_mul, mkQ5_mul]
        congr 1
        · simp
        · ring
        · ring
        · calc 0 + hw + 0 * hz ^ 2 + 1 * hy ^ 4 + 0 * 1 ^ 8
              = hw + hy ^ 4 := by ring
            _ = hw + hy ^ 4 + (hy + hy) := by rw [gf2_add_self, add_zero]
            _ = _ := by ring
    rw [hrel, map_mul, hη_A4 0 ((h.coeff 1) ^ 4 + h.coeff 1) (Or.inl rfl)]
    have htr0 : gf2Trace 5 (e * 0 + ((h.coeff 1) ^ 4 + h.coeff 1)) = 0 := by
      rw [mul_zero, zero_add, gf2Trace_add, gf2_5_trace_pow4, gf2_add_self]
    rw [(gf2_5_trSign_eq_one_iff _).mpr htr0, one_smul, mul_one]
  have hd₀_pos : 0 < d₀ := by omega
  obtain ⟨ε₁, hε₁_sq, hε₁_norm, hη_y1⟩ : ∃ ε₁ : ℂ, ε₁ ^ 2 = -1 ∧ ‖ε₁‖ = 1 ∧ η ⟨mkQ5 0 1 0 0, hy1_memH⟩ = ε₁ • 1 := by
    have : η.IsIrreducible := hη_irr
    let f_int : Representation.IntertwiningMap η η :=
      { toLinearMap := η ⟨mkQ5 0 1 0 0, hy1_memH⟩
        isIntertwining' := fun h => by
          apply LinearMap.ext; intro v
          change η ⟨mkQ5 0 1 0 0, hy1_memH⟩ (η h v) = η h (η ⟨mkQ5 0 1 0 0, hy1_memH⟩ v)
          rw [← Module.End.mul_apply, ← Module.End.mul_apply, hη_y1_comm h] }
    obtain ⟨c, hc_map⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := η)).2 f_int
    have hc : η ⟨mkQ5 0 1 0 0, hy1_memH⟩ = c • 1 := by
      have h1 := congr_arg Representation.IntertwiningMap.toLinearMap hc_map
      apply LinearMap.ext; intro v
      simpa [f_int, Algebra.algebraMap_eq_smul_one] using
        (congr_arg (fun l : (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ) => l v) h1).symm
    have hsq : (⟨mkQ5 0 1 0 0, hy1_memH⟩ : skew5SubgroupH) * ⟨mkQ5 0 1 0 0, hy1_memH⟩ =
        ⟨mkQ5 0 0 0 1, Or.inl rfl⟩ := by
      apply Subtype.ext; change mkQ5 0 1 0 0 * mkQ5 0 1 0 0 = mkQ5 0 0 0 1
      rw [mkQ5_mul]; simp [gf2_add_self]
    have hc2 : c ^ 2 = -1 := by
      have h1 : η ⟨mkQ5 0 1 0 0, hy1_memH⟩ * η ⟨mkQ5 0 1 0 0, hy1_memH⟩ = (-1 : ℂ) • 1 := by
        rw [← map_mul, hsq, hη_A4 0 1 (Or.inl rfl), mul_zero, zero_add]
        have htr1 : gf2_5_trSign 1 = -1 := by
          rcases gf2_5_trSign_pm 1 with h | h
          · exfalso
            have := (gf2_5_trSign_eq_one_iff 1).mp h
            rw [gf2_5_trace_one] at this; exact one_ne_zero this
          · exact h
        rw [htr1]
      rw [hc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul, ← sq] at h1
      simpa using congr_fun (congr_arg (fun f : Module.End ℂ (Fin d₀ → ℂ) => f (fun _ => 1)) h1) ⟨0, hd₀_pos⟩
    have hnorm : ‖c‖ = 1 := by
      have h1 : ‖c‖ ^ 2 = 1 := by rw [← norm_pow, hc2, norm_neg, norm_one]
      nlinarith [norm_nonneg c]
    exact ⟨c, hc2, hnorm, hc⟩
  -- Step 5: Exact scalar formula of η on Z_ψ = {(0, y, z, w) : y ∈ {0, 1}}, vanishing on K_2 \ Z_ψ
  have hη_Zpsi : ∀ (y : GF2 5), (y = 0 ∨ y = 1) → ∀ (z w : GF2 5) (hmem : mkQ5 0 y z w ∈ skew5SubgroupH),
      ∃ α : ℂ, ‖α‖ = 1 ∧ η ⟨mkQ5 0 y z w, hmem⟩ = α • 1 := by
    intro y hy z w hmem
    rcases hy with rfl | rfl
    · refine ⟨gf2_5_trSign (e * z + w), ?_, hη_A4 z w hmem⟩
      rcases gf2_5_trSign_pm (e * z + w) with h | h <;> rw [h] <;> simp
    · have hfac : (⟨mkQ5 0 1 z w, hmem⟩ : skew5SubgroupH) =
          ⟨mkQ5 0 1 0 0, hy1_memH⟩ * ⟨mkQ5 0 0 z w, Or.inl rfl⟩ := by
        apply Subtype.ext; change mkQ5 0 1 z w = mkQ5 0 1 0 0 * mkQ5 0 0 z w
        rw [mkQ5_mul]; simp
      refine ⟨ε₁ * gf2_5_trSign (e * z + w), ?_, ?_⟩
      · rw [norm_mul, hε₁_norm, one_mul]
        rcases gf2_5_trSign_pm (e * z + w) with h | h <;> rw [h] <;> simp
      · rw [hfac, map_mul, hη_y1, hη_A4 z w (Or.inl rfl), Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, mul_one, smul_smul]
  have hη_y_vanish : ∀ (y z w : GF2 5) (hmem : mkQ5 0 y z w ∈ skew5SubgroupH),
      y ≠ 0 → y ≠ 1 → η.character ⟨mkQ5 0 y z w, hmem⟩ = 0 := by
    intro y z w hmem hy0 hy1
    have hne : y ^ 8 + y ^ 4 ≠ 0 := fun h0 => by
      rcases (gf2_5_pow4_add_pow8_ker y).mp h0 with rfl | rfl <;> contradiction
    have hex_b : ∃ b : GF2 5, gf2Trace 5 (b * (y ^ 8 + y ^ 4)) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (gf2_5_trace_nondeg fun b => by rw [mul_comm]; exact hall b)
    obtain ⟨b, hb⟩ := hex_b
    have hconj : (⟨mkQ5 0 b 0 0, Or.inl rfl⟩ : skew5SubgroupH) * ⟨mkQ5 0 y z w, hmem⟩ *
        (⟨mkQ5 0 b 0 0, Or.inl rfl⟩ : skew5SubgroupH)⁻¹ =
        ⟨mkQ5 0 y z w, hmem⟩ * ⟨mkQ5 0 0 0 (b * y ^ 4 + y * b ^ 4), Or.inl rfl⟩ := by
      apply Subtype.ext
      exact mkQ5_conj_y_0 b y z w
    have htr_eq : gf2Trace 5 (b * y ^ 4 + y * b ^ 4) = gf2Trace 5 (b * (y ^ 8 + y ^ 4)) := by
      have h8 : gf2Trace 5 (y * b ^ 4) = gf2Trace 5 (b * y ^ 8) := by
        rw [← gf2_5_trace_pow8 (y * b ^ 4), mul_pow, ← pow_mul]; norm_num; rw [gf2_5_pow_32_eq, mul_comm]
      rw [gf2Trace_add, h8, ← gf2Trace_add, ← mul_add, add_comm (y ^ 4)]
    have hsign_neg : gf2_5_trSign (e * 0 + (b * y ^ 4 + y * b ^ 4)) = -1 := by
      rw [mul_zero, zero_add]
      rcases gf2_5_trSign_pm (b * y ^ 4 + y * b ^ 4) with h | h
      · exfalso; rw [gf2_5_trSign_eq_one_iff, htr_eq] at h; exact hb h
      · exact h
    have hch_eq : η.character ⟨mkQ5 0 y z w, hmem⟩ = -η.character ⟨mkQ5 0 y z w, hmem⟩ := by
      calc η.character ⟨mkQ5 0 y z w, hmem⟩
          = η.character (⟨mkQ5 0 b 0 0, Or.inl rfl⟩ * ⟨mkQ5 0 y z w, hmem⟩ *
              (⟨mkQ5 0 b 0 0, Or.inl rfl⟩ : skew5SubgroupH)⁻¹) := (rep_char_conj η _ _).symm
        _ = η.character (⟨mkQ5 0 y z w, hmem⟩ * ⟨mkQ5 0 0 0 (b * y ^ 4 + y * b ^ 4), Or.inl rfl⟩) := by rw [hconj]
        _ = gf2_5_trSign (e * 0 + (b * y ^ 4 + y * b ^ 4)) * η.character ⟨mkQ5 0 y z w, hmem⟩ :=
              hη_mulA4 ⟨mkQ5 0 y z w, hmem⟩ 0 (b * y ^ 4 + y * b ^ 4) (Or.inl rfl)
        _ = -η.character ⟨mkQ5 0 y z w, hmem⟩ := by rw [hsign_neg, neg_one_mul]
    have h2 : (2 : ℂ) * η.character ⟨mkQ5 0 y z w, hmem⟩ = 0 := by linear_combination hch_eq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Step 6: Prove 4 ∣ d₀ by restricting η to K_2 ≤ H and computing each K_2-constituent's degree = 4
  let K2H : Subgroup skew5SubgroupH :=
    { carrier := {h : skew5SubgroupH | h.1.coeff 0 = 0}
      mul_mem' := fun {a b} ha hb => by
        have h1 := skew_mul_coeff_lt_add (d := 5) (s := 1) (t := 1) (x := a.1) (y := b.1)
          (by rw [skewCongruenceSubgroup_one]; trivial) (by rw [skewCongruenceSubgroup_one]; trivial) 0 (by decide)
        change (a.1 * b.1).coeff 0 = 0
        rw [h1, ha, hb, add_zero]
      one_mem' := rfl
      inv_mem' := fun {a} ha => by
        have hm := skew_mul_coeff_lt_add (d := 5) (s := 1) (t := 1) (x := a.1⁻¹) (y := a.1)
          (by rw [skewCongruenceSubgroup_one]; trivial) (by rw [skewCongruenceSubgroup_one]; trivial) 0 (by decide)
        rw [inv_mul_cancel] at hm
        change a.1⁻¹.coeff 0 = 0
        change (0 : GF2 5) = a.1⁻¹.coeff 0 + a.1.coeff 0 at hm
        rw [ha, add_zero] at hm; exact hm.symm }
  have hdvd4 : 4 ∣ d₀ := by
    have h4 : 4 ∣ Module.finrank ℂ (Fin d₀ → ℂ) := by
      refine dvd_finrank_of_forall_irr_subrep_finrank 4 (η.comp K2H.subtype) fun U hU_irr => ?_
      let _ : Module.Free ℂ U.toSubmodule := Module.Free.of_divisionRing ℂ U.toSubmodule
      let d₁ := Module.finrank ℂ U.toSubmodule
      let eU : U.toSubmodule ≃ₗ[ℂ] (Fin d₁ → ℂ) := (Module.finBasis ℂ U.toSubmodule).equivFun
      let σ : Representation ℂ K2H (Fin d₁ → ℂ) :=
        { toFun := fun k => eU.toLinearMap ∘ₗ U.toRepresentation k ∘ₗ eU.symm.toLinearMap
          map_one' := by apply LinearMap.ext; intro v; simp
          map_mul' := fun k₁ k₂ => by apply LinearMap.ext; intro v; simp [map_mul] }
      have hσ_irr : σ.IsIrreducible :=
        isIrreducible_of_rep_equiv eU (fun k v => by simp [σ]) hU_irr
      have hσ_Z : ∀ (k : K2H), (k.1.1.coeff 1 = 0 ∨ k.1.1.coeff 1 = 1) → ‖σ.character k‖ = (d₁ : ℝ) := by
        intro k hk1
        have hk_eq : k.1.1 = mkQ5 0 (k.1.1.coeff 1) (k.1.1.coeff 2) (k.1.1.coeff 3) := by
          have := skew5_eta k.1.1; rw [k.2] at this; exact this
        obtain ⟨α, hα_norm, hα_eq⟩ := hη_Zpsi (k.1.1.coeff 1) hk1 (k.1.1.coeff 2) (k.1.1.coeff 3) (hk_eq ▸ k.1.2)
        have hσk : σ k = α • 1 := by
          apply LinearMap.ext; intro v
          change eU (U.toRepresentation k (eU.symm v)) = α • v
          have hact : U.toRepresentation k (eU.symm v) = α • (eU.symm v) := by
            apply Subtype.ext
            change η k.1 (eU.symm v).1 = α • (eU.symm v).1
            have hk_sub : k.1 = ⟨mkQ5 0 (k.1.1.coeff 1) (k.1.1.coeff 2) (k.1.1.coeff 3), hk_eq ▸ k.1.2⟩ :=
              Subtype.ext hk_eq
            rw [hk_sub, hα_eq]; rfl
          rw [hact, map_smul, eU.apply_symm_apply]
        rw [Representation.character, hσk, map_smul, LinearMap.trace_one, Module.finrank_fin_fun,
          smul_eq_mul, norm_mul, hα_norm, one_mul, Complex.norm_natCast]
      have hσ_out : ∀ (k : K2H), k.1.1.coeff 1 ≠ 0 → k.1.1.coeff 1 ≠ 1 → σ.character k = 0 := by
        intro k hy0 hy1
        set y := k.1.1.coeff 1
        set z := k.1.1.coeff 2
        set w := k.1.1.coeff 3
        have hk_eq : k.1.1 = mkQ5 0 y z w := by have := skew5_eta k.1.1; rw [k.2] at this; exact this
        have hne : y ^ 8 + y ^ 4 ≠ 0 := fun h0 => by
          rcases (gf2_5_pow4_add_pow8_ker y).mp h0 with h | h <;> contradiction
        obtain ⟨b, hb⟩ : ∃ b : GF2 5, gf2Trace 5 (b * (y ^ 8 + y ^ 4)) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hne (gf2_5_trace_nondeg fun b => by rw [mul_comm]; exact hall b)
        let kb : K2H := ⟨⟨mkQ5 0 b 0 0, Or.inl rfl⟩, rfl⟩
        let kc : K2H := ⟨⟨mkQ5 0 0 0 (b * y ^ 4 + y * b ^ 4), Or.inl rfl⟩, rfl⟩
        have hconj : kb * k * kb⁻¹ = k * kc := by
          apply Subtype.ext; apply Subtype.ext
          change mkQ5 0 b 0 0 * k.1.1 * (mkQ5 0 b 0 0)⁻¹ = k.1.1 * mkQ5 0 0 0 (b * y ^ 4 + y * b ^ 4)
          rw [hk_eq]
          exact mkQ5_conj_y_0 b y z w
        have hσ_kc : σ kc = (-1 : ℂ) • 1 := by
          have htr_eq : gf2Trace 5 (b * y ^ 4 + y * b ^ 4) = gf2Trace 5 (b * (y ^ 8 + y ^ 4)) := by
            have h8 : gf2Trace 5 (y * b ^ 4) = gf2Trace 5 (b * y ^ 8) := by
              rw [← gf2_5_trace_pow8 (y * b ^ 4), mul_pow, ← pow_mul]; norm_num; rw [gf2_5_pow_32_eq, mul_comm]
            rw [gf2Trace_add, h8, ← gf2Trace_add, ← mul_add, add_comm (y ^ 4)]
          have hsign_neg : gf2_5_trSign (e * 0 + (b * y ^ 4 + y * b ^ 4)) = -1 := by
            rw [mul_zero, zero_add]
            rcases gf2_5_trSign_pm (b * y ^ 4 + y * b ^ 4) with h | h
            · exfalso; rw [gf2_5_trSign_eq_one_iff, htr_eq] at h; exact hb h
            · exact h
          apply LinearMap.ext; intro v
          change eU (U.toRepresentation kc (eU.symm v)) = (-1 : ℂ) • v
          have hact : U.toRepresentation kc (eU.symm v) = (-1 : ℂ) • (eU.symm v) := by
            apply Subtype.ext
            change η ⟨mkQ5 0 0 0 (b * y ^ 4 + y * b ^ 4), Or.inl rfl⟩ (eU.symm v).1 = (-1 : ℂ) • (eU.symm v).1
            rw [hη_A4 0 (b * y ^ 4 + y * b ^ 4) (Or.inl rfl), hsign_neg]; rfl
          rw [hact, map_smul, eU.apply_symm_apply]
        have hch_eq : σ.character k = -σ.character k := by
          calc σ.character k = σ.character (kb * k * kb⁻¹) := (rep_char_conj σ kb k).symm
            _ = σ.character (k * kc) := by rw [hconj]
            _ = LinearMap.trace ℂ (Fin d₁ → ℂ) (σ k * σ kc) := by rw [Representation.character, σ.map_mul]
            _ = -σ.character k := by
                rw [hσ_kc, Algebra.mul_smul_comm, mul_one, map_smul, smul_eq_mul, neg_one_mul]; rfl
        have h2 : (2 : ℂ) * σ.character k = 0 := by linear_combination hch_eq
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      -- Orthogonality on K2H (|K2H| = 32^3 = 32768, |Z_ψ| = 2048) gives 2048 * d₁^2 = 32768 → d₁ = 4!
      let _ : Fintype K2H := Fintype.ofFinite K2H
      let eK2 : K2H ≃ GF2 5 × GF2 5 × GF2 5 :=
        { toFun := fun k => (k.1.1.coeff 1, k.1.1.coeff 2, k.1.1.coeff 3)
          invFun := fun p => ⟨⟨mkQ5 0 p.1 p.2.1 p.2.2, Or.inl rfl⟩, rfl⟩
          left_inv := fun k => by
            apply Subtype.ext; apply Subtype.ext
            have := skew5_eta k.1.1; rw [k.2] at this; exact this.symm
          right_inv := fun ⟨_, _, _⟩ => rfl }
      have hK2_card : Nat.card K2H = 32768 := by
        rw [Nat.card_congr eK2, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
          gf2_fintype_card (d := 5) (by norm_num)]
        norm_num
      have horth := char_orthogonality_norm_sq σ hσ_irr
      rw [hK2_card] at horth
      have hsum_val : ∑ k : K2H, ‖σ.character k‖ ^ 2 = (2048 : ℝ) * (d₁ : ℝ) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : K2H => k.1.1.coeff 1 = 0 ∨ k.1.1.coeff 1 = 1)]
        have hS2 : ∑ k ∈ Finset.univ.filter (fun k : K2H => ¬ (k.1.1.coeff 1 = 0 ∨ k.1.1.coeff 1 = 1)),
            ‖σ.character k‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hnot := (Finset.mem_filter.mp hk).2
          push Not at hnot
          rw [hσ_out k hnot.1 hnot.2, norm_zero, zero_pow (by norm_num)]
        have hS1 : ∑ k ∈ Finset.univ.filter (fun k : K2H => k.1.1.coeff 1 = 0 ∨ k.1.1.coeff 1 = 1),
            ‖σ.character k‖ ^ 2 = (2048 : ℝ) * (d₁ : ℝ) ^ 2 := by
          have hterm : ∀ k ∈ Finset.univ.filter (fun k : K2H => k.1.1.coeff 1 = 0 ∨ k.1.1.coeff 1 = 1),
              ‖σ.character k‖ ^ 2 = (d₁ : ℝ) ^ 2 := fun k hk => by
            rw [hσ_Z k (Finset.mem_filter.mp hk).2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcardZ : (Finset.univ.filter (fun k : K2H => k.1.1.coeff 1 = 0 ∨ k.1.1.coeff 1 = 1)).card = 2048 := by
            let eZ : {k : K2H // k.1.1.coeff 1 = 0 ∨ k.1.1.coeff 1 = 1} ≃ Bool × GF2 5 × GF2 5 :=
              { toFun := fun ⟨k, _⟩ => (decide (k.1.1.coeff 1 = 1), k.1.1.coeff 2, k.1.1.coeff 3)
                invFun := fun ⟨b, z, w⟩ =>
                  ⟨⟨⟨mkQ5 0 (if b then 1 else 0) z w, Or.inl rfl⟩, rfl⟩, by cases b <;> simp [mkQ5]⟩
                left_inv := fun ⟨k, hk⟩ => by
                  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
                  have heta := skew5_eta k.1.1; rw [k.2] at heta
                  rcases hk with h0 | h1
                  · change mkQ5 0 (if decide (k.1.1.coeff 1 = 1) then 1 else 0) (k.1.1.coeff 2) (k.1.1.coeff 3) = k.1.1
                    rw [h0]; simp only [zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
                    rw [h0] at heta; exact heta.symm
                  · change mkQ5 0 (if decide (k.1.1.coeff 1 = 1) then 1 else 0) (k.1.1.coeff 2) (k.1.1.coeff 3) = k.1.1
                    rw [h1]; simp only [decide_true, ↓reduceIte]
                    rw [h1] at heta; exact heta.symm
                right_inv := fun ⟨b, z, w⟩ => by
                  cases b <;> simp [mkQ5] }
            rw [← Fintype.card_subtype, Fintype.card_congr eZ, Fintype.card_prod, Fintype.card_prod,
              Fintype.card_bool, gf2_fintype_card (d := 5) (by norm_num)]
            norm_num
          exact_mod_cast hcardZ
        rw [hS1, hS2, add_zero]
      rw [hsum_val] at horth
      norm_num at horth
      have hd1_sq : (d₁ : ℝ) ^ 2 = 16 := by linarith
      have hd1_nat : d₁ * d₁ = 16 := by
        have : ((d₁ * d₁ : ℕ) : ℝ) = (16 : ℝ) := by push_cast; linarith
        exact Nat.cast_injective this
      change d₁ = 4
      nlinarith
    simpa [Module.finrank_fin_fun] using h4
  -- Step 7: On H \ K_2 (x = 1), find {y_e, y_e + 1} with y^8 + y^4 = e^{16} + e; Parseval forces d₀ = 4
  --         AND η.character (1, y, z, w) ≠ 0 for all y ∈ {y_e, y_e + 1}!
  have hex_ye : ∃ y_e : GF2 5, y_e ^ 8 + y_e ^ 4 = e ^ 16 + e := by
    have htr_e : gf2Trace 5 (e ^ 16 + e) = 0 := by
      rw [gf2Trace_add, gf2_5_trace_pow16, gf2_add_self]
    -- Since a ↦ a^2 + a is surjective onto kerTr, and z ↦ z^4 is surjective on GF2 5:
    obtain ⟨t, ht⟩ := gf2_5_sq_add_self_bijective_kerTr.2 ⟨e ^ 16 + e, htr_e⟩
    have ht_eq : t.1 ^ 2 + t.1 = e ^ 16 + e := congr_arg Subtype.val ht
    refine ⟨t.1 ^ 8, ?_⟩
    have hpow8 : (t.1 ^ 8) ^ 8 = t.1 ^ 2 := by
      calc (t.1 ^ 8) ^ 8 = (t.1 ^ 32) ^ 2 := by ring
        _ = t.1 ^ 2 := by rw [gf2_5_pow_32_eq]
    have hpow4 : (t.1 ^ 8) ^ 4 = t.1 := by
      calc (t.1 ^ 8) ^ 4 = t.1 ^ 32 := by ring
        _ = t.1 := gf2_5_pow_32_eq _
    rw [hpow8, hpow4, ht_eq]
  obtain ⟨y_e, hy_e⟩ := hex_ye
  have hye_iff : ∀ y : GF2 5, y ^ 8 + y ^ 4 = e ^ 16 + e ↔ y = y_e ∨ y = y_e + 1 := by
    intro y
    have hdiff : (y + y_e) ^ 8 + (y + y_e) ^ 4 = (y ^ 8 + y ^ 4) + (y_e ^ 8 + y_e ^ 4) := by
      have h4 : (y + y_e) ^ 4 = y ^ 4 + y_e ^ 4 := by
        rw [show (y + y_e) ^ 4 = ((y + y_e) ^ 2) ^ 2 by ring, gf2_add_sq, gf2_add_sq]; ring
      have h8 : (y + y_e) ^ 8 = y ^ 8 + y_e ^ 8 := by
        rw [show (y + y_e) ^ 8 = ((y + y_e) ^ 4) ^ 2 by ring, h4, gf2_add_sq]; ring
      rw [h4, h8]; ring
    constructor
    · intro hy
      have h0 : (y + y_e) ^ 8 + (y + y_e) ^ 4 = 0 := by rw [hdiff, hy, hy_e, gf2_add_self]
      rcases (gf2_5_pow4_add_pow8_ker (y + y_e)).mp h0 with h | h
      · left
        have := congr_arg (· + y_e) h
        rwa [add_assoc, gf2_add_self, add_zero, zero_add] at this
      · right
        have := congr_arg (· + y_e) h
        rw [add_assoc, gf2_add_self, add_zero, add_comm] at this
        exact this
    · rintro (rfl | rfl)
      · exact hy_e
      · have h0 : (y_e + 1 + y_e) ^ 8 + (y_e + 1 + y_e) ^ 4 = 0 := by
          have : y_e + 1 + y_e = 1 := by
            calc y_e + 1 + y_e = (y_e + y_e) + 1 := by ring
              _ = 1 := by rw [gf2_add_self, zero_add]
          rw [this]; exact (gf2_5_pow4_add_pow8_ker 1).mpr (Or.inr rfl)
        rw [hdiff, hy_e] at h0
        have := congr_arg (· + (e ^ 16 + e)) h0
        rwa [add_assoc, gf2_add_self, add_zero, zero_add] at this
  have hη_x1_vanish : ∀ (y z w : GF2 5) (hmem : mkQ5 1 y z w ∈ skew5SubgroupH),
      y ≠ y_e → y ≠ y_e + 1 → η.character ⟨mkQ5 1 y z w, hmem⟩ = 0 := by
    intro y z w hmem hne1 hne2
    have hdiff_ne : e ^ 16 + e + y ^ 8 + y ^ 4 ≠ 0 := by
      intro h0
      have hy : y ^ 8 + y ^ 4 = e ^ 16 + e := by
        have := congr_arg (· + (e ^ 16 + e)) h0
        calc y ^ 8 + y ^ 4 = (e ^ 16 + e + y ^ 8 + y ^ 4) + (e ^ 16 + e) := by
              rw [show (e ^ 16 + e + y ^ 8 + y ^ 4) + (e ^ 16 + e) =
                ((e ^ 16 + e) + (e ^ 16 + e)) + (y ^ 8 + y ^ 4) by ring, gf2_add_self, zero_add]
          _ = e ^ 16 + e := by rw [h0, zero_add]
      rcases (hye_iff y).mp hy with h | h <;> contradiction
    obtain ⟨b, hb⟩ : ∃ b : GF2 5, gf2Trace 5 (b * (e ^ 16 + e + y ^ 8 + y ^ 4)) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hdiff_ne (gf2_5_trace_nondeg fun b => by rw [mul_comm]; exact hall b)
    have hconj : (⟨mkQ5 0 b 0 0, Or.inl rfl⟩ : skew5SubgroupH) * ⟨mkQ5 1 y z w, hmem⟩ *
        (⟨mkQ5 0 b 0 0, Or.inl rfl⟩ : skew5SubgroupH)⁻¹ =
        ⟨mkQ5 1 y z w, hmem⟩ * ⟨mkQ5 0 0 (b + b ^ 2) (b * y ^ 4 + y * b ^ 4 + b ^ 2 + b ^ 4), Or.inl rfl⟩ := by
      apply Subtype.ext
      exact mkQ5_conj_y_1 b y z w
    have htr_eq : gf2Trace 5 (e * (b + b ^ 2) + (b * y ^ 4 + y * b ^ 4 + b ^ 2 + b ^ 4)) =
        gf2Trace 5 (b * (e ^ 16 + e + y ^ 8 + y ^ 4)) := by
      have h16 : gf2Trace 5 (e * b ^ 2) = gf2Trace 5 (b * e ^ 16) := by
        rw [← gf2_5_trace_pow16 (e * b ^ 2), mul_pow, ← pow_mul]; norm_num; rw [gf2_5_pow_32_eq, mul_comm]
      have h8 : gf2Trace 5 (y * b ^ 4) = gf2Trace 5 (b * y ^ 8) := by
        rw [← gf2_5_trace_pow8 (y * b ^ 4), mul_pow, ← pow_mul]; norm_num; rw [gf2_5_pow_32_eq, mul_comm]
      have hb24 : gf2Trace 5 (b ^ 2 + b ^ 4) = 0 := by
        rw [gf2Trace_add, gf2_5_trace_pow4, gf2_5_trace_sq, gf2_add_self]
      have hsp : e * (b + b ^ 2) + (b * y ^ 4 + y * b ^ 4 + b ^ 2 + b ^ 4) =
          (e * b + e * b ^ 2 + b * y ^ 4 + y * b ^ 4) + (b ^ 2 + b ^ 4) := by ring
      rw [hsp, gf2Trace_add, hb24, add_zero, gf2Trace_add, gf2Trace_add, gf2Trace_add, h16, h8,
        ← gf2Trace_add, ← gf2Trace_add, ← gf2Trace_add]
      congr 1; ring
    have hsign_neg : gf2_5_trSign (e * (b + b ^ 2) + (b * y ^ 4 + y * b ^ 4 + b ^ 2 + b ^ 4)) = -1 := by
      rcases gf2_5_trSign_pm _ with h | h
      · exfalso; rw [gf2_5_trSign_eq_one_iff, htr_eq] at h; exact hb h
      · exact h
    have hch_eq : η.character ⟨mkQ5 1 y z w, hmem⟩ = -η.character ⟨mkQ5 1 y z w, hmem⟩ := by
      calc η.character ⟨mkQ5 1 y z w, hmem⟩
          = η.character (⟨mkQ5 0 b 0 0, Or.inl rfl⟩ * ⟨mkQ5 1 y z w, hmem⟩ *
              (⟨mkQ5 0 b 0 0, Or.inl rfl⟩ : skew5SubgroupH)⁻¹) := (rep_char_conj η _ _).symm
        _ = η.character (⟨mkQ5 1 y z w, hmem⟩ *
              ⟨mkQ5 0 0 (b + b ^ 2) (b * y ^ 4 + y * b ^ 4 + b ^ 2 + b ^ 4), Or.inl rfl⟩) := by rw [hconj]
        _ = gf2_5_trSign (e * (b + b ^ 2) + (b * y ^ 4 + y * b ^ 4 + b ^ 2 + b ^ 4)) *
              η.character ⟨mkQ5 1 y z w, hmem⟩ :=
              hη_mulA4 ⟨mkQ5 1 y z w, hmem⟩ (b + b ^ 2) (b * y ^ 4 + y * b ^ 4 + b ^ 2 + b ^ 4) (Or.inl rfl)
        _ = -η.character ⟨mkQ5 1 y z w, hmem⟩ := by rw [hsign_neg, neg_one_mul]
    have h2 : (2 : ℂ) * η.character ⟨mkQ5 1 y z w, hmem⟩ = 0 := by linear_combination hch_eq
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Parseval on H (|H| = 65536) forces d₀ = 4 AND ‖η.character (1, y, z, w)‖ = 4 for y ∈ {y_e, y_e + 1}!
  let _ : Fintype skew5SubgroupH := Fintype.ofFinite skew5SubgroupH
  have horthH := char_orthogonality_norm_sq η hη_irr
  rw [skew5SubgroupH_card] at horthH
  -- Split Finset.univ on skew5SubgroupH into S0 (x=0, y∈{0,1}), S1 (x=1, y∈{y_e, y_e+1}), and rest (0)!
  let S0 : Finset skew5SubgroupH :=
    Finset.univ.filter fun h => h.1.coeff 0 = 0 ∧ (h.1.coeff 1 = 0 ∨ h.1.coeff 1 = 1)
  let S1 : Finset skew5SubgroupH :=
    Finset.univ.filter fun h => h.1.coeff 0 = 1 ∧ (h.1.coeff 1 = y_e ∨ h.1.coeff 1 = y_e + 1)
  have hS0_card : S0.card = 2048 := by
    let eS0 : {h : skew5SubgroupH // h.1.coeff 0 = 0 ∧ (h.1.coeff 1 = 0 ∨ h.1.coeff 1 = 1)} ≃
        Bool × GF2 5 × GF2 5 :=
      { toFun := fun ⟨h, _⟩ => (decide (h.1.coeff 1 = 1), h.1.coeff 2, h.1.coeff 3)
        invFun := fun ⟨b, z, w⟩ =>
          ⟨⟨mkQ5 0 (if b then 1 else 0) z w, Or.inl rfl⟩, ⟨rfl, by cases b <;> simp [mkQ5]⟩⟩
        left_inv := fun ⟨h, hh0, hh1⟩ => by
          apply Subtype.ext; apply Subtype.ext
          have heta := skew5_eta h.1; rw [hh0] at heta
          rcases hh1 with h0 | h1
          · change mkQ5 0 (if decide (h.1.coeff 1 = 1) then 1 else 0) (h.1.coeff 2) (h.1.coeff 3) = h.1
            rw [h0]; simp only [zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [h0] at heta; exact heta.symm
          · change mkQ5 0 (if decide (h.1.coeff 1 = 1) then 1 else 0) (h.1.coeff 2) (h.1.coeff 3) = h.1
            rw [h1]; simp only [decide_true, ↓reduceIte]
            rw [h1] at heta; exact heta.symm
        right_inv := fun ⟨b, z, w⟩ => by cases b <;> simp [mkQ5] }
    rw [← Fintype.card_subtype, Fintype.card_congr eS0, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, gf2_fintype_card (d := 5) (by norm_num)]
    norm_num
  have hS1_card : S1.card = 2048 := by
    have hye_ne : y_e ≠ y_e + 1 := by
      intro h; have := congr_arg (· + y_e) h
      rw [gf2_add_self, show y_e + 1 + y_e = (y_e + y_e) + 1 by ring, gf2_add_self, zero_add] at this
      exact zero_ne_one this
    let eS1 : {h : skew5SubgroupH // h.1.coeff 0 = 1 ∧ (h.1.coeff 1 = y_e ∨ h.1.coeff 1 = y_e + 1)} ≃
        Bool × GF2 5 × GF2 5 :=
      { toFun := fun ⟨h, _⟩ => (decide (h.1.coeff 1 = y_e + 1), h.1.coeff 2, h.1.coeff 3)
        invFun := fun ⟨b, z, w⟩ =>
          ⟨⟨mkQ5 1 (if b then y_e + 1 else y_e) z w, Or.inr rfl⟩, ⟨rfl, by cases b <;> simp [mkQ5]⟩⟩
        left_inv := fun ⟨h, hh0, hh1⟩ => by
          apply Subtype.ext; apply Subtype.ext
          have heta := skew5_eta h.1; rw [hh0] at heta
          rcases hh1 with h0 | h1
          · change mkQ5 1 (if decide (h.1.coeff 1 = y_e + 1) then y_e + 1 else y_e) (h.1.coeff 2) (h.1.coeff 3) = h.1
            rw [h0]; simp only [hye_ne, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [h0] at heta; exact heta.symm
          · change mkQ5 1 (if decide (h.1.coeff 1 = y_e + 1) then y_e + 1 else y_e) (h.1.coeff 2) (h.1.coeff 3) = h.1
            rw [h1]; simp only [decide_true, ↓reduceIte]
            rw [h1] at heta; exact heta.symm
        right_inv := fun ⟨b, z, w⟩ => by cases b <;> simp [mkQ5, hye_ne] }
    rw [← Fintype.card_subtype, Fintype.card_congr eS1, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, gf2_fintype_card (d := 5) (by norm_num)]
    norm_num
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro h h0 h1
    have hx0 := (Finset.mem_filter.mp h0).2.1
    have hx1 := (Finset.mem_filter.mp h1).2.1
    rw [hx0] at hx1; exact zero_ne_one hx1
  have hrest_zero : ∀ h : skew5SubgroupH, h ∉ S0 ∪ S1 → η.character h = 0 := by
    intro h hnot
    have heta := skew5_eta h.1
    rcases h.2 with hx0 | hx1
    · have hy_not : h.1.coeff 1 ≠ 0 ∧ h.1.coeff 1 ≠ 1 := by
        by_contra hc; push Not at hc
        apply hnot; apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, hx0, ?_⟩
        by_cases h0 : h.1.coeff 1 = 0
        · exact Or.inl h0
        · exact Or.inr (hc h0)
      have hsub : h = ⟨mkQ5 0 (h.1.coeff 1) (h.1.coeff 2) (h.1.coeff 3), Or.inl rfl⟩ := by
        apply Subtype.ext; change h.1 = mkQ5 0 (h.1.coeff 1) (h.1.coeff 2) (h.1.coeff 3)
        rw [← hx0]; exact heta
      rw [hsub]
      exact hη_y_vanish _ _ _ (Or.inl rfl) hy_not.1 hy_not.2
    · have hy_not : h.1.coeff 1 ≠ y_e ∧ h.1.coeff 1 ≠ y_e + 1 := by
        by_contra hc; push Not at hc
        apply hnot; apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, hx1, ?_⟩
        by_cases h0 : h.1.coeff 1 = y_e
        · exact Or.inl h0
        · exact Or.inr (hc h0)
      have hsub : h = ⟨mkQ5 1 (h.1.coeff 1) (h.1.coeff 2) (h.1.coeff 3), Or.inr rfl⟩ := by
        apply Subtype.ext; change h.1 = mkQ5 1 (h.1.coeff 1) (h.1.coeff 2) (h.1.coeff 3)
        rw [← hx1]; exact heta
      rw [hsub]
      exact hη_x1_vanish _ _ _ (Or.inr rfl) hy_not.1 hy_not.2
  have hsum_split : ∑ h : skew5SubgroupH, ‖η.character h‖ ^ 2 =
      (∑ h ∈ S0, ‖η.character h‖ ^ 2) + (∑ h ∈ S1, ‖η.character h‖ ^ 2) := by
    rw [← Finset.sum_union hdisj, ← Finset.sum_subset (Finset.subset_univ (S0 ∪ S1))]
    intro h _ hnot; rw [hrest_zero h hnot, norm_zero, zero_pow (by norm_num)]
  have hsum_S0 : ∑ h ∈ S0, ‖η.character h‖ ^ 2 = (2048 : ℝ) * (d₀ : ℝ) ^ 2 := by
    have hterm : ∀ h ∈ S0, ‖η.character h‖ ^ 2 = (d₀ : ℝ) ^ 2 := by
      intro h hh
      obtain ⟨hx0, hy⟩ := (Finset.mem_filter.mp hh).2
      have hsub : h = ⟨mkQ5 0 (h.1.coeff 1) (h.1.coeff 2) (h.1.coeff 3), Or.inl rfl⟩ := by
        apply Subtype.ext; have := skew5_eta h.1; rw [hx0] at this; exact this
      obtain ⟨α, hα_norm, hα_eq⟩ := hη_Zpsi (h.1.coeff 1) hy (h.1.coeff 2) (h.1.coeff 3) (Or.inl rfl)
      rw [hsub, Representation.character, hα_eq, map_smul, LinearMap.trace_one,
        Module.finrank_fin_fun, smul_eq_mul, norm_mul, hα_norm, one_mul, Complex.norm_natCast]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS0_card, nsmul_eq_mul]
    norm_num
  have hsum_S1_le : ∑ h ∈ S1, ‖η.character h‖ ^ 2 ≤ (2048 : ℝ) * (d₀ : ℝ) ^ 2 := by
    calc ∑ h ∈ S1, ‖η.character h‖ ^ 2
        ≤ ∑ _h ∈ S1, (d₀ : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun h _ => ?_
          have hle := char_norm_le_deg η h
          nlinarith [norm_nonneg (η.character h)]
      _ = (2048 : ℝ) * (d₀ : ℝ) ^ 2 := by rw [Finset.sum_const, hS1_card, nsmul_eq_mul]; norm_num
  have hsum_S1_nn : 0 ≤ ∑ h ∈ S1, ‖η.character h‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hsum_split, hsum_S0] at horthH
  norm_num at horthH
  have hd₀_eq : d₀ = 4 := by
    obtain ⟨r, hr⟩ := hdvd4
    have hge : (16 : ℝ) ≤ (d₀ : ℝ) ^ 2 := by linarith
    have hle : (d₀ : ℝ) ^ 2 ≤ 32 := by linarith
    have hge_nat : 16 ≤ d₀ * d₀ := by
      have : (16 : ℝ) ≤ ((d₀ * d₀ : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hle_nat : d₀ * d₀ ≤ 32 := by
      have : ((d₀ * d₀ : ℕ) : ℝ) ≤ 32 := by push_cast; linarith
      exact_mod_cast this
    have hr1 : r = 1 := by nlinarith
    omega
  have hm_64 : m = 64 := by rw [hm_16, hd₀_eq]
  have hd0_real : (d₀ : ℝ) = 4 := by exact_mod_cast hd₀_eq
  have hη_x1_nz : ∀ (y z w : GF2 5) (hmem : mkQ5 1 y z w ∈ skew5SubgroupH),
      (y = y_e ∨ y = y_e + 1) → η.character ⟨mkQ5 1 y z w, hmem⟩ ≠ 0 := by
    intro y z w hmem hy hzero
    have hsum_S1_eq : ∑ h ∈ S1, ‖η.character h‖ ^ 2 = 32768 := by
      rw [hd0_real] at horthH; linarith
    let h₀ : skew5SubgroupH := ⟨mkQ5 1 y z w, hmem⟩
    have hh₀_mem : h₀ ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hy⟩
    have hsplit_h₀ := Finset.add_sum_erase _ (fun h : skew5SubgroupH => ‖η.character h‖ ^ 2) hh₀_mem
    have herase_le : ∑ h ∈ S1.erase h₀, ‖η.character h‖ ^ 2 ≤ ((S1.erase h₀).card : ℝ) * 16 := by
      calc ∑ h ∈ S1.erase h₀, ‖η.character h‖ ^ 2
          ≤ ∑ _h ∈ S1.erase h₀, (16 : ℝ) := by
            refine Finset.sum_le_sum fun h _ => ?_
            have hle := char_norm_le_deg η h
            rw [hd0_real] at hle
            nlinarith [norm_nonneg (η.character h)]
        _ = ((S1.erase h₀).card : ℝ) * 16 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_er : (S1.erase h₀).card = 2047 := by rw [Finset.card_erase_of_mem hh₀_mem, hS1_card]
    rw [hcard_er] at herase_le
    have hnorm0 : ‖η.character h₀‖ ^ 2 = 0 := by rw [hzero, norm_zero, zero_pow (by norm_num)]
    rw [hnorm0, zero_add] at hsplit_h₀
    norm_num at herase_le
    linarith
  -- Step 8: Nonvanishing of ∑ u : (GF2 5)ˣ, ρ.character (skewAction 5 u g) for all g ∈ Q!
  refine ⟨hm_64, fun g => ?_⟩
  -- Reindex sum from ρ to ρ' via u ↦ u₀ * u
  have hreindex : (∑ u : (GF2 5)ˣ, ρ.character (skewAction 5 u g)) =
      ∑ u : (GF2 5)ˣ, ρ'.character (skewAction 5 u g) := by
    refine (Fintype.sum_equiv (Equiv.mulLeft u₀) _ _ fun u => ?_).symm
    change ρ.character (skewAction 5 u₀ (skewAction 5 u g)) = ρ.character (skewAction 5 (u₀ * u) g)
    rw [map_mul, MulAut.mul_apply]
  rw [hreindex]
  by_cases hx0 : g.coeff 0 ≠ 0
  · -- Layer 1: x ≠ 0 -> unique u = (g.coeff 0)⁻¹ survives, and at x = 1 unique a ∈ V₀ lands in {y_e, y_e + 1}
    let u₁ : (GF2 5)ˣ := (Units.mk0 (g.coeff 0) hx0)⁻¹
    rw [Finset.sum_eq_single u₁]
    · set g₁ := skewAction 5 u₁ g
      have hg₁_x : g₁.coeff 0 = 1 := by
        change (u₁ : GF2 5) ^ (2 ^ (0 + 1) - 1) * g.coeff 0 = 1
        simp [u₁, inv_mul_cancel₀ hx0]
      have hg₁_H : g₁ ∈ skew5SubgroupH := Or.inr hg₁_x
      rw [hρ'_char_in g₁ hg₁_H]
      set y₁ := g₁.coeff 1; set z₁ := g₁.coeff 2; set w₁ := g₁.coeff 3
      have hg₁_eq : g₁ = mkQ5 1 y₁ z₁ w₁ := by have := skew5_eta g₁; rw [hg₁_x] at this; exact this
      -- Pick the unique target y_t ∈ {y_e, y_e + 1} with gf2Trace 5 (y_t + y₁) = 0
      have hex_yt : ∃ y_t : GF2 5, (y_t = y_e ∨ y_t = y_e + 1) ∧ gf2Trace 5 (y_t + y₁) = 0 := by
        by_cases ht : gf2Trace 5 (y_e + y₁) = 0
        · exact ⟨y_e, Or.inl rfl, ht⟩
        · refine ⟨y_e + 1, Or.inr rfl, ?_⟩
          have h1 : gf2Trace 5 (y_e + y₁) = 1 :=
            (gf2Trace_eq_zero_or_one (d := 5) (by norm_num) _).resolve_left ht
          calc gf2Trace 5 (y_e + 1 + y₁) = gf2Trace 5 ((y_e + y₁) + 1) := by ring_nf
            _ = gf2Trace 5 (y_e + y₁) + gf2Trace 5 1 := gf2Trace_add _ _ _
            _ = 1 + 1 := by rw [h1, gf2_5_trace_one]
            _ = 0 := gf2_add_self 1
      obtain ⟨y_t, hyt_mem, hyt_tr⟩ := hex_yt
      obtain ⟨a₁, ha₁⟩ := gf2_5_sq_add_self_bijective_kerTr.2 ⟨y_t + y₁, hyt_tr⟩
      have ha₁_eq : y₁ + a₁.1 + a₁.1 ^ 2 = y_t := by
        have h := congr_arg Subtype.val ha₁
        change a₁.1 ^ 2 + a₁.1 = y_t + y₁ at h
        calc y₁ + a₁.1 + a₁.1 ^ 2 = y₁ + (a₁.1 ^ 2 + a₁.1) := by ring
          _ = y₁ + (y_t + y₁) := by rw [h]
          _ = y_t + (y₁ + y₁) := by ring
          _ = y_t := by rw [gf2_add_self, add_zero]
      rw [Finset.sum_eq_single a₁]
      · have hconj := mkQ5_conj_x_1 a₁.1 y₁ z₁ w₁
        set c := mkQ5 a₁.1 0 0 0 * g₁ * (mkQ5 a₁.1 0 0 0)⁻¹
        have hc_eq : c = mkQ5 1 y_t (c.coeff 2) (c.coeff 3) := by
          have heta := skew5_eta c
          have hc0 : c.coeff 0 = 1 := by simpa [c, hg₁_eq] using hconj.1
          have hc1 : c.coeff 1 = y_t := by
            have := hconj.2.1; rw [← hg₁_eq] at this; exact this.trans ha₁_eq
          rw [hc0, hc1] at heta; exact heta
        have hsub : (⟨c, Subgroup.Normal.conj_mem inferInstance g₁ hg₁_H (mkQ5 a₁.1 0 0 0)⟩ : skew5SubgroupH) =
            ⟨mkQ5 1 y_t (c.coeff 2) (c.coeff 3), Or.inr rfl⟩ := Subtype.ext hc_eq
        rw [hsub]
        exact hη_x1_nz y_t (c.coeff 2) (c.coeff 3) (Or.inr rfl) hyt_mem
      · intro a _ hane
        have hconj := mkQ5_conj_x_1 a.1 y₁ z₁ w₁
        set c := mkQ5 a.1 0 0 0 * g₁ * (mkQ5 a.1 0 0 0)⁻¹
        have hc0 : c.coeff 0 = 1 := by simpa [c, hg₁_eq] using hconj.1
        have hc1 : c.coeff 1 = y₁ + a.1 + a.1 ^ 2 := by simpa [c, hg₁_eq] using hconj.2.1
        have hc_eq : c = mkQ5 1 (c.coeff 1) (c.coeff 2) (c.coeff 3) := by
          have := skew5_eta c; rw [hc0] at this; exact this
        have hsub : (⟨c, Subgroup.Normal.conj_mem inferInstance g₁ hg₁_H (mkQ5 a.1 0 0 0)⟩ : skew5SubgroupH) =
            ⟨mkQ5 1 (c.coeff 1) (c.coeff 2) (c.coeff 3), Or.inr rfl⟩ := Subtype.ext hc_eq
        rw [hsub]
        have hnot_hit : c.coeff 1 ≠ y_e ∧ c.coeff 1 ≠ y_e + 1 := by
          constructor <;> intro hhit
          · have hsame_tr : gf2Trace 5 (y_e + y₁) = 0 := by
              rw [← hhit, hc1, show y₁ + a.1 + a.1 ^ 2 + y₁ = (y₁ + y₁) + (a.1 + a.1 ^ 2) by ring,
                gf2_add_self, zero_add, gf2Trace_add, gf2_5_trace_sq, gf2_add_self]
            have hyt_eq : y_t = y_e := by
              rcases hyt_mem with hyt | hyt
              · exact hyt
              · exfalso
                have htr1 : gf2Trace 5 (y_e + 1 + y₁) = 1 := by
                  calc gf2Trace 5 (y_e + 1 + y₁) = gf2Trace 5 ((y_e + y₁) + 1) := by ring_nf
                    _ = gf2Trace 5 (y_e + y₁) + gf2Trace 5 1 := gf2Trace_add _ _ _
                    _ = 1 := by rw [hsame_tr, zero_add, gf2_5_trace_one]
                rw [← hyt, hyt_tr] at htr1; exact zero_ne_one htr1
            have ha_eq : a = a₁ := gf2_5_sq_add_self_bijective_kerTr.1 (Subtype.ext (by
              change a.1 ^ 2 + a.1 = a₁.1 ^ 2 + a₁.1
              have h1 := congr_arg Subtype.val ha₁
              change a₁.1 ^ 2 + a₁.1 = y_t + y₁ at h1
              rw [h1, hyt_eq, ← hhit, hc1]
              calc a.1 ^ 2 + a.1 = (y₁ + y₁) + (a.1 ^ 2 + a.1) := by rw [gf2_add_self, zero_add]
                _ = y₁ + a.1 + a.1 ^ 2 + y₁ := by ring))
            exact hane ha_eq
          · have hsame_tr : gf2Trace 5 (y_e + 1 + y₁) = 0 := by
              rw [← hhit, hc1, show y₁ + a.1 + a.1 ^ 2 + y₁ = (y₁ + y₁) + (a.1 + a.1 ^ 2) by ring,
                gf2_add_self, zero_add, gf2Trace_add, gf2_5_trace_sq, gf2_add_self]
            have hyt_eq : y_t = y_e + 1 := by
              rcases hyt_mem with hyt | hyt
              · exfalso
                have htr1 : gf2Trace 5 (y_e + 1 + y₁) = 1 := by
                  calc gf2Trace 5 (y_e + 1 + y₁) = gf2Trace 5 ((y_e + y₁) + 1) := by ring_nf
                    _ = gf2Trace 5 (y_e + y₁) + gf2Trace 5 1 := gf2Trace_add _ _ _
                    _ = 1 := by rw [← hyt, hyt_tr, zero_add, gf2_5_trace_one]
                rw [hsame_tr] at htr1; exact zero_ne_one htr1
              · exact hyt
            have ha_eq : a = a₁ := gf2_5_sq_add_self_bijective_kerTr.1 (Subtype.ext (by
              change a.1 ^ 2 + a.1 = a₁.1 ^ 2 + a₁.1
              have h1 := congr_arg Subtype.val ha₁
              change a₁.1 ^ 2 + a₁.1 = y_t + y₁ at h1
              rw [h1, hyt_eq, ← hhit, hc1]
              calc a.1 ^ 2 + a.1 = (y₁ + y₁) + (a.1 ^ 2 + a.1) := by rw [gf2_add_self, zero_add]
                _ = y₁ + a.1 + a.1 ^ 2 + y₁ := by ring))
            exact hane ha_eq
        exact hη_x1_vanish _ _ _ (Or.inr rfl) hnot_hit.1 hnot_hit.2
      · intro h; exact absurd (Finset.mem_univ a₁) h
    · intro u _ hune
      apply hρ'_char_out
      intro hmem
      change (u : GF2 5) ^ (2 ^ (0 + 1) - 1) * g.coeff 0 = 0 ∨
        (u : GF2 5) ^ (2 ^ (0 + 1) - 1) * g.coeff 0 = 1 at hmem
      simp only [zero_add, pow_one, Nat.reduceSub, pow_one] at hmem
      rcases hmem with h0 | h1
      · exact mul_ne_zero (Units.ne_zero u) hx0 h0
      · apply hune; apply Units.ext
        change (u : GF2 5) = (g.coeff 0)⁻¹
        exact mul_right_cancel₀ hx0 (h1.trans (inv_mul_cancel₀ hx0).symm)
    · intro h; exact absurd (Finset.mem_univ u₁) h
  · push Not at hx0
    by_cases hy0 : g.coeff 1 ≠ 0
    · -- Layer 2: x = 0, y ≠ 0 -> unique u with u^3 * y = 1 survives; quad2 gives ≠ 0!
      obtain ⟨u₂, hu₂⟩ := (gf2_pow_mersenne_bijective (d := 5) (k := 2) (by decide) (by norm_num) (by norm_num)).2
        (Units.mk0 (g.coeff 1) hy0)⁻¹
      rw [Finset.sum_eq_single u₂]
      · set g₂ := skewAction 5 u₂ g
        have hg₂_x : g₂.coeff 0 = 0 := by change (u₂ : GF2 5) ^ _ * g.coeff 0 = 0; rw [hx0, mul_zero]
        have hg₂_y : g₂.coeff 1 = 1 := by
          change (u₂ : GF2 5) ^ (2 ^ 2 - 1) * g.coeff 1 = 1
          have hu2_val : (u₂ : GF2 5) ^ (2 ^ 2 - 1) = (g.coeff 1)⁻¹ := by
            have := congr_arg Units.val hu₂; simpa using this
          rw [hu2_val, inv_mul_cancel₀ hy0]
        set z₂ := g₂.coeff 2; set w₂ := g₂.coeff 3
        have hg₂_eq : g₂ = mkQ5 0 1 z₂ w₂ := by have := skew5_eta g₂; rw [hg₂_x, hg₂_y] at this; exact this
        rw [hρ'_char_in g₂ (Or.inl hg₂_x)]
        -- Evaluate each term via mkQ5_conj_x_0 and factor out (0, 1, 0, 0) and constant sign!
        let L₂ : gf2_5_kerTr →+ ZMod 2 :=
          { toFun := fun a => gf2TraceZ2 5 (by norm_num) (e * (a.1 + a.1 ^ 4) + (a.1 * z₂ ^ 2 + z₂ * a.1 ^ 8))
            map_zero' := by simp
            map_add' := fun a b => by
              change gf2TraceZ2 5 (by norm_num) (e * ((a.1 + b.1) + (a.1 + b.1) ^ 4) +
                ((a.1 + b.1) * z₂ ^ 2 + z₂ * (a.1 + b.1) ^ 8)) = _
              have h4 : (a.1 + b.1) ^ 4 = a.1 ^ 4 + b.1 ^ 4 := by
                rw [show (a.1 + b.1) ^ 4 = ((a.1 + b.1) ^ 2) ^ 2 by ring, gf2_add_sq, gf2_add_sq]; ring
              have h8 : (a.1 + b.1) ^ 8 = a.1 ^ 8 + b.1 ^ 8 := by
                rw [show (a.1 + b.1) ^ 8 = ((a.1 + b.1) ^ 4) ^ 2 by ring, h4, gf2_add_sq]; ring
              rw [h4, h8, ← map_add]
              congr 1; ring }
        have hterm : ∀ a : gf2_5_kerTr,
            η.character ⟨mkQ5 a.1 0 0 0 * g₂ * (mkQ5 a.1 0 0 0)⁻¹,
              Subgroup.Normal.conj_mem inferInstance g₂ (Or.inl hg₂_x) (mkQ5 a.1 0 0 0)⟩ =
            ((4 : ℂ) * ε₁ * gf2_5_trSign (e * z₂ + w₂)) *
              (zmod2Sign (gf2TraceZ2 5 (by norm_num) (a.1 ^ 9 + a.1 ^ 12) + L₂ a) : ℂ) := by
          intro a
          have hconj := mkQ5_conj_x_0 a.1 1 z₂ w₂
          have hsub : (⟨mkQ5 a.1 0 0 0 * g₂ * (mkQ5 a.1 0 0 0)⁻¹,
              Subgroup.Normal.conj_mem inferInstance g₂ (Or.inl hg₂_x) (mkQ5 a.1 0 0 0)⟩ : skew5SubgroupH) =
              ⟨mkQ5 0 1 0 0, hy1_memH⟩ *
              ⟨mkQ5 0 0 (z₂ + a.1 + a.1 ^ 4) (w₂ + a.1 * z₂ ^ 2 + a.1 ^ 12 + z₂ * a.1 ^ 8 + a.1 ^ 9), Or.inl rfl⟩ := by
            apply Subtype.ext
            change mkQ5 a.1 0 0 0 * g₂ * (mkQ5 a.1 0 0 0)⁻¹ =
              mkQ5 0 1 0 0 * mkQ5 0 0 (z₂ + a.1 + a.1 ^ 4) (w₂ + a.1 * z₂ ^ 2 + a.1 ^ 12 + z₂ * a.1 ^ 8 + a.1 ^ 9)
            rw [hg₂_eq, hconj, mkQ5_mul]; simp
          rw [hsub, hη_mulA4 ⟨mkQ5 0 1 0 0, hy1_memH⟩ (z₂ + a.1 + a.1 ^ 4)
            (w₂ + a.1 * z₂ ^ 2 + a.1 ^ 12 + z₂ * a.1 ^ 8 + a.1 ^ 9) (Or.inl rfl)]
          have hch_y1 : η.character ⟨mkQ5 0 1 0 0, hy1_memH⟩ = (4 : ℂ) * ε₁ := by
            rw [Representation.character, hη_y1, map_smul, LinearMap.trace_one,
              Module.finrank_fin_fun, hd₀_eq, smul_eq_mul, mul_comm]; norm_num
          rw [hch_y1]
          have harg : e * (z₂ + a.1 + a.1 ^ 4) + (w₂ + a.1 * z₂ ^ 2 + a.1 ^ 12 + z₂ * a.1 ^ 8 + a.1 ^ 9) =
              (e * z₂ + w₂) + ((a.1 ^ 9 + a.1 ^ 12) + (e * (a.1 + a.1 ^ 4) + (a.1 * z₂ ^ 2 + z₂ * a.1 ^ 8))) := by
            ring
          rw [harg, gf2_5_trSign_add]
          have hsign2 : gf2_5_trSign ((a.1 ^ 9 + a.1 ^ 12) + (e * (a.1 + a.1 ^ 4) + (a.1 * z₂ ^ 2 + z₂ * a.1 ^ 8))) =
              (zmod2Sign (gf2TraceZ2 5 (by norm_num) (a.1 ^ 9 + a.1 ^ 12) + L₂ a) : ℂ) := by
            change (zmod2Sign (gf2TraceZ2 5 (by norm_num) ((a.1 ^ 9 + a.1 ^ 12) + (e * (a.1 + a.1 ^ 4) + (a.1 * z₂ ^ 2 + z₂ * a.1 ^ 8)))) : ℂ) = _
            rw [map_add]; rfl
          rw [hsign2]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) (gf2_5_trSign_ne_zero _))
          (gf2_5_quad2_sum_ne_zero L₂)
        intro hε0; rw [hε0, norm_zero] at hε₁_norm; norm_num at hε₁_norm
      · intro u _ hune
        have hux : (skewAction 5 u g).coeff 0 = 0 := by change (u : GF2 5) ^ _ * g.coeff 0 = 0; rw [hx0, mul_zero]
        have huy0 : (skewAction 5 u g).coeff 1 ≠ 0 := by
          change (u : GF2 5) ^ (2 ^ 2 - 1) * g.coeff 1 ≠ 0
          exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero u)) hy0
        have huy1 : (skewAction 5 u g).coeff 1 ≠ 1 := by
          intro h1
          apply hune
          apply (gf2_pow_mersenne_bijective (d := 5) (k := 2) (by decide) (by norm_num) (by norm_num)).1
          rw [hu₂]; apply Units.ext
          change (u : GF2 5) ^ (2 ^ 2 - 1) = (g.coeff 1)⁻¹
          exact mul_right_cancel₀ hy0 (h1.trans (inv_mul_cancel₀ hy0).symm)
        rw [hρ'_char_in _ (Or.inl hux)]
        refine Finset.sum_eq_zero fun a _ => ?_
        set yu := (skewAction 5 u g).coeff 1
        set zu := (skewAction 5 u g).coeff 2
        set wu := (skewAction 5 u g).coeff 3
        have hconj := mkQ5_conj_x_0 a.1 yu zu wu
        have hg_eq : skewAction 5 u g = mkQ5 0 yu zu wu := by
          have := skew5_eta (skewAction 5 u g); rw [hux] at this; exact this
        have hsub : (⟨mkQ5 a.1 0 0 0 * skewAction 5 u g * (mkQ5 a.1 0 0 0)⁻¹,
            Subgroup.Normal.conj_mem inferInstance _ (Or.inl hux) (mkQ5 a.1 0 0 0)⟩ : skew5SubgroupH) =
            ⟨mkQ5 0 yu (zu + a.1 * yu ^ 2 + yu * a.1 ^ 4)
              (wu + a.1 * zu ^ 2 + yu * a.1 ^ 12 + zu * a.1 ^ 8 + yu ^ 2 * a.1 ^ 9), Or.inl rfl⟩ := by
          apply Subtype.ext
          change mkQ5 a.1 0 0 0 * skewAction 5 u g * (mkQ5 a.1 0 0 0)⁻¹ = _
          rw [hg_eq, hconj]
        rw [hsub]
        exact hη_y_vanish yu _ _ (Or.inl rfl) huy0 huy1
      · intro h; exact absurd (Finset.mem_univ u₂) h
    · push Not at hy0
      by_cases hz0 : g.coeff 2 ≠ 0
      · -- Layer 3: x = 0, y = 0, z ≠ 0 -> unique u with u^7 * z = 1 survives!
        obtain ⟨u₃, hu₃⟩ := (gf2_pow_mersenne_bijective (d := 5) (k := 3) (by decide) (by norm_num) (by norm_num)).2
          (Units.mk0 (g.coeff 2) hz0)⁻¹
        rw [Finset.sum_eq_single u₃]
        · set g₃ := skewAction 5 u₃ g
          have hg₃_x : g₃.coeff 0 = 0 := by change (u₃ : GF2 5) ^ _ * g.coeff 0 = 0; rw [hx0, mul_zero]
          have hg₃_y : g₃.coeff 1 = 0 := by change (u₃ : GF2 5) ^ _ * g.coeff 1 = 0; rw [hy0, mul_zero]
          have hg₃_z : g₃.coeff 2 = 1 := by
            change (u₃ : GF2 5) ^ (2 ^ 3 - 1) * g.coeff 2 = 1
            have hu3_val : (u₃ : GF2 5) ^ (2 ^ 3 - 1) = (g.coeff 2)⁻¹ := by
              have := congr_arg Units.val hu₃; simpa using this
            rw [hu3_val, inv_mul_cancel₀ hz0]
          set w₃ := g₃.coeff 3
          have hg₃_eq : g₃ = mkQ5 0 0 1 w₃ := by
            have := skew5_eta g₃; rw [hg₃_x, hg₃_y, hg₃_z] at this; exact this
          rw [hρ'_char_in g₃ (Or.inl hg₃_x)]
          have hterm : ∀ a : gf2_5_kerTr,
              η.character ⟨mkQ5 a.1 0 0 0 * g₃ * (mkQ5 a.1 0 0 0)⁻¹,
                Subgroup.Normal.conj_mem inferInstance g₃ (Or.inl hg₃_x) (mkQ5 a.1 0 0 0)⟩ =
              (4 : ℂ) * gf2_5_trSign (e + w₃) := by
            intro a
            have hconj := mkQ5_conj_x_0 a.1 0 1 w₃
            have hsub : (⟨mkQ5 a.1 0 0 0 * g₃ * (mkQ5 a.1 0 0 0)⁻¹,
                Subgroup.Normal.conj_mem inferInstance g₃ (Or.inl hg₃_x) (mkQ5 a.1 0 0 0)⟩ : skew5SubgroupH) =
                ⟨mkQ5 0 0 1 (w₃ + a.1 + a.1 ^ 8), Or.inl rfl⟩ := by
              apply Subtype.ext
              change mkQ5 a.1 0 0 0 * g₃ * (mkQ5 a.1 0 0 0)⁻¹ = mkQ5 0 0 1 (w₃ + a.1 + a.1 ^ 8)
              rw [hg₃_eq, hconj]; congr 1 <;> ring
            rw [hsub, Representation.character, hη_A4 1 (w₃ + a.1 + a.1 ^ 8) (Or.inl rfl),
              map_smul, LinearMap.trace_one, Module.finrank_fin_fun, hd₀_eq, smul_eq_mul, mul_comm]
            have htr0 : gf2Trace 5 (a.1 + a.1 ^ 8) = 0 := by
              rw [gf2Trace_add, gf2_5_trace_pow8, gf2_add_self]
            have harg : e * 1 + (w₃ + a.1 + a.1 ^ 8) = (e + w₃) + (a.1 + a.1 ^ 8) := by ring
            rw [harg, gf2_5_trSign_add, (gf2_5_trSign_eq_one_iff _).mpr htr0, mul_one]; norm_num
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, gf2_5_kerTr_card, nsmul_eq_mul]
          exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (gf2_5_trSign_ne_zero _))
        · intro u _ hune
          set gu := skewAction 5 u g
          have hux : gu.coeff 0 = 0 := by change (u : GF2 5) ^ _ * g.coeff 0 = 0; rw [hx0, mul_zero]
          have huy : gu.coeff 1 = 0 := by change (u : GF2 5) ^ _ * g.coeff 1 = 0; rw [hy0, mul_zero]
          have huz0 : gu.coeff 2 ≠ 0 := by
            change (u : GF2 5) ^ (2 ^ 3 - 1) * g.coeff 2 ≠ 0
            exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero u)) hz0
          have huz1 : gu.coeff 2 ≠ 1 := by
            intro h1; apply hune
            apply (gf2_pow_mersenne_bijective (d := 5) (k := 3) (by decide) (by norm_num) (by norm_num)).1
            rw [hu₃]; apply Units.ext
            change (u : GF2 5) ^ (2 ^ 3 - 1) = (g.coeff 2)⁻¹
            exact mul_right_cancel₀ hz0 (h1.trans (inv_mul_cancel₀ hz0).symm)
          set zu := gu.coeff 2; set wu := gu.coeff 3
          have hgu_eq : gu = mkQ5 0 0 zu wu := by have := skew5_eta gu; rw [hux, huy] at this; exact this
          rw [hρ'_char_in gu (Or.inl hux)]
          have hterm : ∀ a : gf2_5_kerTr,
              η.character ⟨mkQ5 a.1 0 0 0 * gu * (mkQ5 a.1 0 0 0)⁻¹,
                Subgroup.Normal.conj_mem inferInstance gu (Or.inl hux) (mkQ5 a.1 0 0 0)⟩ =
              ((4 : ℂ) * gf2_5_trSign (e * zu + wu)) * gf2_5_trSign (a.1 * (zu ^ 2 + zu ^ 4)) := by
            intro a
            have hconj := mkQ5_conj_x_0 a.1 0 zu wu
            have hsub : (⟨mkQ5 a.1 0 0 0 * gu * (mkQ5 a.1 0 0 0)⁻¹,
                Subgroup.Normal.conj_mem inferInstance gu (Or.inl hux) (mkQ5 a.1 0 0 0)⟩ : skew5SubgroupH) =
                ⟨mkQ5 0 0 zu (wu + a.1 * zu ^ 2 + zu * a.1 ^ 8), Or.inl rfl⟩ := by
              apply Subtype.ext
              change mkQ5 a.1 0 0 0 * gu * (mkQ5 a.1 0 0 0)⁻¹ = mkQ5 0 0 zu (wu + a.1 * zu ^ 2 + zu * a.1 ^ 8)
              rw [hgu_eq, hconj]; congr 1 <;> ring
            rw [hsub, Representation.character, hη_A4 zu (wu + a.1 * zu ^ 2 + zu * a.1 ^ 8) (Or.inl rfl),
              map_smul, LinearMap.trace_one, Module.finrank_fin_fun, hd₀_eq, smul_eq_mul]
            have harg : e * zu + (wu + a.1 * zu ^ 2 + zu * a.1 ^ 8) =
                (e * zu + wu) + (a.1 * zu ^ 2 + zu * a.1 ^ 8) := by ring
            have htr_z : gf2Trace 5 (a.1 * zu ^ 2 + zu * a.1 ^ 8) = gf2Trace 5 (a.1 * (zu ^ 2 + zu ^ 4)) := by
              have h4 : gf2Trace 5 (zu * a.1 ^ 8) = gf2Trace 5 (a.1 * zu ^ 4) := by
                rw [← gf2_5_trace_pow4 (zu * a.1 ^ 8), mul_pow, ← pow_mul]; norm_num; rw [gf2_5_pow_32_eq, mul_comm]
              rw [gf2Trace_add, h4, ← gf2Trace_add, ← mul_add]
            have hs_eq : gf2_5_trSign (a.1 * zu ^ 2 + zu * a.1 ^ 8) = gf2_5_trSign (a.1 * (zu ^ 2 + zu ^ 4)) := by
              change (zmod2Sign (if gf2Trace 5 (a.1 * zu ^ 2 + zu * a.1 ^ 8) = 0 then 0 else 1) : ℂ) =
                (zmod2Sign (if gf2Trace 5 (a.1 * (zu ^ 2 + zu ^ 4)) = 0 then 0 else 1) : ℂ)
              rw [htr_z]
            rw [harg, gf2_5_trSign_add, hs_eq]; norm_num; ring
          simp_rw [hterm, ← Finset.mul_sum]
          have hcz_ne : zu ^ 2 + zu ^ 4 ≠ 0 := by
            intro h0
            have hsq : (zu ^ 2 + zu) ^ 2 = 0 := by rw [gf2_add_sq]; linear_combination h0
            rcases (gf2_5_sq_add_self_ker zu).mp (eq_zero_of_pow_eq_zero hsq) with h | h <;> contradiction
          have hcz_tr : gf2Trace 5 (zu ^ 2 + zu ^ 4) = 0 := by
            rw [gf2Trace_add, gf2_5_trace_pow4, gf2_5_trace_sq, gf2_add_self]
          rw [gf2_5_trSign_sum_kerTr_eq_zero hcz_ne hcz_tr, mul_zero]
        · intro h; exact absurd (Finset.mem_univ u₃) h
      · push Not at hz0
        -- Layer 4: g ∈ K_4 = Z(Q), odd sum of 31 terms each ±64!
        have hg_K4 : ∀ u : (GF2 5)ˣ, skewAction 5 u g = mkQ5 0 0 0 ((skewAction 5 u g).coeff 3) := by
          intro u
          ext i; fin_cases i
          · change (u : GF2 5) ^ _ * g.coeff 0 = 0; rw [hx0, mul_zero]
          · change (u : GF2 5) ^ _ * g.coeff 1 = 0; rw [hy0, mul_zero]
          · change (u : GF2 5) ^ _ * g.coeff 2 = 0; rw [hz0, mul_zero]
          · rfl
        have hterm : ∀ u : (GF2 5)ˣ, ρ'.character (skewAction 5 u g) =
            gf2_5_trSign ((skewAction 5 u g).coeff 3) * (64 : ℂ) := by
          intro u
          nth_rw 1 [hg_K4 u]
          rw [Representation.character, hρ'_K4, map_smul, LinearMap.trace_one,
            Module.finrank_fin_fun, hm_64, smul_eq_mul]; norm_num
        simp_rw [hterm, ← Finset.sum_mul]
        refine mul_ne_zero ?_ (by norm_num)
        apply sum_pm_one_odd_ne_zero
        · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, gf2_units_card (d := 5) (by norm_num)]
          exact ⟨15, by norm_num⟩
        · intro u _; exact gf2_5_trSign_pm _

end MoretoZeros.Proofs
