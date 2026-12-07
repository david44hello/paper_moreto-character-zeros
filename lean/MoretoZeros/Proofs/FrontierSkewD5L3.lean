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

/-- **Level 3 Complete Analysis (`K_4 ≤ ker ρ`, `K_3 ≰ ker ρ`)**:
Every irreducible representation `ρ` of `SkewPowerGroup 5` trivial on `K_4` and nontrivial on `K_3`
has degree `m = 16 ≤ 64` AND satisfies `∑ u : (GF2 5)ˣ, ρ.character (skewAction 5 u g) ≠ 0` for all `g`. -/
theorem skew5_level3_deg_and_sum_ne_zero {m : ℕ}
    (ρ : Representation ℂ (SkewPowerGroup 5) (Fin m → ℂ)) (hρ_irr : ρ.IsIrreducible)
    (hker4 : ∀ x ∈ skewCongruenceSubgroup 5 4, ρ.character x = ρ.character 1)
    (hnt3 : ∃ z : SkewPowerGroup 5, z ∈ skewCongruenceSubgroup 5 3 ∧ ρ.character z ≠ ρ.character 1) :
    m = 16 ∧ ∀ g : SkewPowerGroup 5, ∑ u : (GF2 5)ˣ, ρ.character (skewAction 5 u g) ≠ 0 := by
  classical
  have hm_pos : 0 < m := by
    by_contra h0
    have h0' : m = 0 := by omega
    subst h0'
    have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := hρ_irr.bot_ne_top
    apply hne
    exact le_antisymm bot_le (fun v _ => by rw [Subsingleton.elim v 0]; exact Submodule.zero_mem _)
  have hρ_K4 : ∀ x ∈ skewCongruenceSubgroup 5 4, ρ x = 1 :=
    fun x hx => rep_eq_one_of_character_eq_one ρ x (hker4 x hx)
  -- Step 1: On K_3, ρ acts by ±1 scalars (-1)^{Tr(c * z)} with c ≠ 0
  have hρ_K3_scalar : ∀ z : GF2 5, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ρ (mkQ5 0 0 z 0) = ε • 1 ∧ ρ.character (mkQ5 0 0 z 0) = ε * ρ.character 1 := by
    intro z
    have hz_mem : mkQ5 0 0 z 0 ∈ skewCongruenceSubgroup 5 3 := by intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide)
    have hcomm_ρ : ∀ q : SkewPowerGroup 5, ρ (mkQ5 0 0 z 0) * ρ q = ρ q * ρ (mkQ5 0 0 z 0) := by
      intro q
      have hq1 : q ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
      have hc : ⁅mkQ5 0 0 z 0, q⁆ ∈ skewCongruenceSubgroup 5 4 := skew_comm_mem_K hz_mem hq1
      have hsp : mkQ5 0 0 z 0 * q = ⁅mkQ5 0 0 z 0, q⁆ * (q * mkQ5 0 0 z 0) := by
        rw [commutatorElement_def]; group
      rw [← map_mul, hsp, map_mul, hρ_K4 _ hc, one_mul, map_mul]
    have : ρ.IsIrreducible := hρ_irr
    let f_int : Representation.IntertwiningMap ρ ρ :=
      { toLinearMap := ρ (mkQ5 0 0 z 0)
        isIntertwining' := fun q => by
          apply LinearMap.ext; intro v
          change ρ (mkQ5 0 0 z 0) (ρ q v) = ρ q (ρ (mkQ5 0 0 z 0) v)
          rw [← Module.End.mul_apply, ← Module.End.mul_apply, hcomm_ρ q] }
    obtain ⟨ε, hε_map⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 f_int
    have hε : ρ (mkQ5 0 0 z 0) = ε • 1 := by
      have h1 := congr_arg Representation.IntertwiningMap.toLinearMap hε_map
      apply LinearMap.ext; intro v
      simpa [f_int, Algebra.algebraMap_eq_smul_one] using
        (congr_arg (fun l : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) => l v) h1).symm
    have hsq : mkQ5 0 0 z 0 * mkQ5 0 0 z 0 = 1 := by rw [mkQ5_mul, mkQ5_one]; simp [gf2_add_self]
    have hε2 : ε ^ 2 = 1 := by
      have h1 : ρ (mkQ5 0 0 z 0) * ρ (mkQ5 0 0 z 0) = 1 := by rw [← map_mul, hsq, map_one]
      rw [hε, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul, ← sq] at h1
      simpa using congr_fun (congr_arg (fun f : Module.End ℂ (Fin m → ℂ) => f (fun _ => 1)) h1) ⟨0, hm_pos⟩
    have hpm : ε = 1 ∨ ε = -1 := by
      rcases mul_eq_zero.mp (show (ε - 1) * (ε + 1) = 0 by linear_combination hε2) with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    have hch : ρ.character (mkQ5 0 0 z 0) = ε * ρ.character 1 := by
      rw [Representation.character, hε, map_smul, smul_eq_mul, ← map_one ρ, ← Representation.character]
    exact ⟨ε, hpm, hε, hch⟩
  let fK3 : GF2 5 →+ ZMod 2 :=
    { toFun := fun z => if ρ.character (mkQ5 0 0 z 0) = ρ.character 1 then 0 else 1
      map_zero' := by rw [← mkQ5_one]; simp
      map_add' := fun z₁ z₂ => by
        obtain ⟨ε₁, h1, hρ1, hch1⟩ := hρ_K3_scalar z₁
        obtain ⟨ε₂, h2, hρ2, hch2⟩ := hρ_K3_scalar z₂
        have hmul : mkQ5 0 0 (z₁ + z₂) 0 = mkQ5 0 0 z₁ 0 * mkQ5 0 0 z₂ 0 := by rw [mkQ5_mul]; simp
        have hch12 : ρ.character (mkQ5 0 0 (z₁ + z₂) 0) = (ε₁ * ε₂) * ρ.character 1 := by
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
        change (if ρ.character (mkQ5 0 0 (z₁ + z₂) 0) = ρ.character 1 then (0 : ZMod 2) else 1) =
          (if ρ.character (mkQ5 0 0 z₁ 0) = ρ.character 1 then 0 else 1) +
          (if ρ.character (mkQ5 0 0 z₂ 0) = ρ.character 1 then 0 else 1)
        rw [hch1, hch2, hch12]
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · simp
        · simp only [one_mul, neg_mul, ↓reduceIte, hneg_ne, zero_add]
        · simp only [one_mul, neg_mul, ↓reduceIte, hneg_ne, add_zero]
        · simp only [neg_mul, mul_neg, one_mul, mul_one, neg_neg, ↓reduceIte, hneg_ne]; decide }
  obtain ⟨cK3, hcK3_eq, _⟩ := gf2_dual_trace (d := 5) (by norm_num) fK3
  have hcK3_ne : cK3 ≠ 0 := by
    intro h0
    obtain ⟨z, hz_mem, hz_ne⟩ := hnt3
    have hz_fac : z = mkQ5 0 0 (z.coeff 2) 0 * mkQ5 0 0 0 (z.coeff 3) := by
      have heta := skew5_eta z
      rw [hz_mem 0 (by decide), hz_mem 1 (by decide)] at heta
      rw [mkQ5_mul]; simp [← heta]
    have hch_z : ρ.character z = ρ.character (mkQ5 0 0 (z.coeff 2) 0) := by
      nth_rw 1 [hz_fac]
      rw [Representation.character, ρ.map_mul,
        hρ_K4 _ (mkQ5_mem_K4 (z.coeff 3)), mul_one]; rfl
    have hf0 : fK3 (z.coeff 2) = 0 := by rw [hcK3_eq, h0, zero_mul, map_zero]
    change (if ρ.character (mkQ5 0 0 (z.coeff 2) 0) = ρ.character 1 then (0 : ZMod 2) else 1) = 0 at hf0
    rw [← hch_z] at hf0
    simp only [hz_ne, ↓reduceIte] at hf0
    exact one_ne_zero hf0
  -- Normalize cK3 = 1 via C_{31}-conjugation (u ↦ u^7 is bijective)
  obtain ⟨u₀, hu₀⟩ := (gf2_pow_mersenne_bijective (d := 5) (k := 3) (by decide) (by norm_num) (by norm_num)).2
    (Units.mk0 cK3⁻¹ (inv_ne_zero hcK3_ne))
  let ρ' : Representation ℂ (SkewPowerGroup 5) (Fin m → ℂ) := ρ.comp (skewAction 5 u₀).toMonoidHom
  have hρ'_irr : ρ'.IsIrreducible := by
    let oiso : Subrepresentation ρ' ≃o Subrepresentation ρ :=
      { toFun := fun W =>
          { toSubmodule := W.toSubmodule
            apply_mem_toSubmodule := fun g v hv => by
              have h := W.apply_mem_toSubmodule ((skewAction 5 u₀).symm g) hv; simpa [ρ'] using h }
        invFun := fun W =>
          { toSubmodule := W.toSubmodule
            apply_mem_toSubmodule := fun g v hv => W.apply_mem_toSubmodule (skewAction 5 u₀ g) hv }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact oiso.isSimpleOrder_iff.mpr hρ_irr
  have hρ'_K4 : ∀ x ∈ skewCongruenceSubgroup 5 4, ρ' x = 1 := fun x hx =>
    hρ_K4 _ (skewAction_mem_K u₀ hx)
  have hρ'_K3 : ∀ z w : GF2 5, ρ' (mkQ5 0 0 z w) = gf2_5_trSign z • 1 := by
    intro z w
    have hfac : mkQ5 0 0 z w = mkQ5 0 0 z 0 * mkQ5 0 0 0 w := by rw [mkQ5_mul]; simp
    rw [hfac, ρ'.map_mul, hρ'_K4 _ (mkQ5_mem_K4 w), mul_one]
    have hact : skewAction 5 u₀ (mkQ5 0 0 z 0) = mkQ5 0 0 (cK3⁻¹ * z) 0 := by
      have hu₀_val : (u₀ : GF2 5) ^ (2 ^ 3 - 1) = cK3⁻¹ := by
        have := congr_arg Units.val hu₀; simpa using this
      ext i; fin_cases i
      · change (u₀ : GF2 5) ^ _ * 0 = 0; rw [mul_zero]
      · change (u₀ : GF2 5) ^ _ * 0 = 0; rw [mul_zero]
      · change (u₀ : GF2 5) ^ (2 ^ 3 - 1) * z = cK3⁻¹ * z; rw [hu₀_val]
      · change (u₀ : GF2 5) ^ _ * 0 = 0; rw [mul_zero]
    change ρ (skewAction 5 u₀ (mkQ5 0 0 z 0)) = _
    rw [hact]
    obtain ⟨ε, hpm, hρε, hchε⟩ := hρ_K3_scalar (cK3⁻¹ * z)
    rw [hρε]; congr 1
    have hf : fK3 (cK3⁻¹ * z) = gf2TraceZ2 5 (by norm_num) z := by
      rw [hcK3_eq, ← mul_assoc, mul_inv_cancel₀ hcK3_ne, one_mul]
    change (if ρ.character (mkQ5 0 0 (cK3⁻¹ * z) 0) = ρ.character 1 then (0 : ZMod 2) else 1) =
      gf2TraceZ2 5 (by norm_num) z at hf
    have hθ1_ne : ρ.character 1 ≠ 0 := by
      rw [Representation.character, map_one, LinearMap.trace_one, Module.finrank_fin_fun]
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
    have hneg_ne : -ρ.character 1 ≠ ρ.character 1 := by
      intro h; apply hθ1_ne
      have : (2 : ℂ) * ρ.character 1 = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rw [hchε] at hf
    rcases hpm with rfl | rfl
    · simp only [one_mul, ↓reduceIte] at hf; simp [gf2_5_trSign, ← hf, zmod2Sign_zero]
    · simp only [neg_mul, one_mul, hneg_ne, ↓reduceIte] at hf; simp [gf2_5_trSign, ← hf, zmod2Sign_one]
  -- Step 2: Descend ρ' to Qbar = SkewPowerGroup 5 ⧸ K_4 and apply clifford_normal_induced_char to K_2 / K_4!
  let K4 := skewCongruenceSubgroup 5 4
  let Qbar := SkewPowerGroup 5 ⧸ K4
  let ρbar : Representation ℂ Qbar (Fin m → ℂ) :=
    QuotientGroup.lift K4 ρ' (fun x hx => hρ'_K4 x hx)
  have hρbar_irr : ρbar.IsIrreducible := by
    let oiso : Subrepresentation ρbar ≃o Subrepresentation ρ' :=
      { toFun := fun W =>
          { toSubmodule := W.toSubmodule
            apply_mem_toSubmodule := fun g v hv => W.apply_mem_toSubmodule (QuotientGroup.mk g) hv }
        invFun := fun W =>
          { toSubmodule := W.toSubmodule
            apply_mem_toSubmodule := fun q v hv => by
              rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
              exact W.apply_mem_toSubmodule g hv }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact oiso.isSimpleOrder_iff.mpr hρ'_irr
  let A3 : Subgroup Qbar := (skewCongruenceSubgroup 5 2).map (QuotientGroup.mk' K4)
  have hA3_norm : A3.Normal :=
    { conj_mem := fun y hy q => by
        rcases hy with ⟨x, hx, rfl⟩
        rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
        exact ⟨g * x * g⁻¹, Subgroup.Normal.conj_mem inferInstance x hx g, rfl⟩ }
  have hA3_comm : IsMulCommutative A3 := by
    refine ⟨⟨fun a b => ?_⟩⟩
    rcases a with ⟨_, x, hx, rfl⟩
    rcases b with ⟨_, y, hy, rfl⟩
    apply Subtype.ext
    change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
    rw [QuotientGroup.eq]
    have hcomm : ⁅x⁻¹, y⁻¹⁆ ∈ K4 := skew_comm_mem_K ((skewCongruenceSubgroup 5 2).inv_mem hx)
      ((skewCongruenceSubgroup 5 2).inv_mem hy)
    have hrel : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by rw [commutatorElement_def]; group
    rw [hrel]
    exact skew_comm_mem_K ((skewCongruenceSubgroup 5 2).inv_mem hy) ((skewCongruenceSubgroup 5 2).inv_mem hx)
  -- Pick a linear character μ₃ of A3 appearing in ρbar|_{A3}
  have hnt_V : Nontrivial (Fin m → ℂ) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congr_fun h ⟨0, hm_pos⟩)⟩⟩
  obtain ⟨U3, hU3_irr⟩ := exists_irr_subrep_of_nontrivial (ρbar.comp A3.subtype) hnt_V
  have hU3_dim1 : Module.finrank ℂ U3.toSubmodule = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (ρ := U3.toRepresentation)
  let bU3 := Module.finBasisOfFinrankEq ℂ U3.toSubmodule hU3_dim1
  let v0 : Fin m → ℂ := (bU3 0).1
  have hv0_ne : v0 ≠ 0 := fun h => bU3.ne_zero 0 (Subtype.ext h)
  have heig3 : ∀ a : A3, ∃ c : ℂ, ρbar a.1 v0 = c • v0 := by
    intro a
    refine ⟨bU3.repr (U3.toRepresentation a (bU3 0)) 0, ?_⟩
    have h1 := congr_arg Subtype.val (bU3.sum_repr (U3.toRepresentation a (bU3 0)))
    simp only [Fin.sum_univ_one, Fin.isValue, Submodule.coe_smul] at h1
    exact h1.symm
  let lamFun : A3 → ℂ := fun a => Classical.choose (heig3 a)
  have hlamFun : ∀ a : A3, ρbar a.1 v0 = lamFun a • v0 := fun a => Classical.choose_spec (heig3 a)
  let μ₃ : A3 →* ℂˣ :=
    { toFun := fun a => Units.mk0 (lamFun a) (by
        intro h0
        have h1 : ρbar (a⁻¹).1 (ρbar a.1 v0) = v0 := by
          rw [← Module.End.mul_apply, ← map_mul, Subgroup.coe_inv, inv_mul_cancel, map_one, Module.End.one_apply]
        rw [hlamFun a, h0, zero_smul, map_zero] at h1; exact hv0_ne h1.symm)
      map_one' := by
        apply Units.ext
        have h1 := hlamFun 1; simp only [Subgroup.coe_one, map_one, Module.End.one_apply] at h1
        exact smul_left_injective ℂ hv0_ne (h1.symm.trans (one_smul ℂ v0).symm)
      map_mul' := fun a₁ a₂ => by
        apply Units.ext
        have h1 := hlamFun (a₁ * a₂)
        rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply, hlamFun a₂, map_smul, hlamFun a₁,
          smul_smul, mul_comm] at h1
        exact (smul_left_injective ℂ hv0_ne h1).symm }
  have hμ3_eig : ∃ v : Fin m → ℂ, v ≠ 0 ∧ ∀ a : A3, ρbar a.1 v = (μ₃ a : ℂ) • v :=
    ⟨v0, hv0_ne, hlamFun⟩
  have hmk_A3 : ∀ y z w : GF2 5, (QuotientGroup.mk (mkQ5 0 y z w) : Qbar) ∈ A3 :=
    fun y z w => ⟨mkQ5 0 y z w, by intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide), rfl⟩
  have hμ3_z : ∀ z w : GF2 5, (μ₃ ⟨QuotientGroup.mk (mkQ5 0 0 z w), hmk_A3 0 z w⟩ : ℂ) = gf2_5_trSign z := by
    intro z w
    have h1 := hlamFun ⟨QuotientGroup.mk (mkQ5 0 0 z w), hmk_A3 0 z w⟩
    change ρ' (mkQ5 0 0 z w) v0 = _ at h1
    rw [hρ'_K3 z w] at h1
    exact (smul_left_injective ℂ hv0_ne h1).symm
  have hμ3_y_pm : ∀ y : GF2 5,
      (μ₃ ⟨QuotientGroup.mk (mkQ5 0 y 0 0), hmk_A3 y 0 0⟩ : ℂ) = 1 ∨
      (μ₃ ⟨QuotientGroup.mk (mkQ5 0 y 0 0), hmk_A3 y 0 0⟩ : ℂ) = -1 := by
    intro y
    have hsq : (⟨QuotientGroup.mk (mkQ5 0 y 0 0), hmk_A3 y 0 0⟩ : A3) *
        ⟨QuotientGroup.mk (mkQ5 0 y 0 0), hmk_A3 y 0 0⟩ = 1 := by
      apply Subtype.ext
      change QuotientGroup.mk (mkQ5 0 y 0 0 * mkQ5 0 y 0 0) = QuotientGroup.mk (1 : SkewPowerGroup 5)
      rw [QuotientGroup.eq, mul_one]
      apply K4.inv_mem
      rw [mkQ5_mul]
      have h0 : mkQ5 (0 + 0) (y + y + 0 * 0 ^ 2) (0 + 0 + 0 * y ^ 2 + y * 0 ^ 4)
          (0 + 0 + 0 * 0 ^ 2 + y * y ^ 4 + 0 * 0 ^ 8) = mkQ5 0 0 0 (y * y ^ 4) := by
        congr 1 <;> simp [gf2_add_self]
      rw [h0]
      exact mkQ5_mem_K4 (y * y ^ 4)
    have h2 : (μ₃ ⟨QuotientGroup.mk (mkQ5 0 y 0 0), hmk_A3 y 0 0⟩ : ℂ) ^ 2 = 1 := by
      rw [sq, ← Units.val_mul, ← map_mul, hsq, map_one, Units.val_one]
    rcases mul_eq_zero.mp (show ((μ₃ ⟨QuotientGroup.mk (mkQ5 0 y 0 0), hmk_A3 y 0 0⟩ : ℂ) - 1) *
      ((μ₃ ⟨QuotientGroup.mk (mkQ5 0 y 0 0), hmk_A3 y 0 0⟩ : ℂ) + 1) = 0 by linear_combination h2) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  let fY : GF2 5 →+ ZMod 2 :=
    { toFun := fun y => if (μ₃ ⟨QuotientGroup.mk (mkQ5 0 y 0 0), hmk_A3 y 0 0⟩ : ℂ) = 1 then 0 else 1
      map_zero' := by
        have h1 : (⟨QuotientGroup.mk (mkQ5 0 0 0 0), hmk_A3 0 0 0⟩ : A3) = 1 :=
          Subtype.ext (show (QuotientGroup.mk (mkQ5 0 0 0 0) : Qbar) = QuotientGroup.mk 1 by rw [mkQ5_one])
        rw [h1, map_one]; simp
      map_add' := fun y₁ y₂ => by
        have hmul : (⟨QuotientGroup.mk (mkQ5 0 (y₁ + y₂) 0 0), hmk_A3 (y₁ + y₂) 0 0⟩ : A3) =
            ⟨QuotientGroup.mk (mkQ5 0 y₁ 0 0), hmk_A3 y₁ 0 0⟩ *
            ⟨QuotientGroup.mk (mkQ5 0 y₂ 0 0), hmk_A3 y₂ 0 0⟩ := by
          apply Subtype.ext
          change QuotientGroup.mk (mkQ5 0 (y₁ + y₂) 0 0) = QuotientGroup.mk (mkQ5 0 y₁ 0 0 * mkQ5 0 y₂ 0 0)
          rw [QuotientGroup.eq, mkQ5_mul]
          have hmem : (mkQ5 0 (y₁ + y₂) 0 0)⁻¹ * mkQ5 0 (y₁ + y₂) 0 (y₁ * y₂ ^ 4) ∈ K4 := by
            rw [mkQ5_inv_y, mkQ5_mul]
            have h0 : mkQ5 (0 + 0) (y₁ + y₂ + (y₁ + y₂) + 0 * 0 ^ 2)
                (0 + 0 + 0 * (y₁ + y₂) ^ 2 + (y₁ + y₂) * 0 ^ 4)
                ((y₁ + y₂) ^ 5 + y₁ * y₂ ^ 4 + 0 * 0 ^ 2 + (y₁ + y₂) * (y₁ + y₂) ^ 4 + 0 * 0 ^ 8) =
                mkQ5 0 0 0 (y₁ * y₂ ^ 4) := by
              congr 1
              · simp
              · simp [gf2_add_self]
              · simp
              · calc (y₁ + y₂) ^ 5 + y₁ * y₂ ^ 4 + 0 * 0 ^ 2 + (y₁ + y₂) * (y₁ + y₂) ^ 4 + 0 * 0 ^ 8
                    = y₁ * y₂ ^ 4 + ((y₁ + y₂) ^ 5 + (y₁ + y₂) ^ 5) := by ring
                  _ = y₁ * y₂ ^ 4 := by rw [gf2_add_self, add_zero]
            rw [h0]; exact mkQ5_mem_K4 _
          simpa using hmem
        change (if (μ₃ ⟨QuotientGroup.mk (mkQ5 0 (y₁ + y₂) 0 0), hmk_A3 (y₁ + y₂) 0 0⟩ : ℂ) = 1
          then (0 : ZMod 2) else 1) = _
        rw [hmul, map_mul, Units.val_mul]
        rcases hμ3_y_pm y₁ with h1 | h1 <;> rcases hμ3_y_pm y₂ with h2 | h2 <;> simp only [h1, h2, mul_neg, mul_one, neg_neg, show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte, add_zero, zero_add]
        try decide }
  obtain ⟨b₃, hb₃_eq, _⟩ := gf2_dual_trace (d := 5) (by norm_num) fY
  have hμ3_formula : ∀ (y z w : GF2 5) (hmem : (QuotientGroup.mk (mkQ5 0 y z w) : Qbar) ∈ A3),
      (μ₃ ⟨QuotientGroup.mk (mkQ5 0 y z w), hmem⟩ : ℂ) = gf2_5_trSign (b₃ * y + z) := by
    intro y z w hmem
    have hmul : (⟨QuotientGroup.mk (mkQ5 0 y z w), hmem⟩ : A3) =
        ⟨QuotientGroup.mk (mkQ5 0 y 0 0), hmk_A3 y 0 0⟩ *
        ⟨QuotientGroup.mk (mkQ5 0 0 z w), hmk_A3 0 z w⟩ := by
      apply Subtype.ext
      change QuotientGroup.mk (mkQ5 0 y z w) = QuotientGroup.mk (mkQ5 0 y 0 0 * mkQ5 0 0 z w)
      rw [mkQ5_mul]; simp
    rw [hmul, map_mul, Units.val_mul, hμ3_z z w, gf2_5_trSign_add]
    congr 1
    have hf := hb₃_eq y
    change (if (μ₃ ⟨QuotientGroup.mk (mkQ5 0 y 0 0), hmk_A3 y 0 0⟩ : ℂ) = 1 then (0 : ZMod 2) else 1) =
      gf2TraceZ2 5 (by norm_num) (b₃ * y) at hf
    rcases hμ3_y_pm y with h1 | hm1
    · rw [h1]; simp only [h1, ↓reduceIte] at hf; simp [gf2_5_trSign, ← hf, zmod2Sign_zero]
    · rw [hm1]; simp only [hm1, show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte] at hf
      simp [gf2_5_trSign, ← hf, zmod2Sign_one]
  -- Step 3: Exact inertia subgroup T3 = inertiaSubgroup A3 μ₃ = H / K_4!
  let H3 : Subgroup Qbar := skew5SubgroupH.map (QuotientGroup.mk' K4)
  have hH3_norm : H3.Normal :=
    { conj_mem := fun y hy q => by
        rcases hy with ⟨x, hx, rfl⟩; rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
        exact ⟨g * x * g⁻¹, Subgroup.Normal.conj_mem inferInstance x hx g, rfl⟩ }
  have hH3_iff : ∀ g : SkewPowerGroup 5, (QuotientGroup.mk g : Qbar) ∈ H3 ↔ g ∈ skew5SubgroupH := by
    intro g; constructor
    · rintro ⟨x, hx, hxq⟩
      change QuotientGroup.mk x = QuotientGroup.mk g at hxq
      rw [QuotientGroup.eq] at hxq
      have hdiff0 : (x⁻¹ * g).coeff 0 = 0 := hxq 0 (by decide)
      have hmul : g = x * (x⁻¹ * g) := by group
      rw [hmul]; exact skew5SubgroupH.mul_mem hx (Or.inl hdiff0)
    · intro hg; exact ⟨g, hg, rfl⟩
  have hinert3_eq : inertiaSubgroup A3 μ₃ = H3 := by
    ext q
    rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
    rw [hH3_iff g]
    have hgi0 : g⁻¹.coeff 0 = g.coeff 0 := by
      have hm := skew_mul_coeff_lt_add (d := 5) (s := 1) (t := 1)
        (x := g⁻¹) (y := g) (by rw [skewCongruenceSubgroup_one]; trivial)
        (by rw [skewCongruenceSubgroup_one]; trivial) 0 (by decide)
      rw [inv_mul_cancel] at hm
      change (0 : GF2 5) = g⁻¹.coeff 0 + g.coeff 0 at hm
      have := congr_arg (· + g.coeff 0) hm.symm
      rwa [add_assoc, gf2_add_self, add_zero, zero_add] at this
    have hconj_y : ∀ y : GF2 5,
        (QuotientGroup.mk (g⁻¹ * mkQ5 0 y 0 0 * g) : Qbar) =
        QuotientGroup.mk (mkQ5 0 y (g.coeff 0 * y ^ 2 + y * (g.coeff 0) ^ 4) 0) := by
      intro y
      have hcomm_mem : ⁅g⁻¹, mkQ5 0 y 0 0⁆ ∈ skewCongruenceSubgroup 5 3 := by
        have hg1 : g⁻¹ ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
        have hy2 : mkQ5 0 y 0 0 ∈ skewCongruenceSubgroup 5 2 := by intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide)
        exact skew_comm_mem_K hg1 hy2
      have hcomm_c2 : ⁅g⁻¹, mkQ5 0 y 0 0⁆.coeff 2 = g.coeff 0 * y ^ 2 + y * (g.coeff 0) ^ 4 := by
        have hg1 : g⁻¹ ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
        have hy2 : mkQ5 0 y 0 0 ∈ skewCongruenceSubgroup 5 2 := by intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide)
        have h := skew_comm_coeff_eq (d := 5) (s := 1) (t := 2) le_rfl (by omega) hg1 hy2 2 rfl
        simpa [mkQ5, hgi0] using h
      have hsp : g⁻¹ * mkQ5 0 y 0 0 * g = ⁅g⁻¹, mkQ5 0 y 0 0⁆ * mkQ5 0 y 0 0 := by
        rw [commutatorElement_def]; group
      rw [hsp, QuotientGroup.eq]
      have hflip : ∀ u v : SkewPowerGroup 5, u * v⁻¹ ∈ K4 → u⁻¹ * v ∈ K4 := by
        intro u v huv
        have h1 : u⁻¹ * (u * v⁻¹)⁻¹ * (u⁻¹)⁻¹ ∈ K4 :=
          (skewCongruenceSubgroup_normal 5 4).conj_mem _ (K4.inv_mem huv) u⁻¹
        have h2 : u⁻¹ * (u * v⁻¹)⁻¹ * (u⁻¹)⁻¹ = u⁻¹ * v := by group
        rwa [h2] at h1
      apply hflip
      rw [skew_mul_inv_mem_K_iff]
      intro m hm
      have h1 := skew_mul_coeff_lt_add (d := 5) (s := 3) (t := 2) hcomm_mem (mkQ5_mem_K2 y 0 0) m (by omega)
      rw [h1]
      fin_cases m
      · change ⁅g⁻¹, mkQ5 0 y 0 0⁆.coeff 0 + (mkQ5 0 y 0 0).coeff 0 = 0
        rw [hcomm_mem 0 (by decide)]; simp [mkQ5]
      · change ⁅g⁻¹, mkQ5 0 y 0 0⁆.coeff 1 + (mkQ5 0 y 0 0).coeff 1 = y
        rw [hcomm_mem 1 (by decide)]; simp [mkQ5]
      · change ⁅g⁻¹, mkQ5 0 y 0 0⁆.coeff 2 + (mkQ5 0 y 0 0).coeff 2 = g.coeff 0 * y ^ 2 + y * g.coeff 0 ^ 4
        rw [hcomm_c2]; simp [mkQ5]
      · exact absurd hm (by decide)
    constructor
    · intro hg
      change g.coeff 0 = 0 ∨ g.coeff 0 = 1
      have htr_y : ∀ y : GF2 5, gf2Trace 5 (g.coeff 0 * y ^ 2 + y * (g.coeff 0) ^ 4) = 0 := by
        intro y
        have h1 := congr_arg Units.val (hg ⟨QuotientGroup.mk (mkQ5 0 y 0 0), hmk_A3 y 0 0⟩)
        have hmem_conj : (QuotientGroup.mk g : Qbar)⁻¹ * QuotientGroup.mk (mkQ5 0 y 0 0) * QuotientGroup.mk g ∈ A3 := by
          have h := hA3_norm.conj_mem _ (hmk_A3 y 0 0) (QuotientGroup.mk g)⁻¹
          rwa [inv_inv] at h
        have hsub : (⟨(QuotientGroup.mk g : Qbar)⁻¹ * QuotientGroup.mk (mkQ5 0 y 0 0) * QuotientGroup.mk g,
            hmem_conj⟩ : A3) =
            ⟨QuotientGroup.mk (mkQ5 0 y (g.coeff 0 * y ^ 2 + y * (g.coeff 0) ^ 4) 0), hmk_A3 _ _ _⟩ :=
          Subtype.ext (hconj_y y)
        rw [hsub, hμ3_formula, hμ3_formula, add_zero, gf2_5_trSign_add] at h1
        have hs1 : gf2_5_trSign (g.coeff 0 * y ^ 2 + y * (g.coeff 0) ^ 4) = 1 :=
          mul_left_cancel₀ (gf2_5_trSign_ne_zero (b₃ * y)) (by simpa using h1)
        exact (gf2_5_trSign_eq_one_iff _).mp hs1
      have hlin : ∀ y : GF2 5, gf2Trace 5 (y * ((g.coeff 0) ^ 16 + (g.coeff 0) ^ 4)) = 0 := by
        intro y
        have h16 : gf2Trace 5 (g.coeff 0 * y ^ 2) = gf2Trace 5 (y * (g.coeff 0) ^ 16) := by
          rw [← gf2_5_trace_pow16 (g.coeff 0 * y ^ 2), mul_pow, ← pow_mul]; norm_num; rw [gf2_5_pow_32_eq, mul_comm]
        have h0 := htr_y y; rw [gf2Trace_add, h16, ← gf2Trace_add, ← mul_add] at h0; exact h0
      have hzero : (g.coeff 0) ^ 16 + (g.coeff 0) ^ 4 = 0 :=
        gf2_5_trace_nondeg fun y => by rw [mul_comm]; exact hlin y
      have hsq : ((g.coeff 0) ^ 4 + g.coeff 0) ^ 4 = 0 := by
        rw [show ((g.coeff 0) ^ 4 + g.coeff 0) ^ 4 = (((g.coeff 0) ^ 4 + g.coeff 0) ^ 2) ^ 2 by ring,
          gf2_add_sq, gf2_add_sq]; simpa [← pow_mul] using hzero
      have h41 : (g.coeff 0) ^ 4 + g.coeff 0 = 0 := eq_zero_of_pow_eq_zero hsq
      have hsq2 : ((g.coeff 0) ^ 2 + g.coeff 0) ^ 2 + ((g.coeff 0) ^ 2 + g.coeff 0) = 0 := by
        rw [gf2_add_sq]
        calc ((g.coeff 0) ^ 2) ^ 2 + (g.coeff 0) ^ 2 + ((g.coeff 0) ^ 2 + g.coeff 0)
            = ((g.coeff 0) ^ 4 + g.coeff 0) + ((g.coeff 0) ^ 2 + (g.coeff 0) ^ 2) := by ring
          _ = 0 := by rw [h41, gf2_add_self, add_zero]
      rcases (gf2_5_sq_add_self_ker ((g.coeff 0) ^ 2 + g.coeff 0)).mp hsq2 with h0 | h1
      · exact (gf2_5_sq_add_self_ker (g.coeff 0)).mp h0
      · exfalso
        have htr := congr_arg (gf2Trace 5) h1
        rw [gf2Trace_add, gf2_5_trace_sq, gf2_add_self, gf2_5_trace_one] at htr
        exact zero_ne_one htr
    · intro hg a
      rcases a with ⟨_, x, hx, rfl⟩
      have hx_eq : x = mkQ5 0 (x.coeff 1) (x.coeff 2) (x.coeff 3) := by
        have := skew5_eta x; rw [hx 0 (by decide)] at this; exact this
      have hfac : (QuotientGroup.mk x : Qbar) =
          QuotientGroup.mk (mkQ5 0 (x.coeff 1) 0 0) * QuotientGroup.mk (mkQ5 0 0 (x.coeff 2) (x.coeff 3)) := by
        change QuotientGroup.mk x = QuotientGroup.mk (mkQ5 0 (x.coeff 1) 0 0 * mkQ5 0 0 (x.coeff 2) (x.coeff 3))
        rw [mkQ5_mul]; simp [← hx_eq]
      have hcent_z : (QuotientGroup.mk g : Qbar)⁻¹ * QuotientGroup.mk (mkQ5 0 0 (x.coeff 2) (x.coeff 3)) *
          QuotientGroup.mk g = QuotientGroup.mk (mkQ5 0 0 (x.coeff 2) (x.coeff 3)) := by
        change QuotientGroup.mk (g⁻¹ * mkQ5 0 0 (x.coeff 2) (x.coeff 3) * g) = _
        rw [QuotientGroup.eq]
        have hc : ⁅g⁻¹, mkQ5 0 0 (x.coeff 2) (x.coeff 3)⁆ ∈ K4 :=
          skew_comm_mem_K (d := 5) (s := 1) (t := 3)
            (by rw [skewCongruenceSubgroup_one]; trivial) (mkQ5_mem_K3 (x.coeff 2) (x.coeff 3))
        have heq : (g⁻¹ * mkQ5 0 0 (x.coeff 2) (x.coeff 3) * g)⁻¹ * mkQ5 0 0 (x.coeff 2) (x.coeff 3) =
            (mkQ5 0 0 (x.coeff 2) (x.coeff 3))⁻¹ * ⁅g⁻¹, mkQ5 0 0 (x.coeff 2) (x.coeff 3)⁆⁻¹ *
              mkQ5 0 0 (x.coeff 2) (x.coeff 3) := by rw [commutatorElement_def]; group
        rw [heq]
        simpa using (skewCongruenceSubgroup_normal 5 4).conj_mem _ (K4.inv_mem hc) (mkQ5 0 0 (x.coeff 2) (x.coeff 3))⁻¹
      have htr0 : gf2Trace 5 (g.coeff 0 * (x.coeff 1) ^ 2 + x.coeff 1 * (g.coeff 0) ^ 4) = 0 := by
        rcases hg with h0 | h1
        · rw [h0]; simp [gf2Trace_zero]
        · rw [h1, one_mul, one_pow, mul_one, gf2Trace_add, gf2_5_trace_sq, gf2_add_self]
      have hconj_x : (QuotientGroup.mk g : Qbar)⁻¹ * QuotientGroup.mk x * QuotientGroup.mk g =
          QuotientGroup.mk (mkQ5 0 (x.coeff 1) (x.coeff 2 + (g.coeff 0 * (x.coeff 1) ^ 2 + x.coeff 1 * (g.coeff 0) ^ 4)) (x.coeff 3)) := by
        rw [hfac, show (QuotientGroup.mk g : Qbar)⁻¹ * (QuotientGroup.mk (mkQ5 0 (x.coeff 1) 0 0) *
            QuotientGroup.mk (mkQ5 0 0 (x.coeff 2) (x.coeff 3))) * QuotientGroup.mk g =
            ((QuotientGroup.mk g : Qbar)⁻¹ * QuotientGroup.mk (mkQ5 0 (x.coeff 1) 0 0) * QuotientGroup.mk g) *
            ((QuotientGroup.mk g : Qbar)⁻¹ * QuotientGroup.mk (mkQ5 0 0 (x.coeff 2) (x.coeff 3)) * QuotientGroup.mk g) by group,
          hcent_z]
        change QuotientGroup.mk (g⁻¹ * mkQ5 0 (x.coeff 1) 0 0 * g) * _ = _
        rw [hconj_y (x.coeff 1)]
        change QuotientGroup.mk (mkQ5 0 (x.coeff 1) (g.coeff 0 * (x.coeff 1) ^ 2 + x.coeff 1 * (g.coeff 0) ^ 4) 0 *
          mkQ5 0 0 (x.coeff 2) (x.coeff 3)) = _
        rw [mkQ5_mul]; simp [add_comm]
      apply Units.ext
      have hmem_x : (QuotientGroup.mk x : Qbar) ∈ A3 := ⟨x, hx, rfl⟩
      have hmem_cx : (QuotientGroup.mk g : Qbar)⁻¹ * QuotientGroup.mk x * QuotientGroup.mk g ∈ A3 := by
        have h := hA3_norm.conj_mem _ hmem_x (QuotientGroup.mk g)⁻¹
        rwa [inv_inv] at h
      have hsub1 : (⟨(QuotientGroup.mk g : Qbar)⁻¹ * QuotientGroup.mk x * QuotientGroup.mk g, hmem_cx⟩ : A3) =
          ⟨QuotientGroup.mk (mkQ5 0 (x.coeff 1) (x.coeff 2 + (g.coeff 0 * (x.coeff 1) ^ 2 + x.coeff 1 * (g.coeff 0) ^ 4)) (x.coeff 3)),
            hmk_A3 _ _ _⟩ := Subtype.ext hconj_x
      have hsub2 : (⟨QuotientGroup.mk x, hmem_x⟩ : A3) =
          ⟨QuotientGroup.mk (mkQ5 0 (x.coeff 1) (x.coeff 2) (x.coeff 3)), hmk_A3 _ _ _⟩ :=
        Subtype.ext (congr_arg QuotientGroup.mk hx_eq)
      change (μ₃ ⟨(QuotientGroup.mk g : Qbar)⁻¹ * QuotientGroup.mk x * QuotientGroup.mk g, hmem_cx⟩ : ℂ) =
        (μ₃ ⟨QuotientGroup.mk x, hmem_x⟩ : ℂ)
      rw [hsub1, hsub2, hμ3_formula, hμ3_formula]
      have harg : b₃ * x.coeff 1 + (x.coeff 2 + (g.coeff 0 * (x.coeff 1) ^ 2 + x.coeff 1 * (g.coeff 0) ^ 4)) =
          (b₃ * x.coeff 1 + x.coeff 2) + (g.coeff 0 * (x.coeff 1) ^ 2 + x.coeff 1 * (g.coeff 0) ^ 4) := by ring
      rw [harg, gf2_5_trSign_add, (gf2_5_trSign_eq_one_iff _).mpr htr0, mul_one]
  have hT3_norm : (inertiaSubgroup A3 μ₃).Normal := by rw [hinert3_eq]; exact hH3_norm
  obtain ⟨d₀, η₀, _, hη₀_irr, hm_eq, hη₀_A3, hη₀_mulA3, hρbar_out, hρbar_in⟩ :=
    clifford_normal_induced_char A3 ρbar hρbar_irr μ₃ hμ3_eig
  -- Index |Qbar : H3| = 16
  have hH3_index : H3.index = 16 := by
    let eQ : (SkewPowerGroup 5 ⧸ skew5SubgroupH) ≃ (Qbar ⧸ H3) :=
      { toFun := QuotientGroup.lift skew5SubgroupH
          ((QuotientGroup.mk' H3).comp (QuotientGroup.mk' K4))
          (fun g hg => (QuotientGroup.eq_one_iff _).mpr ((hH3_iff g).mpr hg))
        invFun := QuotientGroup.lift H3
          (QuotientGroup.lift K4 (QuotientGroup.mk' skew5SubgroupH)
            (fun x hx => (QuotientGroup.eq_one_iff _).mpr (Or.inl (hx 0 (by decide)))))
          (fun q hq => by
            rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
            exact (QuotientGroup.eq_one_iff _).mpr ((hH3_iff g).mp hq))
        left_inv := fun q => by rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩; rfl
        right_inv := fun q => by
          rcases QuotientGroup.mk_surjective q with ⟨q', rfl⟩
          rcases QuotientGroup.mk_surjective q' with ⟨g, rfl⟩; rfl }
    change Nat.card (Qbar ⧸ H3) = 16
    rw [← Nat.card_congr eQ]; exact skew5SubgroupH_index
  -- Pull η₀ back to skew5SubgroupH via mk' K4
  let mkH : skew5SubgroupH →* inertiaSubgroup A3 μ₃ :=
    { toFun := fun h => ⟨QuotientGroup.mk h.1, hinert3_eq.symm ▸ (hH3_iff h.1).mpr h.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  let η : Representation ℂ skew5SubgroupH (Fin d₀ → ℂ) := η₀.comp mkH
  have hη_A3 : ∀ (y z w : GF2 5) (hmem : mkQ5 0 y z w ∈ skew5SubgroupH),
      η ⟨mkQ5 0 y z w, hmem⟩ = gf2_5_trSign (b₃ * y + z) • 1 := by
    intro y z w hmem
    have h1 := hη₀_A3 ⟨QuotientGroup.mk (mkQ5 0 y z w), hmk_A3 y z w⟩
      (hinert3_eq.symm ▸ (hH3_iff _).mpr hmem)
    rw [hμ3_formula y z w (hmk_A3 y z w)] at h1
    exact h1
  have hη_mulA3 : ∀ (t : skew5SubgroupH) (y z w : GF2 5) (hmem : mkQ5 0 y z w ∈ skew5SubgroupH),
      η.character (t * ⟨mkQ5 0 y z w, hmem⟩) = gf2_5_trSign (b₃ * y + z) * η.character t := by
    intro t y z w hmem
    have h1 := hη₀_mulA3 (mkH t) ⟨QuotientGroup.mk (mkQ5 0 y z w), hmk_A3 y z w⟩
      (hinert3_eq.symm ▸ (hH3_iff _).mpr hmem)
    rw [hμ3_formula y z w (hmk_A3 y z w)] at h1
    exact h1
  -- Step 4: Every two elements of skew5SubgroupH commute under η, hence d₀ = 1 and m = 16!
  have hη_comm : ∀ h₁ h₂ : skew5SubgroupH, η h₁ * η h₂ = η h₂ * η h₁ := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    rw [← map_mul, ← map_mul]
    have hcomm_K2 : ⁅a, b⁆ ∈ skewCongruenceSubgroup 5 2 :=
      skew_comm_mem_K (d := 5) (s := 1) (t := 1) (by rw [skewCongruenceSubgroup_one]; trivial)
        (by rw [skewCongruenceSubgroup_one]; trivial)
    have ha_eq := skew5_eta a; have hb_eq := skew5_eta b
    have hcomm_c1 : ⁅a, b⁆.coeff 1 = 0 := by
      have h := skew_comm_coeff_eq (d := 5) (s := 1) (t := 1) (x := a) (y := b) le_rfl le_rfl
        (by rw [skewCongruenceSubgroup_one]; trivial) (by rw [skewCongruenceSubgroup_one]; trivial) 1 rfl
      rw [h]
      rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp [h1, h2, gf2_add_self]
    have hcomm_c2_tr : gf2Trace 5 (⁅a, b⁆.coeff 2) = 0 := by
      have hsp : a * b = ⁅a, b⁆ * (b * a) := by rw [commutatorElement_def]; group
      have hc_eq : ⁅a, b⁆ = mkQ5 0 0 (⁅a, b⁆.coeff 2) (⁅a, b⁆.coeff 3) := by
        have := skew5_eta ⁅a, b⁆; rw [hcomm_K2 0 (by decide), hcomm_c1] at this; exact this
      have hab2 : (a * b).coeff 2 = (⁅a, b⁆ * (b * a)).coeff 2 := congr_arg (fun g => g.coeff 2) hsp
      have hr2 : (⁅a, b⁆ * (b * a)).coeff 2 = ⁅a, b⁆.coeff 2 + (b * a).coeff 2 := by
        have hba_eq := skew5_eta (b * a)
        nth_rw 1 [hc_eq, hba_eq]
        rw [mkQ5_mul]; simp [mkQ5]
      rw [hr2] at hab2
      have hdiff : ⁅a, b⁆.coeff 2 = (a * b).coeff 2 + (b * a).coeff 2 := by
        have := congr_arg (· + (b * a).coeff 2) hab2.symm
        rwa [add_assoc, gf2_add_self, add_zero] at this
      set ax := a.coeff 0; set ay := a.coeff 1; set az := a.coeff 2; set aw := a.coeff 3
      set bx := b.coeff 0; set by_ := b.coeff 1; set bz := b.coeff 2; set bw := b.coeff 3
      have ha' : a = mkQ5 ax ay az aw := ha_eq
      have hb' : b = mkQ5 bx by_ bz bw := hb_eq
      rw [hdiff, ha', hb', mkQ5_mul, mkQ5_mul]
      change gf2Trace 5 ((az + bz + ax * by_ ^ 2 + ay * bx ^ 4) +
        (bz + az + bx * ay ^ 2 + by_ * ax ^ 4)) = 0
      have hsimp : (az + bz + ax * by_ ^ 2 + ay * bx ^ 4) +
          (bz + az + bx * ay ^ 2 + by_ * ax ^ 4) =
          (ax * by_ ^ 2 + by_ * ax ^ 4) + (bx * ay ^ 2 + ay * bx ^ 4) := by
        calc _ = (az + az) + (bz + bz) + ((ax * by_ ^ 2 + by_ * ax ^ 4) + (bx * ay ^ 2 + ay * bx ^ 4)) := by ring
          _ = _ := by rw [gf2_add_self, gf2_add_self, add_zero, zero_add]
      rw [hsimp, gf2Trace_add]
      have hterm0 : ∀ x y : GF2 5, (x = 0 ∨ x = 1) → gf2Trace 5 (x * y ^ 2 + y * x ^ 4) = 0 := by
        rintro x y (rfl | rfl)
        · simp [gf2Trace_zero]
        · rw [one_mul, one_pow, mul_one, gf2Trace_add, gf2_5_trace_sq, gf2_add_self]
      rw [hterm0 ax by_ ha, hterm0 bx ay hb, add_zero]
    have hsp : (⟨a, ha⟩ : skew5SubgroupH) * ⟨b, hb⟩ =
        ⟨mkQ5 0 0 (⁅a, b⁆.coeff 2) (⁅a, b⁆.coeff 3), Or.inl rfl⟩ * (⟨b, hb⟩ * ⟨a, ha⟩) := by
      apply Subtype.ext
      have hc_eq : ⁅a, b⁆ = mkQ5 0 0 (⁅a, b⁆.coeff 2) (⁅a, b⁆.coeff 3) := by
        have := skew5_eta ⁅a, b⁆; rw [hcomm_K2 0 (by decide), hcomm_c1] at this; exact this
      change a * b = mkQ5 0 0 (⁅a, b⁆.coeff 2) (⁅a, b⁆.coeff 3) * (b * a)
      rw [← hc_eq, commutatorElement_def]; group
    rw [hsp, map_mul, hη_A3 0 (⁅a, b⁆.coeff 2) (⁅a, b⁆.coeff 3) (Or.inl rfl), mul_zero, zero_add,
      (gf2_5_trSign_eq_one_iff _).mpr hcomm_c2_tr, one_smul, one_mul]
  -- Since η is irreducible on skew5SubgroupH (surjective onto inertiaSubgroup A3 μ₃) and its image commutes, d₀ = 1!
  have hη_irr : η.IsIrreducible := by
    have hsurj : Function.Surjective mkH := by
      rintro ⟨q, hq⟩
      rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
      have hgH : g ∈ skew5SubgroupH := (hH3_iff g).mp (hinert3_eq ▸ hq)
      exact ⟨⟨g, hgH⟩, Subtype.ext rfl⟩
    let oiso : Subrepresentation η ≃o Subrepresentation η₀ :=
      { toFun := fun W =>
          { toSubmodule := W.toSubmodule
            apply_mem_toSubmodule := fun t v hv => by
              obtain ⟨h, rfl⟩ := hsurj t
              exact W.apply_mem_toSubmodule h hv }
        invFun := fun W =>
          { toSubmodule := W.toSubmodule
            apply_mem_toSubmodule := fun h v hv => W.apply_mem_toSubmodule (mkH h) hv }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact oiso.isSimpleOrder_iff.mpr hη₀_irr
  have hd₀_pos : 0 < d₀ := by
    by_contra h0
    have h0' : d₀ = 0 := by omega
    have hsub : Subsingleton (Fin d₀ → ℂ) := by rw [h0']; infer_instance
    have hne : (⊥ : Subrepresentation η) ≠ ⊤ := hη_irr.bot_ne_top
    apply hne
    exact le_antisymm bot_le (fun v _ => by rw [Subsingleton.elim v 0]; exact Submodule.zero_mem _)
  have hd₀_eq : d₀ = 1 := by
    have hscal : ∀ h : skew5SubgroupH, ∃ c : ℂ, η h = c • 1 := by
      intro h
      have : η.IsIrreducible := hη_irr
      let f_int : Representation.IntertwiningMap η η :=
        { toLinearMap := η h
          isIntertwining' := fun h' => by
            apply LinearMap.ext; intro v
            change η h (η h' v) = η h' (η h v)
            rw [← Module.End.mul_apply, ← Module.End.mul_apply, hη_comm h h'] }
      obtain ⟨c, hc_map⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := η)).2 f_int
      refine ⟨c, ?_⟩
      have h1 := congr_arg Representation.IntertwiningMap.toLinearMap hc_map
      apply LinearMap.ext; intro v
      simpa [f_int, Algebra.algebraMap_eq_smul_one] using
        (congr_arg (fun l : (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ) => l v) h1).symm
    let e0 : Fin d₀ → ℂ := Pi.single ⟨0, hd₀_pos⟩ 1
    let L0 : Subrepresentation η :=
      { toSubmodule := Submodule.span ℂ {e0}
        apply_mem_toSubmodule := fun h v hv => by
          obtain ⟨c, hc⟩ := hscal h
          rw [hc]; exact Submodule.smul_mem _ c hv }
    rcases hη_irr.eq_bot_or_eq_top L0 with hbot | htop
    · exfalso
      have he0_mem : e0 ∈ L0.toSubmodule := Submodule.subset_span (Set.mem_singleton e0)
      rw [congr_arg Subrepresentation.toSubmodule hbot,
        show (⊥ : Subrepresentation η).toSubmodule = ⊥ from rfl, Submodule.mem_bot] at he0_mem
      have h10 := congr_fun he0_mem ⟨0, hd₀_pos⟩
      simp [e0] at h10
    · have hfin := congr_arg (fun S : Subrepresentation η => Module.finrank ℂ S.toSubmodule) htop
      rw [show (⊤ : Subrepresentation η).toSubmodule = ⊤ from rfl, finrank_top, Module.finrank_fin_fun] at hfin
      have hspan1 : Module.finrank ℂ (Submodule.span ℂ ({e0} : Set (Fin d₀ → ℂ))) = 1 :=
        finrank_span_singleton (fun h => by have := congr_fun h ⟨0, hd₀_pos⟩; simp [e0] at this)
      exact hfin.symm.trans hspan1
  have hm_16 : m = 16 := by rw [hm_eq, hinert3_eq, hH3_index, hd₀_eq, mul_one]
  -- Exact induced character formula for ρ' on SkewPowerGroup 5
  have hρ'_char_out : ∀ g : SkewPowerGroup 5, g ∉ skew5SubgroupH → ρ'.character g = 0 := by
    intro g hg
    change ρbar.character (QuotientGroup.mk g) = 0
    exact hρbar_out _ (by rw [hinert3_eq, hH3_iff]; exact hg)
  have hρ'_char_in : ∀ (g : SkewPowerGroup 5) (hg : g ∈ skew5SubgroupH),
      ρ'.character g = ∑ a : gf2_5_kerTr,
        η.character ⟨mkQ5 a.1 0 0 0 * g * (mkQ5 a.1 0 0 0)⁻¹,
          Subgroup.Normal.conj_mem inferInstance g hg (mkQ5 a.1 0 0 0)⟩ := by
    intro g hg
    have h1 := hρbar_in (QuotientGroup.mk g) (hinert3_eq.symm ▸ (hH3_iff g).mpr hg)
    change ρ'.character g = _ at h1
    rw [h1]
    let _ : Fintype (Qbar ⧸ inertiaSubgroup A3 μ₃) := Fintype.ofFinite _
    let _ : Fintype (SkewPowerGroup 5 ⧸ skew5SubgroupH) := Fintype.ofFinite _
    let eQ : (SkewPowerGroup 5 ⧸ skew5SubgroupH) ≃ (Qbar ⧸ inertiaSubgroup A3 μ₃) :=
      { toFun := QuotientGroup.lift skew5SubgroupH
          ((QuotientGroup.mk' (inertiaSubgroup A3 μ₃)).comp (QuotientGroup.mk' K4))
          (fun x hx => (QuotientGroup.eq_one_iff _).mpr (hinert3_eq.symm ▸ (hH3_iff x).mpr hx))
        invFun := QuotientGroup.lift (inertiaSubgroup A3 μ₃)
          (QuotientGroup.lift K4 (QuotientGroup.mk' skew5SubgroupH)
            (fun x hx => (QuotientGroup.eq_one_iff _).mpr (Or.inl (hx 0 (by decide)))))
          (fun q hq => by
            rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
            exact (QuotientGroup.eq_one_iff _).mpr ((hH3_iff x).mp (hinert3_eq ▸ hq)))
        left_inv := fun q => by rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩; rfl
        right_inv := fun q => by
          rcases QuotientGroup.mk_surjective q with ⟨q', rfl⟩
          rcases QuotientGroup.mk_surjective q' with ⟨x, rfl⟩; rfl }
    have hg_T3 : (QuotientGroup.mk g : Qbar) ∈ inertiaSubgroup A3 μ₃ := hinert3_eq.symm ▸ (hH3_iff g).mpr hg
    have hconj_T3 : ∀ q : Qbar ⧸ inertiaSubgroup A3 μ₃, q.out⁻¹ * QuotientGroup.mk g * q.out ∈ inertiaSubgroup A3 μ₃ := by
      intro q; have h := hT3_norm.conj_mem _ hg_T3 q.out⁻¹; rwa [inv_inv] at h
    have hsum_eq : (∑ q : Qbar ⧸ inertiaSubgroup A3 μ₃,
        η₀.character ⟨q.out⁻¹ * QuotientGroup.mk g * q.out, hconj_T3 q⟩) =
        ∑ q : SkewPowerGroup 5 ⧸ skew5SubgroupH,
          η.character ⟨q.out⁻¹ * g * q.out, by
            simpa using Subgroup.Normal.conj_mem inferInstance g hg q.out⁻¹⟩ := by
      refine (Fintype.sum_equiv eQ _ _ fun q => ?_).symm
      have heQ_mk : ∀ x : SkewPowerGroup 5,
          eQ (QuotientGroup.mk x) = QuotientGroup.mk (QuotientGroup.mk x : Qbar) := fun _ => rfl
      have hq_eq : (QuotientGroup.mk (eQ q).out : Qbar ⧸ inertiaSubgroup A3 μ₃) =
          QuotientGroup.mk (QuotientGroup.mk q.out : Qbar) := by
        rw [QuotientGroup.out_eq' (eQ q), ← heQ_mk q.out]
        exact congr_arg eQ (QuotientGroup.out_eq' q).symm
      rw [QuotientGroup.eq] at hq_eq
      let t : inertiaSubgroup A3 μ₃ := ⟨(eQ q).out⁻¹ * QuotientGroup.mk q.out, hq_eq⟩
      have hconj : (⟨(eQ q).out⁻¹ * QuotientGroup.mk g * (eQ q).out, hconj_T3 (eQ q)⟩ :
          inertiaSubgroup A3 μ₃) =
          t * mkH ⟨q.out⁻¹ * g * q.out, by simpa using Subgroup.Normal.conj_mem inferInstance g hg q.out⁻¹⟩ * t⁻¹ := by
        apply Subtype.ext
        change (eQ q).out⁻¹ * QuotientGroup.mk g * (eQ q).out =
          ((eQ q).out⁻¹ * QuotientGroup.mk q.out) *
          (QuotientGroup.mk (q.out⁻¹ * g * q.out)) *
          ((eQ q).out⁻¹ * QuotientGroup.mk q.out)⁻¹
        have hmk_conj : (QuotientGroup.mk (q.out⁻¹ * g * q.out) : Qbar) =
            (QuotientGroup.mk q.out : Qbar)⁻¹ * QuotientGroup.mk g * QuotientGroup.mk q.out := rfl
        rw [hmk_conj]; group
      change η₀.character (mkH ⟨q.out⁻¹ * g * q.out, _⟩) = _
      symm; rw [hconj]; exact rep_char_conj η₀ t _
    rw [hsum_eq, skew5_sum_quotH_eq η g hg]
  -- Step 5: Nonvanishing of ∑ u, ρ.character (skewAction 5 u g) across all 3 layers!
  refine ⟨hm_16, fun g => ?_⟩
  have hreindex : (∑ u : (GF2 5)ˣ, ρ.character (skewAction 5 u g)) =
      ∑ u : (GF2 5)ˣ, ρ'.character (skewAction 5 u g) := by
    refine (Fintype.sum_equiv (Equiv.mulLeft u₀) _ _ fun u => ?_).symm
    change ρ.character (skewAction 5 u₀ (skewAction 5 u g)) = ρ.character (skewAction 5 (u₀ * u) g)
    rw [map_mul, MulAut.mul_apply]
  rw [hreindex]
  by_cases hx0 : g.coeff 0 ≠ 0
  · -- Layer 1: x ≠ 0 -> unique u makes x = 1; quad1 gives ≠ 0!
    let u₁ : (GF2 5)ˣ := (Units.mk0 (g.coeff 0) hx0)⁻¹
    rw [Finset.sum_eq_single u₁]
    · set g₁ := skewAction 5 u₁ g
      have hg₁_x : g₁.coeff 0 = 1 := by
        change (u₁ : GF2 5) ^ (2 ^ (0 + 1) - 1) * g.coeff 0 = 1
        simp [u₁, inv_mul_cancel₀ hx0]
      set y₁ := g₁.coeff 1; set z₁ := g₁.coeff 2; set w₁ := g₁.coeff 3
      have hg₁_eq : g₁ = mkQ5 1 y₁ z₁ w₁ := by have := skew5_eta g₁; rw [hg₁_x] at this; exact this
      rw [hρ'_char_in g₁ (Or.inr hg₁_x)]
      have hη_x1_nz : η.character ⟨mkQ5 1 0 0 0, Or.inr rfl⟩ ≠ 0 := by
        have h1 : η.character (1 : skew5SubgroupH) = 1 := by
          rw [Representation.character, map_one, LinearMap.trace_one, Module.finrank_fin_fun, hd₀_eq, Nat.cast_one]
        exact (isIrrChar_linear_mul ⟨d₀, η, hη_irr, rfl⟩ h1).2 ⟨mkQ5 1 0 0 0, Or.inr rfl⟩
      let L₁ : gf2_5_kerTr →+ ZMod 2 :=
        { toFun := fun a => gf2TraceZ2 5 (by norm_num) (b₃ * (a.1 + a.1 ^ 2) + (a.1 * y₁ ^ 2 + y₁ * a.1 ^ 4))
          map_zero' := by simp
          map_add' := fun a b => by
            change gf2TraceZ2 5 (by norm_num) (b₃ * ((a.1 + b.1) + (a.1 + b.1) ^ 2) +
              ((a.1 + b.1) * y₁ ^ 2 + y₁ * (a.1 + b.1) ^ 4)) = _
            have h4 : (a.1 + b.1) ^ 4 = a.1 ^ 4 + b.1 ^ 4 := by
              rw [show (a.1 + b.1) ^ 4 = ((a.1 + b.1) ^ 2) ^ 2 by ring, gf2_add_sq, gf2_add_sq]; ring
            rw [gf2_add_sq, h4, ← map_add]; congr 1; ring }
      have hterm : ∀ a : gf2_5_kerTr,
          η.character ⟨mkQ5 a.1 0 0 0 * g₁ * (mkQ5 a.1 0 0 0)⁻¹,
            Subgroup.Normal.conj_mem inferInstance g₁ (Or.inr hg₁_x) (mkQ5 a.1 0 0 0)⟩ =
          (η.character ⟨mkQ5 1 0 0 0, Or.inr rfl⟩ * gf2_5_trSign (b₃ * y₁ + z₁ + y₁ ^ 2)) *
            (zmod2Sign (gf2TraceZ2 5 (by norm_num) (a.1 ^ 6 + a.1 ^ 5) + L₁ a) : ℂ) := by
        intro a
        have hconj := mkQ5_conj_x_1 a.1 y₁ z₁ w₁
        set c := mkQ5 a.1 0 0 0 * g₁ * (mkQ5 a.1 0 0 0)⁻¹
        have hc0 : c.coeff 0 = 1 := by simpa [c, hg₁_eq] using hconj.1
        have hc1 : c.coeff 1 = y₁ + a.1 + a.1 ^ 2 := by simpa [c, hg₁_eq] using hconj.2.1
        have hc2 : c.coeff 2 = z₁ + a.1 ^ 6 + a.1 ^ 5 + a.1 * y₁ ^ 2 + y₁ * a.1 ^ 4 := by
          simpa [c, hg₁_eq] using hconj.2.2
        -- Factor c = (1, 0, 0, 0) * (0, y', z' + y'^2, w')
        set y' := y₁ + a.1 + a.1 ^ 2
        set z' := z₁ + a.1 ^ 6 + a.1 ^ 5 + a.1 * y₁ ^ 2 + y₁ * a.1 ^ 4
        have hfac : (⟨c, Subgroup.Normal.conj_mem inferInstance g₁ (Or.inr hg₁_x) (mkQ5 a.1 0 0 0)⟩ : skew5SubgroupH) =
            ⟨mkQ5 1 0 0 0, Or.inr rfl⟩ * ⟨mkQ5 0 y' (z' + y' ^ 2) (c.coeff 3 + (z' + y' ^ 2) ^ 2), Or.inl rfl⟩ := by
          apply Subtype.ext
          change c = mkQ5 1 0 0 0 * mkQ5 0 y' (z' + y' ^ 2) (c.coeff 3 + (z' + y' ^ 2) ^ 2)
          rw [mkQ5_mul]
          ext i; fin_cases i
          · simp [mkQ5, hc0]
          · simp [mkQ5, hc1, y']
          · change c.coeff 2 = 0 + (z' + y' ^ 2) + 1 * y' ^ 2 + 0 * 0 ^ 4
            rw [hc2]
            calc z' = z' + (y' ^ 2 + y' ^ 2) := by rw [gf2_add_self, add_zero]
              _ = 0 + (z' + y' ^ 2) + 1 * y' ^ 2 + 0 * 0 ^ 4 := by ring
          · change c.coeff 3 = 0 + (c.coeff 3 + (z' + y' ^ 2) ^ 2) + 1 * (z' + y' ^ 2) ^ 2 + 0 * y' ^ 4 + 0 * 0 ^ 8
            calc c.coeff 3 = c.coeff 3 + ((z' + y' ^ 2) ^ 2 + (z' + y' ^ 2) ^ 2) := by rw [gf2_add_self, add_zero]
              _ = 0 + (c.coeff 3 + (z' + y' ^ 2) ^ 2) + 1 * (z' + y' ^ 2) ^ 2 + 0 * y' ^ 4 + 0 * 0 ^ 8 := by ring
        rw [hfac, hη_mulA3 ⟨mkQ5 1 0 0 0, Or.inr rfl⟩ y' (z' + y' ^ 2) (c.coeff 3 + (z' + y' ^ 2) ^ 2) (Or.inl rfl)]
        have hy'sq : y' ^ 2 = y₁ ^ 2 + a.1 ^ 2 + a.1 ^ 4 := by
          dsimp only [y']; rw [gf2_add_sq, gf2_add_sq]; ring
        have ha24 : gf2Trace 5 (a.1 ^ 2 + a.1 ^ 4) = 0 := by
          rw [gf2Trace_add, gf2_5_trace_pow4, gf2_5_trace_sq, gf2_add_self]
        have harg : b₃ * y' + (z' + y' ^ 2) =
            (b₃ * y₁ + z₁ + y₁ ^ 2) + ((a.1 ^ 6 + a.1 ^ 5) + (b₃ * (a.1 + a.1 ^ 2) + (a.1 * y₁ ^ 2 + y₁ * a.1 ^ 4))) +
            (a.1 ^ 2 + a.1 ^ 4) := by
          rw [hy'sq]; dsimp only [y', z']; ring
        rw [harg, gf2_5_trSign_add, (gf2_5_trSign_eq_one_iff _).mpr ha24, mul_one, gf2_5_trSign_add]
        have hsign2 : gf2_5_trSign ((a.1 ^ 6 + a.1 ^ 5) + (b₃ * (a.1 + a.1 ^ 2) + (a.1 * y₁ ^ 2 + y₁ * a.1 ^ 4))) =
            (zmod2Sign (gf2TraceZ2 5 (by norm_num) (a.1 ^ 6 + a.1 ^ 5) + L₁ a) : ℂ) := by
          change (zmod2Sign (gf2TraceZ2 5 (by norm_num) ((a.1 ^ 6 + a.1 ^ 5) + (b₃ * (a.1 + a.1 ^ 2) + (a.1 * y₁ ^ 2 + y₁ * a.1 ^ 4)))) : ℂ) = _
          rw [map_add]; rfl
        rw [hsign2]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      exact mul_ne_zero (mul_ne_zero hη_x1_nz (gf2_5_trSign_ne_zero _)) (gf2_5_quad1_sum_ne_zero L₁)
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
    · -- Layer 2: x = 0, y ≠ 0 -> unique u with u^3 * y = 1 survives!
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
        have hterm : ∀ a : gf2_5_kerTr,
            η.character ⟨mkQ5 a.1 0 0 0 * g₂ * (mkQ5 a.1 0 0 0)⁻¹,
              Subgroup.Normal.conj_mem inferInstance g₂ (Or.inl hg₂_x) (mkQ5 a.1 0 0 0)⟩ =
            gf2_5_trSign (b₃ + z₂) := by
          intro a
          have hconj := mkQ5_conj_x_0 a.1 1 z₂ w₂
          set w' := w₂ + a.1 * z₂ ^ 2 + 1 * a.1 ^ 12 + z₂ * a.1 ^ 8 + 1 ^ 2 * a.1 ^ 9
          have hsub : (⟨mkQ5 a.1 0 0 0 * g₂ * (mkQ5 a.1 0 0 0)⁻¹,
              Subgroup.Normal.conj_mem inferInstance g₂ (Or.inl hg₂_x) (mkQ5 a.1 0 0 0)⟩ : skew5SubgroupH) =
              ⟨mkQ5 0 1 (z₂ + a.1 + a.1 ^ 4) w', Or.inl rfl⟩ := by
            apply Subtype.ext
            change mkQ5 a.1 0 0 0 * g₂ * (mkQ5 a.1 0 0 0)⁻¹ = mkQ5 0 1 (z₂ + a.1 + a.1 ^ 4) w'
            rw [hg₂_eq, hconj]; congr 1; ring
          rw [hsub, Representation.character, hη_A3 1 (z₂ + a.1 + a.1 ^ 4) w' (Or.inl rfl),
            map_smul, LinearMap.trace_one, Module.finrank_fin_fun, hd₀_eq, Nat.cast_one, smul_eq_mul, mul_one]
          have htr0 : gf2Trace 5 (a.1 + a.1 ^ 4) = 0 := by
            rw [gf2Trace_add, gf2_5_trace_pow4, gf2_add_self]
          have harg : b₃ * 1 + (z₂ + a.1 + a.1 ^ 4) = (b₃ + z₂) + (a.1 + a.1 ^ 4) := by ring
          rw [harg, gf2_5_trSign_add, (gf2_5_trSign_eq_one_iff _).mpr htr0, mul_one]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, gf2_5_kerTr_card, nsmul_eq_mul]
        exact mul_ne_zero (by norm_num) (gf2_5_trSign_ne_zero _)
      · intro u _ hune
        set gu := skewAction 5 u g
        have hux : gu.coeff 0 = 0 := by change (u : GF2 5) ^ _ * g.coeff 0 = 0; rw [hx0, mul_zero]
        have huy0 : gu.coeff 1 ≠ 0 := by
          change (u : GF2 5) ^ (2 ^ 2 - 1) * g.coeff 1 ≠ 0
          exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero u)) hy0
        have huy1 : gu.coeff 1 ≠ 1 := by
          intro h1; apply hune
          apply (gf2_pow_mersenne_bijective (d := 5) (k := 2) (by decide) (by norm_num) (by norm_num)).1
          rw [hu₂]; apply Units.ext
          change (u : GF2 5) ^ (2 ^ 2 - 1) = (g.coeff 1)⁻¹
          exact mul_right_cancel₀ hy0 (h1.trans (inv_mul_cancel₀ hy0).symm)
        set yu := gu.coeff 1; set zu := gu.coeff 2; set wu := gu.coeff 3
        have hgu_eq : gu = mkQ5 0 yu zu wu := by have := skew5_eta gu; rw [hux] at this; exact this
        rw [hρ'_char_in gu (Or.inl hux)]
        have hterm : ∀ a : gf2_5_kerTr,
            η.character ⟨mkQ5 a.1 0 0 0 * gu * (mkQ5 a.1 0 0 0)⁻¹,
              Subgroup.Normal.conj_mem inferInstance gu (Or.inl hux) (mkQ5 a.1 0 0 0)⟩ =
            gf2_5_trSign (b₃ * yu + zu) * gf2_5_trSign (a.1 * (yu ^ 2 + yu ^ 8)) := by
          intro a
          have hconj := mkQ5_conj_x_0 a.1 yu zu wu
          set w' := wu + a.1 * zu ^ 2 + yu * a.1 ^ 12 + zu * a.1 ^ 8 + yu ^ 2 * a.1 ^ 9
          have hsub : (⟨mkQ5 a.1 0 0 0 * gu * (mkQ5 a.1 0 0 0)⁻¹,
              Subgroup.Normal.conj_mem inferInstance gu (Or.inl hux) (mkQ5 a.1 0 0 0)⟩ : skew5SubgroupH) =
              ⟨mkQ5 0 yu (zu + a.1 * yu ^ 2 + yu * a.1 ^ 4) w', Or.inl rfl⟩ := by
            apply Subtype.ext
            change mkQ5 a.1 0 0 0 * gu * (mkQ5 a.1 0 0 0)⁻¹ = mkQ5 0 yu (zu + a.1 * yu ^ 2 + yu * a.1 ^ 4) w'
            rw [hgu_eq, hconj]
          rw [hsub, Representation.character, hη_A3 yu (zu + a.1 * yu ^ 2 + yu * a.1 ^ 4) w' (Or.inl rfl),
            map_smul, LinearMap.trace_one, Module.finrank_fin_fun, hd₀_eq, Nat.cast_one, smul_eq_mul, mul_one]
          have harg : b₃ * yu + (zu + a.1 * yu ^ 2 + yu * a.1 ^ 4) =
              (b₃ * yu + zu) + (a.1 * yu ^ 2 + yu * a.1 ^ 4) := by ring
          have htr_y : gf2Trace 5 (a.1 * yu ^ 2 + yu * a.1 ^ 4) = gf2Trace 5 (a.1 * (yu ^ 2 + yu ^ 8)) := by
            have h8 : gf2Trace 5 (yu * a.1 ^ 4) = gf2Trace 5 (a.1 * yu ^ 8) := by
              rw [← gf2_5_trace_pow8 (yu * a.1 ^ 4), mul_pow, ← pow_mul]; norm_num; rw [gf2_5_pow_32_eq, mul_comm]
            rw [gf2Trace_add, h8, ← gf2Trace_add, ← mul_add]
          have hs_eq : gf2_5_trSign (a.1 * yu ^ 2 + yu * a.1 ^ 4) = gf2_5_trSign (a.1 * (yu ^ 2 + yu ^ 8)) := by
            change (zmod2Sign (if gf2Trace 5 (a.1 * yu ^ 2 + yu * a.1 ^ 4) = 0 then 0 else 1) : ℂ) =
              (zmod2Sign (if gf2Trace 5 (a.1 * (yu ^ 2 + yu ^ 8)) = 0 then 0 else 1) : ℂ)
            rw [htr_y]
          rw [harg, gf2_5_trSign_add, hs_eq]
        simp_rw [hterm, ← Finset.mul_sum]
        have hcy_ne : yu ^ 2 + yu ^ 8 ≠ 0 := by
          intro h0
          have hsq : ((yu ^ 2 + yu) ^ 2 + (yu ^ 2 + yu)) ^ 2 = 0 := by
            rw [gf2_add_sq, gf2_add_sq, gf2_add_sq]
            calc ((yu ^ 2) ^ 2) ^ 2 + (yu ^ 2) ^ 2 + ((yu ^ 2) ^ 2 + yu ^ 2)
                = (yu ^ 2 + yu ^ 8) + (yu ^ 4 + yu ^ 4) := by ring
              _ = 0 := by rw [h0, gf2_add_self, add_zero]
          have h41 : (yu ^ 2 + yu) ^ 2 + (yu ^ 2 + yu) = 0 := eq_zero_of_pow_eq_zero hsq
          rcases (gf2_5_sq_add_self_ker (yu ^ 2 + yu)).mp h41 with h | h
          · rcases (gf2_5_sq_add_self_ker yu).mp h with h | h <;> contradiction
          · have htr := congr_arg (gf2Trace 5) h
            rw [gf2Trace_add, gf2_5_trace_sq, gf2_add_self, gf2_5_trace_one] at htr
            exact zero_ne_one htr
        have hcy_tr : gf2Trace 5 (yu ^ 2 + yu ^ 8) = 0 := by
          rw [gf2Trace_add, gf2_5_trace_pow8, gf2_5_trace_sq, gf2_add_self]
        rw [gf2_5_trSign_sum_kerTr_eq_zero hcy_ne hcy_tr, mul_zero]
      · intro h; exact absurd (Finset.mem_univ u₂) h
    · push Not at hy0
      -- Layer 3: g ∈ K_3, odd sum of 31 terms each ±16!
      have hg_K3 : ∀ u : (GF2 5)ˣ, skewAction 5 u g = mkQ5 0 0 ((skewAction 5 u g).coeff 2) ((skewAction 5 u g).coeff 3) := by
        intro u; ext i; fin_cases i
        · change (u : GF2 5) ^ _ * g.coeff 0 = 0; rw [hx0, mul_zero]
        · change (u : GF2 5) ^ _ * g.coeff 1 = 0; rw [hy0, mul_zero]
        · rfl
        · rfl
      have hterm : ∀ u : (GF2 5)ˣ, ρ'.character (skewAction 5 u g) =
          gf2_5_trSign ((skewAction 5 u g).coeff 2) * (16 : ℂ) := by
        intro u
        nth_rw 1 [hg_K3 u]
        rw [Representation.character, hρ'_K3, map_smul, LinearMap.trace_one,
          Module.finrank_fin_fun, hm_16, smul_eq_mul]; norm_num
      simp_rw [hterm, ← Finset.sum_mul]
      refine mul_ne_zero ?_ (by norm_num)
      apply sum_pm_one_odd_ne_zero
      · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, gf2_units_card (d := 5) (by norm_num)]
        exact ⟨15, by norm_num⟩
      · intro u _; exact gf2_5_trSign_pm _


end MoretoZeros.Proofs
