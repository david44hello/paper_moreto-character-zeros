module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Proofs.FrontierSkewD5Core
public import MoretoZeros.Proofs.FrontierSkewD5L4
public import MoretoZeros.Proofs.FrontierSkewD5L3
public import MoretoZeros.Proofs.Part2aSuzuki
public import MoretoZeros.Proofs.CharacterCore
public import Mathlib.Tactic

@[expose] public section

namespace MoretoZeros.Proofs

open MoretoZeros
open scoped commutatorElement

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma mkQ5_mem_K4 (w : GF2 5) : mkQ5 0 0 0 w ∈ skewCongruenceSubgroup 5 4 := by
  intro i hi
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact absurd hi (by decide)

/-! ### Part 5: Master Theorem `C07` (`thm_1_3bi_d5_benchmark_proved`) -/

/-- Projection `SkewFrobeniusGroup 5 →* Part2aGroup 5 0` killing `inl(K_3)`. -/
noncomputable def skew5ToPart2a : SkewFrobeniusGroup 5 →* Part2aGroup 5 0 where
  toFun g := ⟨(⟨g.left.coeff 0, g.left.coeff 1⟩, 1), g.right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · apply Prod.ext
      · ext <;> rfl
      · rfl
    · rfl
  map_mul' g₁ g₂ := by
    apply SemidirectProduct.ext
    · apply Prod.ext
      · ext
        · have h1 := skew5_eta g₁.left
          have h2 := skew5_eta (skewAction 5 g₁.right g₂.left)
          change (g₁.left * skewAction 5 g₁.right g₂.left).coeff 0 =
            g₁.left.coeff 0 + (g₁.right : GF2 5) * g₂.left.coeff 0
          nth_rw 1 [h1, h2]
          rw [mkQ5_mul]
          change g₁.left.coeff 0 + (g₁.right : GF2 5) ^ (2 ^ (0 + 1) - 1) * g₂.left.coeff 0 = _
          simp
        · have h1 := skew5_eta g₁.left
          have h2 := skew5_eta (skewAction 5 g₁.right g₂.left)
          change (g₁.left * skewAction 5 g₁.right g₂.left).coeff 1 =
            g₁.left.coeff 1 + (g₁.right : GF2 5) ^ 3 * g₂.left.coeff 1 +
              g₁.left.coeff 0 * ((g₁.right : GF2 5) * g₂.left.coeff 0) ^ 2
          nth_rw 1 [h1, h2]
          rw [mkQ5_mul]
          change g₁.left.coeff 1 + (g₁.right : GF2 5) ^ (2 ^ (1 + 1) - 1) * g₂.left.coeff 1 +
            g₁.left.coeff 0 * ((g₁.right : GF2 5) ^ (2 ^ (0 + 1) - 1) * g₂.left.coeff 0) ^ 2 = _
          norm_num
      · exact Subsingleton.elim _ _
    · rfl

lemma skew5ToPart2a_surjective : Function.Surjective skew5ToPart2a := by
  rintro ⟨⟨⟨x, y⟩, v⟩, u⟩
  refine ⟨⟨mkQ5 x y 0 0, u⟩, ?_⟩
  apply SemidirectProduct.ext
  · apply Prod.ext
    · ext <;> rfl
    · exact Subsingleton.elim _ _
  · rfl

/-- Proof of Theorem 1.3(b)(i) (`C07`, completely unconditional):
`G = SkewFrobeniusGroup 5 = ℱ_4(𝔽_{32}) ⋊ C_{31}` has order `31 · 2^{20}`, Fitting subgroup
`F(G) = ℱ_4(𝔽_{32})` of nilpotency class `4`, derived length `3`, `maxCharDeg F(G) = 64`,
exact `maxCharZeros G = 30`, and every nonlinear irreducible character of `G` is zero-free on `F(G)`. -/
theorem thm_1_3bi_d5_benchmark_proved :
    Nat.card (SkewFrobeniusGroup 5) = 31 * 2 ^ 20 ∧
    fittingSubgroup (SkewFrobeniusGroup 5) = MonoidHom.range (SemidirectProduct.inl) ∧
    Group.nilpotencyClass (fittingSubgroup (SkewFrobeniusGroup 5)) = 4 ∧
    derivedLength (fittingSubgroup (SkewFrobeniusGroup 5)) = 3 ∧
    maxCharDeg (fittingSubgroup (SkewFrobeniusGroup 5)) = 64 ∧
    maxCharZeros (SkewFrobeniusGroup 5) = 30 ∧
    ∀ χ : SkewFrobeniusGroup 5 → ℂ, IsIrrChar χ → χ 1 ≠ 1 →
      ∀ x : SkewPowerGroup 5, χ (SemidirectProduct.inl x) ≠ 0 := by
  classical
  obtain ⟨hfpf, hcard_gen, hfit, hdl_Q, _, _⟩ :=
    thm_1_3bii_derived_length_proved 5 (by decide) (by norm_num)
  have hcard : Nat.card (SkewFrobeniusGroup 5) = 31 * 2 ^ 20 := by
    rw [hcard_gen]; norm_num
  -- Isomorphism fittingSubgroup (SkewFrobeniusGroup 5) ≃* SkewPowerGroup 5
  let eF : fittingSubgroup (SkewFrobeniusGroup 5) ≃* SkewPowerGroup 5 :=
    { toFun := fun x => x.1.left
      invFun := fun q => ⟨SemidirectProduct.inl q, hfit.symm ▸ ⟨q, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        have hx' := hx; rw [hfit] at hx'; rcases hx' with ⟨q, rfl⟩
        apply Subtype.ext; rfl
      right_inv := fun _ => rfl
      map_mul' := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
        rw [hfit] at hx hy; rcases hx with ⟨qx, rfl⟩; rcases hy with ⟨qy, rfl⟩
        change (SemidirectProduct.inl qx * SemidirectProduct.inl qy).left = qx * qy
        rw [← map_mul]; rfl }
  have hnil_F : Group.nilpotencyClass (fittingSubgroup (SkewFrobeniusGroup 5)) = 4 := by
    have hnilQ : Group.IsNilpotent (SkewPowerGroup 5) :=
      (skewPowerGroup_isPGroup (d := 5) (by norm_num)).isNilpotent
    have hnilF : Group.IsNilpotent (fittingSubgroup (SkewFrobeniusGroup 5)) :=
      Group.nilpotent_of_mulEquiv eF.symm
    have heq_lcs : ∀ n : ℕ, (Subgroup.lowerCentralSeries (⊤ : Subgroup (fittingSubgroup (SkewFrobeniusGroup 5))) n).map eF.toMonoidHom =
        Subgroup.lowerCentralSeries (⊤ : Subgroup (SkewPowerGroup 5)) n := by
      intro n
      induction n with
      | zero =>
        change (⊤ : Subgroup (fittingSubgroup (SkewFrobeniusGroup 5))).map eF.toMonoidHom = ⊤
        ext y; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
        exact ⟨eF.symm y, eF.apply_symm_apply y⟩
      | succ n ih =>
        have htop : (⊤ : Subgroup (fittingSubgroup (SkewFrobeniusGroup 5))).map eF.toMonoidHom = ⊤ := by
          ext y; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
          exact ⟨eF.symm y, eF.apply_symm_apply y⟩
        change Subgroup.map eF.toMonoidHom
          ⁅Subgroup.lowerCentralSeries (⊤ : Subgroup (fittingSubgroup (SkewFrobeniusGroup 5))) n, ⊤⁆ =
          ⁅Subgroup.lowerCentralSeries (⊤ : Subgroup (SkewPowerGroup 5)) n, ⊤⁆
        rw [Subgroup.map_commutator, ih, htop]
    have hnil_iff : ∀ n : ℕ, Subgroup.lowerCentralSeries (⊤ : Subgroup (fittingSubgroup (SkewFrobeniusGroup 5))) n = ⊥ ↔
        Subgroup.lowerCentralSeries (⊤ : Subgroup (SkewPowerGroup 5)) n = ⊥ := by
      intro n
      rw [← heq_lcs n]
      constructor
      · intro h; rw [h, Subgroup.map_bot]
      · intro h; rw [eq_bot_iff]; intro x hx
        have : eF x ∈ (⊥ : Subgroup (SkewPowerGroup 5)) := h ▸ ⟨x, hx, rfl⟩
        rw [Subgroup.mem_bot] at this ⊢
        exact eF.injective (this.trans (map_one eF).symm)
    have h4 : Subgroup.lowerCentralSeries (⊤ : Subgroup (fittingSubgroup (SkewFrobeniusGroup 5))) 4 = ⊥ := by
      rw [hnil_iff]
      exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (le_of_eq skew5_nilpotencyClass)
    have h3 : Subgroup.lowerCentralSeries (⊤ : Subgroup (fittingSubgroup (SkewFrobeniusGroup 5))) 3 ≠ ⊥ := by
      intro h3'
      rw [hnil_iff] at h3'
      have hle3 : Group.nilpotencyClass (SkewPowerGroup 5) ≤ 3 :=
        Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp h3'
      rw [skew5_nilpotencyClass] at hle3; omega
    apply le_antisymm (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp h4)
    by_contra hlt; push Not at hlt
    exact h3 (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega))
  have hdl_F : derivedLength (fittingSubgroup (SkewFrobeniusGroup 5)) = 3 := by
    rw [derivedLength_mulEquiv eF, hdl_Q]; decide
  -- maxCharDeg (SkewPowerGroup 5) = 64 -> maxCharDeg (fittingSubgroup (SkewFrobeniusGroup 5)) = 64
  have hmaxDeg_Q : maxCharDeg (SkewPowerGroup 5) = 64 := by
    have hle : ∀ (d : ℕ) (ρ : Representation ℂ (SkewPowerGroup 5) (Fin d → ℂ)),
        ρ.IsIrreducible → d ≤ 64 := by
      intro d ρ hρ
      by_cases h4 : ∃ w ∈ skewCongruenceSubgroup 5 4, ρ.character w ≠ ρ.character 1
      · exact (skew5_level4_deg_and_sum_ne_zero ρ hρ h4).1.le
      · push Not at h4
        by_cases h3 : ∃ z ∈ skewCongruenceSubgroup 5 3, ρ.character z ≠ ρ.character 1
        · have := (skew5_level3_deg_and_sum_ne_zero ρ hρ h4 h3).1; omega
        · push Not at h3
          -- K_3 ≤ ker ρ: descend ρ to Q / K_3 where K_2 / K_3 is abelian of index 32 -> d ≤ 32 ≤ 64!
          have hρ_K3 : ∀ x ∈ skewCongruenceSubgroup 5 3, ρ x = 1 :=
            fun x hx => rep_eq_one_of_character_eq_one ρ x (h3 x hx)
          let Q3 := SkewPowerGroup 5 ⧸ skewCongruenceSubgroup 5 3
          let ρ3 : Representation ℂ Q3 (Fin d → ℂ) :=
            QuotientGroup.lift (skewCongruenceSubgroup 5 3) ρ hρ_K3
          have hρ3_irr : ρ3.IsIrreducible := by
            let oiso : Subrepresentation ρ3 ≃o Subrepresentation ρ :=
              { toFun := fun W =>
                  { toSubmodule := W.toSubmodule
                    apply_mem_toSubmodule := fun g v hv => W.apply_mem_toSubmodule (QuotientGroup.mk g) hv }
                invFun := fun W =>
                  { toSubmodule := W.toSubmodule
                    apply_mem_toSubmodule := fun q v hv => by
                      rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩; exact W.apply_mem_toSubmodule g hv }
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := Iff.rfl }
            exact oiso.isSimpleOrder_iff.mpr hρ
          let A2 : Subgroup Q3 := (skewCongruenceSubgroup 5 2).map (QuotientGroup.mk' _)
          have hA2_comm : IsMulCommutative A2 := by
            refine ⟨⟨fun a b => ?_⟩⟩
            rcases a with ⟨_, x, hx, rfl⟩; rcases b with ⟨_, y, hy, rfl⟩
            apply Subtype.ext
            change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
            rw [QuotientGroup.eq]
            have hrel : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by rw [commutatorElement_def]; group
            rw [hrel]
            exact skewCongruenceSubgroup_antitone (by norm_num : 3 ≤ 2 + 2)
              (skew_comm_mem_K ((skewCongruenceSubgroup 5 2).inv_mem hy) ((skewCongruenceSubgroup 5 2).inv_mem hx))
          have hA2_idx : A2.index = 32 := by
            let fA2 : (Q3 ⧸ A2) →* Multiplicative (GF2 5) :=
              QuotientGroup.lift A2
                (QuotientGroup.lift (skewCongruenceSubgroup 5 3)
                  { toFun := fun g => Multiplicative.ofAdd (g.coeff 0)
                    map_one' := rfl
                    map_mul' := fun x y => by
                      change Multiplicative.ofAdd ((x * y).coeff 0) =
                        Multiplicative.ofAdd (x.coeff 0 + y.coeff 0)
                      congr 1
                      exact skew_mul_coeff_lt_add (by rw [skewCongruenceSubgroup_one]; trivial)
                        (by rw [skewCongruenceSubgroup_one]; trivial) 0 (by decide) }
                  (fun x hx => by
                    rw [MonoidHom.mem_ker]
                    change Multiplicative.ofAdd (x.coeff 0) = Multiplicative.ofAdd 0
                    rw [hx 0 (by decide)]))
                (fun q hq => by
                  rcases hq with ⟨x, hx, rfl⟩
                  rw [MonoidHom.mem_ker]
                  change Multiplicative.ofAdd (x.coeff 0) = Multiplicative.ofAdd 0
                  rw [hx 0 (by decide)])
            let eA2 : (Q3 ⧸ A2) ≃ GF2 5 :=
              { toFun := fun q => Multiplicative.toAdd (fA2 q)
                invFun := fun a => QuotientGroup.mk (QuotientGroup.mk (mkQ5 a 0 0 0) : Q3)
                left_inv := fun q => by
                  rcases QuotientGroup.mk_surjective q with ⟨q', rfl⟩
                  rcases QuotientGroup.mk_surjective q' with ⟨g, rfl⟩
                  change QuotientGroup.mk (QuotientGroup.mk (mkQ5 (g.coeff 0) 0 0 0) : Q3) =
                    QuotientGroup.mk (QuotientGroup.mk g : Q3)
                  rw [QuotientGroup.eq]
                  refine ⟨(mkQ5 (g.coeff 0) 0 0 0)⁻¹ * g, ?_, rfl⟩
                  intro m hm
                  have hm0 : m = 0 := by
                    fin_cases m
                    · rfl
                    · exact absurd hm (by decide)
                    · exact absurd hm (by decide)
                    · exact absurd hm (by decide)
                  rw [hm0]
                  have hmul := skew_mul_coeff_lt_add (d := 5) (s := 1) (t := 1)
                    (x := (mkQ5 (g.coeff 0) 0 0 0)⁻¹) (y := g)
                    (by rw [skewCongruenceSubgroup_one]; trivial) (by rw [skewCongruenceSubgroup_one]; trivial) 0 (by decide)
                  rw [hmul, mkQ5_inv_x]; change g.coeff 0 + g.coeff 0 = 0; exact gf2_add_self _
                right_inv := fun a => rfl }
            change Nat.card (Q3 ⧸ A2) = 32
            rw [Nat.card_congr eA2, Nat.card_eq_fintype_card, gf2_fintype_card (d := 5) (by norm_num)]
            norm_num
          have hbd := le_trans (le_maxCharDeg_of_isIrr ρ3 hρ3_irr) (@maxCharDeg_le_index_of_comm _ _ _ A2 hA2_comm)
          rw [hA2_idx] at hbd; omega
    -- Existence of a Level-4 irreducible representation of SkewPowerGroup 5 via exists_irr_lying_over!
    let K4 := skewCongruenceSubgroup 5 4
    let lam4 : K4 →* ℂˣ :=
      { toFun := fun w => Units.mk0 (gf2_5_trSign (w.1.coeff 3)) (gf2_5_trSign_ne_zero _)
        map_one' := Units.ext gf2_5_trSign_zero
        map_mul' := fun x y => Units.ext (by
          change gf2_5_trSign ((x.1 * y.1).coeff 3) = gf2_5_trSign (x.1.coeff 3) * gf2_5_trSign (y.1.coeff 3)
          rw [skew_mul_coeff_lt_add x.2 y.2 3 (by decide), gf2_5_trSign_add]) }
    let ρ4_1 : Representation ℂ K4 (Fin 1 → ℂ) :=
      { toFun := fun w => (lam4 w : ℂ) • 1
        map_one' := by simp
        map_mul' := fun x y => by rw [map_mul, Units.val_mul, smul_mul_smul_comm, mul_one] }
    have hρ4_1_irr : ρ4_1.IsIrreducible := by
      have hlin := isIrrChar_of_mulHom lam4
      rcases hlin with ⟨d', σ', hσ'_irr, hσ'_ch⟩
      have hd'1 : d' = 1 := by
        have h1 := congr_fun hσ'_ch 1
        rw [map_one, Units.val_one, Representation.character, map_one, LinearMap.trace_one,
          Module.finrank_fin_fun] at h1
        exact_mod_cast h1.symm
      subst hd'1
      have heq_rep : σ' = ρ4_1 := by
        ext w i j
        fin_cases i; fin_cases j
        have hw := congr_fun hσ'_ch w
        rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 1)),
          Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, LinearMap.toMatrix_apply] at hw
        simpa [ρ4_1, Pi.basisFun_apply, Pi.basisFun_repr] using hw.symm
      rwa [← heq_rep]
    obtain ⟨d4, ρ4, hρ4_irr, hΦ4, hΦ4_ne⟩ := exists_irr_lying_over K4 ρ4_1 hρ4_1_irr
    have hρ4_nt4 : ∃ w ∈ skewCongruenceSubgroup 5 4, ρ4.character w ≠ ρ4.character 1 := by
      refine ⟨mkQ5 0 0 0 1, mkQ5_mem_K4 1, ?_⟩
      -- Φ4 is a nonzero K4-intertwining map ρ4|_{K4} → ρ4_1, so ρ4 (0,0,0,1) ≠ 1!
      have hex_v : ∃ v : Fin d4 → ℂ, hΦ4.toLinearMap v ≠ 0 := by
        by_contra hall; push Not at hall
        apply hΦ4_ne; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; exact hall
      obtain ⟨v, hv⟩ := hex_v
      have hw4 : mkQ5 0 0 0 1 ∈ K4 := mkQ5_mem_K4 1
      have hint := LinearMap.congr_fun (hΦ4.isIntertwining' ⟨mkQ5 0 0 0 1, hw4⟩) v
      have htr1 : gf2_5_trSign 1 = -1 := by
        rcases gf2_5_trSign_pm 1 with h | h
        · exfalso; have := (gf2_5_trSign_eq_one_iff 1).mp h; rw [gf2_5_trace_one] at this; exact one_ne_zero this
        · exact h
      change hΦ4.toLinearMap (ρ4 (mkQ5 0 0 0 1) v) =
        ((lam4 ⟨mkQ5 0 0 0 1, hw4⟩ : ℂ) • (1 : Module.End ℂ (Fin 1 → ℂ))) (hΦ4.toLinearMap v) at hint
      have hlam1 : (lam4 ⟨mkQ5 0 0 0 1, hw4⟩ : ℂ) = -1 := by
        simpa [lam4, mkQ5] using htr1
      rw [hlam1, LinearMap.smul_apply, Module.End.one_apply, neg_one_smul] at hint
      intro hch1
      have hρ1 := rep_eq_one_of_character_eq_one ρ4 (mkQ5 0 0 0 1) hch1
      rw [hρ1, Module.End.one_apply] at hint
      have h2 : (2 : ℂ) • hΦ4.toLinearMap v = 0 := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
        nth_rw 1 [hint]; exact neg_add_cancel _
      exact hv ((smul_eq_zero.mp h2).resolve_left (by norm_num))
    have hd4_64 : d4 = 64 := (skew5_level4_deg_and_sum_ne_zero ρ4 hρ4_irr hρ4_nt4).1
    subst hd4_64
    rw [maxCharDeg]
    apply le_antisymm
    · refine csSup_le ⟨64, ρ4, hρ4_irr⟩ ?_
      rintro d ⟨ρ, hρ⟩; exact hle d ρ hρ
    · refine le_csSup ⟨64, fun d ⟨ρ, hρ⟩ => hle d ρ hρ⟩ ?_
      exact ⟨ρ4, hρ4_irr⟩
  have hmaxDeg_F : maxCharDeg (fittingSubgroup (SkewFrobeniusGroup 5)) = 64 := by
    have hset : {d : ℕ | ∃ ρ : Representation ℂ (fittingSubgroup (SkewFrobeniusGroup 5)) (Fin d → ℂ), ρ.IsIrreducible} =
        {d : ℕ | ∃ ρ : Representation ℂ (SkewPowerGroup 5) (Fin d → ℂ), ρ.IsIrreducible} := by
      ext d; constructor
      · rintro ⟨ρ, hρ⟩
        refine ⟨ρ.comp eF.symm.toMonoidHom, ?_⟩
        let oiso : Subrepresentation (ρ.comp eF.symm.toMonoidHom) ≃o Subrepresentation ρ :=
          { toFun := fun W =>
              { toSubmodule := W.toSubmodule
                apply_mem_toSubmodule := fun g v hv => by simpa using W.apply_mem_toSubmodule (eF g) hv }
            invFun := fun W =>
              { toSubmodule := W.toSubmodule
                apply_mem_toSubmodule := fun g v hv => W.apply_mem_toSubmodule (eF.symm g) hv }
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        exact oiso.isSimpleOrder_iff.mpr hρ
      · rintro ⟨ρ, hρ⟩
        refine ⟨ρ.comp eF.toMonoidHom, ?_⟩
        let oiso : Subrepresentation (ρ.comp eF.toMonoidHom) ≃o Subrepresentation ρ :=
          { toFun := fun W =>
              { toSubmodule := W.toSubmodule
                apply_mem_toSubmodule := fun g v hv => by simpa using W.apply_mem_toSubmodule (eF.symm g) hv }
            invFun := fun W =>
              { toSubmodule := W.toSubmodule
                apply_mem_toSubmodule := fun g v hv => W.apply_mem_toSubmodule (eF g) hv }
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        exact oiso.isSimpleOrder_iff.mpr hρ
    rw [maxCharDeg, hset, ← maxCharDeg, hmaxDeg_Q]
  -- Nonvanishing of every nonlinear χ ∈ Irr(SkewFrobeniusGroup 5) on inl(Q)!
  have hnonvan : ∀ χ : SkewFrobeniusGroup 5 → ℂ, IsIrrChar χ → χ 1 ≠ 1 →
      ∀ x : SkewPowerGroup 5, χ (SemidirectProduct.inl x) ≠ 0 := by
    intro χ hχ hnonlin g
    rcases clifford_semidirectProduct (skewAction 5) hχ with ⟨h1, _⟩ |
      ⟨_, _, θ, e, O, hθ, hθ_nt, he, hO, hsum, _⟩
    · exact absurd h1 hnonlin
    · rcases hθ with ⟨m, ρ, hρ_irr, rfl⟩
      by_cases h4 : ∃ w ∈ skewCongruenceSubgroup 5 4, ρ.character w ≠ ρ.character 1
      · -- Level 4: O has full size 31 (distinct central characters on K_4!) and sum ≠ 0
        have hstab : ∀ u₁ u₂ : (GF2 5)ˣ,
            (fun q => ρ.character (skewAction 5 u₁ q)) = (fun q => ρ.character (skewAction 5 u₂ q)) → u₁ = u₂ := by
          intro u₁ u₂ hu12
          -- Reuse trivial stabilizer: if u₁ ≠ u₂ then u₁ * u₂⁻¹ fixes ρ.character on K_4, contradicting nontriviality
          by_contra hne
          have hne_u : u₁ * u₂⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
          have hfix : ∀ x : SkewPowerGroup 5, ρ.character (skewAction 5 (u₁ * u₂⁻¹) x) = ρ.character x := by
            intro x
            have h1 := congr_fun hu12 (skewAction 5 u₂⁻¹ x)
            simp only [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at h1
            exact h1
          -- On K_4 = Z(Q), ρ.character (0,0,0,w) = (-1)^{Tr(c w)} * m with c ≠ 0, fixed by (u₁ u₂⁻¹)^{15} -> u₁ u₂⁻¹ = 1
          have hK4_cent : skewCongruenceSubgroup 5 4 = Subgroup.center (SkewPowerGroup 5) :=
            (skew_center_eq (by decide) (by norm_num)).symm
          have hm_pos : 0 < m := by
            have := (skew5_level4_deg_and_sum_ne_zero ρ hρ_irr h4).1; omega
          have hθ1_ne : ρ.character 1 ≠ 0 := by
            rw [Representation.character, map_one, LinearMap.trace_one, Module.finrank_fin_fun]
            exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
          let fK4 : GF2 5 →+ ZMod 2 :=
            { toFun := fun w => if ρ.character (mkQ5 0 0 0 w) = ρ.character 1 then 0 else 1
              map_zero' := by rw [← mkQ5_one]; simp
              map_add' := fun w₁ w₂ => by
                have hsc : ∀ w : GF2 5, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ρ (mkQ5 0 0 0 w) = ε • 1 ∧
                    ρ.character (mkQ5 0 0 0 w) = ε * ρ.character 1 := by
                  intro w
                  have hw_c : mkQ5 0 0 0 w ∈ Subgroup.center (SkewPowerGroup 5) := by
                    rw [← hK4_cent]; exact mkQ5_mem_K4 w
                  have : ρ.IsIrreducible := hρ_irr
                  obtain ⟨ε, hε, _, _⟩ := isIrreducible_central_scalar ρ hw_c
                  have hsq : mkQ5 0 0 0 w * mkQ5 0 0 0 w = 1 := by rw [mkQ5_mul, mkQ5_one]; simp [gf2_add_self]
                  have hε2 : ε ^ 2 = 1 := by
                    have h1 : ρ (mkQ5 0 0 0 w) * ρ (mkQ5 0 0 0 w) = 1 := by rw [← map_mul, hsq, map_one]
                    rw [hε, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul, ← sq] at h1
                    simpa using congr_fun (congr_arg (fun f : Module.End ℂ (Fin m → ℂ) => f (fun _ => 1)) h1) ⟨0, hm_pos⟩
                  have hpm : ε = 1 ∨ ε = -1 := by
                    rcases mul_eq_zero.mp (show (ε - 1) * (ε + 1) = 0 by linear_combination hε2) with h | h
                    · exact Or.inl (sub_eq_zero.mp h)
                    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
                  exact ⟨ε, hpm, hε, by rw [Representation.character, hε, map_smul, smul_eq_mul, ← map_one ρ, ← Representation.character]⟩
                obtain ⟨ε₁, h1, hρ1, hch1⟩ := hsc w₁; obtain ⟨ε₂, h2, hρ2, hch2⟩ := hsc w₂
                have hmul : mkQ5 0 0 0 (w₁ + w₂) = mkQ5 0 0 0 w₁ * mkQ5 0 0 0 w₂ := by rw [mkQ5_mul]; simp
                have hch12 : ρ.character (mkQ5 0 0 0 (w₁ + w₂)) = (ε₁ * ε₂) * ρ.character 1 := by
                  rw [hmul, Representation.character, map_mul, hρ1, hρ2, Algebra.smul_mul_assoc,
                    Algebra.mul_smul_comm, mul_one, smul_smul, map_smul, smul_eq_mul, ← map_one ρ, ← Representation.character]
                have hneg_ne : -ρ.character 1 ≠ ρ.character 1 := by
                  intro h; apply hθ1_ne
                  have : (2 : ℂ) * ρ.character 1 = 0 := by linear_combination -h
                  exact (mul_eq_zero.mp this).resolve_left (by norm_num)
                change (if ρ.character (mkQ5 0 0 0 (w₁ + w₂)) = ρ.character 1 then (0 : ZMod 2) else 1) = _
                rw [hch1, hch2, hch12]
                rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                · simp
                · simp only [one_mul, neg_mul, ↓reduceIte, hneg_ne, zero_add]
                · simp only [one_mul, neg_mul, ↓reduceIte, hneg_ne, add_zero]
                · simp only [neg_mul, mul_neg, one_mul, mul_one, neg_neg, ↓reduceIte, hneg_ne]; decide }
          obtain ⟨c, hc_eq, hc_uniq⟩ := gf2_dual_trace (d := 5) (by norm_num) fK4
          have hc_ne : c ≠ 0 := by
            intro h0; obtain ⟨w, hw_mem, hw_ne⟩ := h4
            have hw_eq : w = mkQ5 0 0 0 (w.coeff 3) := by
              have := skew5_eta w; rw [hw_mem 0 (by decide), hw_mem 1 (by decide), hw_mem 2 (by decide)] at this; exact this
            have hf0 : fK4 (w.coeff 3) = 0 := by rw [hc_eq, h0, zero_mul, map_zero]
            change (if ρ.character (mkQ5 0 0 0 (w.coeff 3)) = ρ.character 1 then (0 : ZMod 2) else 1) = 0 at hf0
            rw [← hw_eq] at hf0; simp only [hw_ne, ↓reduceIte] at hf0; exact one_ne_zero hf0
          have hc_fix : ((u₁ * u₂⁻¹ : (GF2 5)ˣ) : GF2 5) ^ (2 ^ 4 - 1) * c = c := by
            have hsame : ∀ w : GF2 5, fK4 w = gf2TraceZ2 5 (by norm_num) ((((u₁ * u₂⁻¹ : (GF2 5)ˣ) : GF2 5) ^ (2 ^ 4 - 1) * c) * w) := by
              intro w
              have hact : skewAction 5 (u₁ * u₂⁻¹) (mkQ5 0 0 0 w) =
                  mkQ5 0 0 0 (((u₁ * u₂⁻¹ : (GF2 5)ˣ) : GF2 5) ^ (2 ^ 4 - 1) * w) := by
                ext i; fin_cases i <;>
                  change ((u₁ * u₂⁻¹ : (GF2 5)ˣ) : GF2 5) ^ _ * _ = _ <;> simp [mkQ5]
              have hch := hfix (mkQ5 0 0 0 w); rw [hact] at hch
              have hf : fK4 w = fK4 (((u₁ * u₂⁻¹ : (GF2 5)ˣ) : GF2 5) ^ (2 ^ 4 - 1) * w) := by
                change (if ρ.character (mkQ5 0 0 0 w) = ρ.character 1 then (0 : ZMod 2) else 1) =
                  (if ρ.character _ = ρ.character 1 then 0 else 1)
                rw [hch]
              rw [hf, hc_eq]; congr 1; ring
            exact hc_uniq _ hsame
          have hp1 : (u₁ * u₂⁻¹) ^ (2 ^ 4 - 1) = 1 :=
            Units.ext (by simpa using mul_right_cancel₀ hc_ne (hc_fix.trans (one_mul c).symm))
          exact hne_u ((gf2_pow_mersenne_eq_one_iff (d := 5) (k := 4) (by decide) (by norm_num) (by norm_num) _).mp hp1)
        have hO_eq : O = Finset.univ.image (fun u : (GF2 5)ˣ => fun q => ρ.character (skewAction 5 u q)) := by
          ext ψ; rw [hO, Finset.mem_image]
          constructor
          · rintro ⟨u, rfl⟩; exact ⟨u, Finset.mem_univ u, rfl⟩
          · rintro ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
        rw [hsum g, hO_eq, Finset.sum_image (fun x _ y _ h => hstab x y h)]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ((skew5_level4_deg_and_sum_ne_zero ρ hρ_irr h4).2 g)
      · push Not at h4
        by_cases h3 : ∃ z ∈ skewCongruenceSubgroup 5 3, ρ.character z ≠ ρ.character 1
        · -- Level 3: O has full size 31 (distinct characters on K_3 / K_4!) and sum ≠ 0
          have hstab : ∀ u₁ u₂ : (GF2 5)ˣ,
              (fun q => ρ.character (skewAction 5 u₁ q)) = (fun q => ρ.character (skewAction 5 u₂ q)) → u₁ = u₂ := by
            intro u₁ u₂ hu12
            by_contra hne
            have hne_u : u₁ * u₂⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
            have hfix : ∀ x : SkewPowerGroup 5, ρ.character (skewAction 5 (u₁ * u₂⁻¹) x) = ρ.character x := by
              intro x
              have h1 := congr_fun hu12 (skewAction 5 u₂⁻¹ x)
              simp only [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at h1
              exact h1
            have hρ_K4 : ∀ x ∈ skewCongruenceSubgroup 5 4, ρ x = 1 :=
              fun x hx => rep_eq_one_of_character_eq_one ρ x (h4 x hx)
            have hm_pos : 0 < m := by have := (skew5_level3_deg_and_sum_ne_zero ρ hρ_irr h4 h3).1; omega
            have hθ1_ne : ρ.character 1 ≠ 0 := by
              rw [Representation.character, map_one, LinearMap.trace_one, Module.finrank_fin_fun]
              exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
            let fK3 : GF2 5 →+ ZMod 2 :=
              { toFun := fun z => if ρ.character (mkQ5 0 0 z 0) = ρ.character 1 then 0 else 1
                map_zero' := by rw [← mkQ5_one]; simp
                map_add' := fun z₁ z₂ => by
                  have hsc : ∀ z : GF2 5, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ρ (mkQ5 0 0 z 0) = ε • 1 ∧
                      ρ.character (mkQ5 0 0 z 0) = ε * ρ.character 1 := by
                    intro z
                    have hz_m : mkQ5 0 0 z 0 ∈ skewCongruenceSubgroup 5 3 := fun i hi => by
                      fin_cases i
                      · rfl
                      · rfl
                      · exact absurd hi (by decide)
                      · exact absurd hi (by decide)
                    have hcm : ∀ q : SkewPowerGroup 5, ρ (mkQ5 0 0 z 0) * ρ q = ρ q * ρ (mkQ5 0 0 z 0) := by
                      intro q
                      have hq1 : q ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
                      have hc : ⁅mkQ5 0 0 z 0, q⁆ ∈ skewCongruenceSubgroup 5 4 := skew_comm_mem_K hz_m hq1
                      have hsp : mkQ5 0 0 z 0 * q = ⁅mkQ5 0 0 z 0, q⁆ * (q * mkQ5 0 0 z 0) := by rw [commutatorElement_def]; group
                      rw [← map_mul, hsp, map_mul, hρ_K4 _ hc, one_mul, map_mul]
                    have : ρ.IsIrreducible := hρ_irr
                    let f_int : Representation.IntertwiningMap ρ ρ :=
                      { toLinearMap := ρ (mkQ5 0 0 z 0)
                        isIntertwining' := fun q => by
                          apply LinearMap.ext; intro v
                          change ρ (mkQ5 0 0 z 0) (ρ q v) = ρ q (ρ (mkQ5 0 0 z 0) v)
                          rw [← Module.End.mul_apply, ← Module.End.mul_apply, hcm q] }
                    obtain ⟨ε, hε_m⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 f_int
                    have hε : ρ (mkQ5 0 0 z 0) = ε • 1 := by
                      have h1 := congr_arg Representation.IntertwiningMap.toLinearMap hε_m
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
                    exact ⟨ε, hpm, hε, by rw [Representation.character, hε, map_smul, smul_eq_mul, ← map_one ρ, ← Representation.character]⟩
                  obtain ⟨ε₁, h1, hρ1, hch1⟩ := hsc z₁; obtain ⟨ε₂, h2, hρ2, hch2⟩ := hsc z₂
                  have hmul : mkQ5 0 0 (z₁ + z₂) 0 = mkQ5 0 0 z₁ 0 * mkQ5 0 0 z₂ 0 := by rw [mkQ5_mul]; simp
                  have hch12 : ρ.character (mkQ5 0 0 (z₁ + z₂) 0) = (ε₁ * ε₂) * ρ.character 1 := by
                    rw [hmul, Representation.character, map_mul, hρ1, hρ2, Algebra.smul_mul_assoc,
                      Algebra.mul_smul_comm, mul_one, smul_smul, map_smul, smul_eq_mul, ← map_one ρ, ← Representation.character]
                  have hneg_ne : -ρ.character 1 ≠ ρ.character 1 := by
                    intro h; apply hθ1_ne
                    have : (2 : ℂ) * ρ.character 1 = 0 := by linear_combination -h
                    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
                  change (if ρ.character (mkQ5 0 0 (z₁ + z₂) 0) = ρ.character 1 then (0 : ZMod 2) else 1) = _
                  rw [hch1, hch2, hch12]
                  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                  · simp
                  · simp only [one_mul, neg_mul, ↓reduceIte, hneg_ne, zero_add]
                  · simp only [one_mul, neg_mul, ↓reduceIte, hneg_ne, add_zero]
                  · simp only [neg_mul, mul_neg, one_mul, mul_one, neg_neg, ↓reduceIte, hneg_ne]; decide }
            obtain ⟨c, hc_eq, hc_uniq⟩ := gf2_dual_trace (d := 5) (by norm_num) fK3
            have hc_ne : c ≠ 0 := by
              intro h0; obtain ⟨z, hz_mem, hz_ne⟩ := h3
              have hz_fac : z = mkQ5 0 0 (z.coeff 2) 0 * mkQ5 0 0 0 (z.coeff 3) := by
                have := skew5_eta z; rw [hz_mem 0 (by decide), hz_mem 1 (by decide)] at this
                rw [mkQ5_mul]; simp [← this]
              have hch_z : ρ.character z = ρ.character (mkQ5 0 0 (z.coeff 2) 0) := by
                nth_rw 1 [hz_fac]
                rw [Representation.character, map_mul, hρ_K4 _ (mkQ5_mem_K4 _), mul_one]; rfl
              have hf0 : fK3 (z.coeff 2) = 0 := by rw [hc_eq, h0, zero_mul, map_zero]
              change (if ρ.character (mkQ5 0 0 (z.coeff 2) 0) = ρ.character 1 then (0 : ZMod 2) else 1) = 0 at hf0
              rw [← hch_z] at hf0; simp only [hz_ne, ↓reduceIte] at hf0; exact one_ne_zero hf0
            have hc_fix : ((u₁ * u₂⁻¹ : (GF2 5)ˣ) : GF2 5) ^ (2 ^ 3 - 1) * c = c := by
              have hsame : ∀ z : GF2 5, fK3 z = gf2TraceZ2 5 (by norm_num) ((((u₁ * u₂⁻¹ : (GF2 5)ˣ) : GF2 5) ^ (2 ^ 3 - 1) * c) * z) := by
                intro z
                have hact : skewAction 5 (u₁ * u₂⁻¹) (mkQ5 0 0 z 0) =
                    mkQ5 0 0 (((u₁ * u₂⁻¹ : (GF2 5)ˣ) : GF2 5) ^ (2 ^ 3 - 1) * z) 0 := by
                  ext i; fin_cases i <;>
                    change ((u₁ * u₂⁻¹ : (GF2 5)ˣ) : GF2 5) ^ _ * _ = _ <;> simp [mkQ5]
                have hch := hfix (mkQ5 0 0 z 0); rw [hact] at hch
                have hf : fK3 z = fK3 (((u₁ * u₂⁻¹ : (GF2 5)ˣ) : GF2 5) ^ (2 ^ 3 - 1) * z) := by
                  change (if ρ.character (mkQ5 0 0 z 0) = ρ.character 1 then (0 : ZMod 2) else 1) =
                    (if ρ.character _ = ρ.character 1 then 0 else 1)
                  rw [hch]
                rw [hf, hc_eq]; congr 1; ring
              exact hc_uniq _ hsame
            have hp1 : (u₁ * u₂⁻¹) ^ (2 ^ 3 - 1) = 1 :=
              Units.ext (by simpa using mul_right_cancel₀ hc_ne (hc_fix.trans (one_mul c).symm))
            exact hne_u ((gf2_pow_mersenne_eq_one_iff (d := 5) (k := 3) (by decide) (by norm_num) (by norm_num) _).mp hp1)
          have hO_eq : O = Finset.univ.image (fun u : (GF2 5)ˣ => fun q => ρ.character (skewAction 5 u q)) := by
            ext ψ; rw [hO, Finset.mem_image]
            constructor
            · rintro ⟨u, rfl⟩; exact ⟨u, Finset.mem_univ u, rfl⟩
            · rintro ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
          rw [hsum g, hO_eq, Finset.sum_image (fun x _ y _ h => hstab x y h)]
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ((skew5_level3_deg_and_sum_ne_zero ρ hρ_irr h4 h3).2 g)
        · push Not at h3
          -- Levels 1 & 2: K_3 ≤ ker ρ -> χ is trivial on inl(K_3) -> descends to Part2aGroup 5 0!
          rcases hχ with ⟨dG, ρG, hρG_irr, rfl⟩
          have hχ_K3 : ∀ x ∈ skewCongruenceSubgroup 5 3, ρG (SemidirectProduct.inl x) = 1 := by
            intro x hx
            apply rep_eq_one_of_character_eq_one ρG (SemidirectProduct.inl x)
            rw [hsum x, show (1 : SkewFrobeniusGroup 5) = SemidirectProduct.inl 1 from (map_one _).symm, hsum 1]
            congr 1
            refine Finset.sum_congr rfl fun ψ hψ => ?_
            obtain ⟨u, rfl⟩ := (hO ψ).mp hψ
            simpa using h3 (skewAction 5 u x) (skewAction_mem_K u hx)
          -- ker(skew5ToPart2a) = inl(K_3) ≤ ker ρG
          have hker_sub : MonoidHom.ker skew5ToPart2a ≤ MonoidHom.ker ρG := by
            intro x hx
            rw [MonoidHom.mem_ker] at hx ⊢
            have hr : x.right = 1 := congr_arg SemidirectProduct.right hx
            have hc0 : x.left.coeff 0 = 0 := congr_arg (fun y : Part2aGroup 5 0 => y.left.1.fst) hx
            have hc1 : x.left.coeff 1 = 0 := congr_arg (fun y : Part2aGroup 5 0 => y.left.1.snd) hx
            have hx_inl : x = SemidirectProduct.inl x.left := by apply SemidirectProduct.ext <;> simp [hr]
            rw [hx_inl]
            exact hχ_K3 x.left (fun i hi => by
              fin_cases i
              · exact hc0
              · exact hc1
              · exact absurd hi (by decide)
              · exact absurd hi (by decide))
          -- Factor ρG through skew5ToPart2a : SkewFrobeniusGroup 5 →* Part2aGroup 5 0
          let ρP : Representation ℂ (Part2aGroup 5 0) (Fin dG → ℂ) :=
            { toFun := fun y => ρG (Classical.choose (skew5ToPart2a_surjective y))
              map_one' := by
                have h1 : skew5ToPart2a (Classical.choose (skew5ToPart2a_surjective 1)) = 1 :=
                  Classical.choose_spec (skew5ToPart2a_surjective 1)
                exact hker_sub h1
              map_mul' := fun y₁ y₂ => by
                set x₁ := Classical.choose (skew5ToPart2a_surjective y₁)
                set x₂ := Classical.choose (skew5ToPart2a_surjective y₂)
                set x₁₂ := Classical.choose (skew5ToPart2a_surjective (y₁ * y₂))
                have hdiff : x₁₂ * (x₁ * x₂)⁻¹ ∈ MonoidHom.ker skew5ToPart2a := by
                  rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul,
                    Classical.choose_spec (skew5ToPart2a_surjective (y₁ * y₂)),
                    Classical.choose_spec (skew5ToPart2a_surjective y₁),
                    Classical.choose_spec (skew5ToPart2a_surjective y₂), mul_inv_cancel]
                have hρ1 : ρG (x₁₂ * (x₁ * x₂)⁻¹) = 1 := hker_sub hdiff
                have hsp : x₁₂ = (x₁₂ * (x₁ * x₂)⁻¹) * (x₁ * x₂) := by group
                calc ρG x₁₂ = ρG ((x₁₂ * (x₁ * x₂)⁻¹) * (x₁ * x₂)) := by rw [← hsp]
                  _ = ρG x₁ * ρG x₂ := by rw [map_mul, hρ1, one_mul, map_mul] }
          have hρP_comp : ∀ x : SkewFrobeniusGroup 5, ρP (skew5ToPart2a x) = ρG x := by
            intro x
            set x' := Classical.choose (skew5ToPart2a_surjective (skew5ToPart2a x))
            have hdiff : x' * x⁻¹ ∈ MonoidHom.ker skew5ToPart2a := by
              rw [MonoidHom.mem_ker, map_mul, map_inv,
                Classical.choose_spec (skew5ToPart2a_surjective (skew5ToPart2a x)), mul_inv_cancel]
            have hsp : x' = (x' * x⁻¹) * x := by group
            calc ρG x' = ρG ((x' * x⁻¹) * x) := by rw [← hsp]
              _ = ρG x := by rw [map_mul, hker_sub hdiff, one_mul]
          have hρP_irr : ρP.IsIrreducible := by
            let oiso : Subrepresentation ρP ≃o Subrepresentation ρG :=
              { toFun := fun W =>
                  { toSubmodule := W.toSubmodule
                    apply_mem_toSubmodule := fun x v hv => by
                      rw [← hρP_comp x]; exact W.apply_mem_toSubmodule (skew5ToPart2a x) hv }
                invFun := fun W =>
                  { toSubmodule := W.toSubmodule
                    apply_mem_toSubmodule := fun y v hv => by
                      obtain ⟨x, rfl⟩ := skew5ToPart2a_surjective y
                      rw [hρP_comp x]; exact W.apply_mem_toSubmodule x hv }
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := Iff.rfl }
            exact oiso.isSimpleOrder_iff.mpr hρG_irr
          have hρP_nl : ρP.character 1 ≠ 1 := by
            have h1 : ρP.character 1 = ρG.character 1 := by
              rw [← map_one skew5ToPart2a, Representation.character, hρP_comp 1, ← Representation.character]
            rw [h1]; exact hnonlin
          have hnz := part2a_nonlinear_char_ne_zero_on_kernel 5 (by norm_num) ⟨2, rfl⟩ 0
            ρP.character ⟨dG, ρP, hρP_irr, rfl⟩ hρP_nl (⟨g.coeff 0, g.coeff 1⟩, 1)
          have heq_val : ρG.character (SemidirectProduct.inl g) =
              ρP.character (SemidirectProduct.inl (⟨g.coeff 0, g.coeff 1⟩, 1)) := by
            rw [Representation.character, Representation.character, ← hρP_comp (SemidirectProduct.inl g)]
            rfl
          rw [heq_val]
          exact hnz
  -- Existence of a nonlinear irreducible character of SkewFrobeniusGroup 5
  have hex_nl : ∃ χ : SkewFrobeniusGroup 5 → ℂ, IsIrrChar χ ∧ χ 1 ≠ 1 := by
    let lam₀ : SkewPowerGroup 5 →* ℂˣ :=
      { toFun := fun x => Units.mk0 (gf2_5_trSign (x.coeff 0)) (gf2_5_trSign_ne_zero _)
        map_one' := Units.ext gf2_5_trSign_zero
        map_mul' := fun x y => Units.ext (by
          change gf2_5_trSign ((x * y).coeff 0) = gf2_5_trSign (x.coeff 0) * gf2_5_trSign (y.coeff 0)
          rw [skew_mul_coeff_lt_add (by rw [skewCongruenceSubgroup_one]; trivial)
            (by rw [skewCongruenceSubgroup_one]; trivial) 0 (by decide), gf2_5_trSign_add]) }
    have hfree : ∀ u : (GF2 5)ˣ, u ≠ 1 → ∃ q : SkewPowerGroup 5, lam₀ (skewAction 5 u q) ≠ lam₀ q := by
      intro u hu
      have hu1 : (u : GF2 5) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hu (Units.ext h))
      refine ⟨mkQ5 ((u : GF2 5) - 1)⁻¹ 0 0 0, fun heq => ?_⟩
      have hv := congr_arg Units.val heq
      change gf2_5_trSign ((u : GF2 5) ^ (2 ^ (0 + 1) - 1) * ((u : GF2 5) - 1)⁻¹) =
        gf2_5_trSign (((u : GF2 5) - 1)⁻¹) at hv
      have hsub : gf2_5_trSign ((u : GF2 5) * ((u : GF2 5) - 1)⁻¹ + ((u : GF2 5) - 1)⁻¹) = 1 := by
        rw [show (u : GF2 5) ^ (2 ^ (0 + 1) - 1) = (u : GF2 5) by simp] at hv
        rw [gf2_5_trSign_add, hv]
        rcases gf2_5_trSign_pm (((u : GF2 5) - 1)⁻¹) with h | h <;> rw [h] <;> norm_num
      have h1 : (u : GF2 5) * ((u : GF2 5) - 1)⁻¹ + ((u : GF2 5) - 1)⁻¹ = 1 := by
        rw [← gf2_sub_eq_add,
          show (u : GF2 5) * ((u : GF2 5) - 1)⁻¹ - ((u : GF2 5) - 1)⁻¹ = ((u : GF2 5) - 1) * ((u : GF2 5) - 1)⁻¹ by ring,
          mul_inv_cancel₀ hu1]
      rw [h1, gf2_5_trSign_eq_one_iff, gf2_5_trace_one] at hsub
      exact one_ne_zero hsub
    let χ₀ : SkewFrobeniusGroup 5 → ℂ := fun g =>
      if g.right = 1 then ∑ u : (GF2 5)ˣ, (lam₀ (skewAction 5 u⁻¹ g.left) : ℂ) else 0
    refine ⟨χ₀, indLinear_isIrrChar (skewAction 5) lam₀ hfree, ?_⟩
    have h1 : χ₀ 1 = (31 : ℂ) := by
      simp only [χ₀, SemidirectProduct.one_right, ↓reduceIte, SemidirectProduct.one_left, map_one,
        Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Nat.card_eq_fintype_card, gf2_units_card (d := 5) (by norm_num)]
      norm_num
    rw [h1]; norm_num
  have hmaxZ : maxCharZeros (SkewFrobeniusGroup 5) = 30 := by
    have h := frobenius_maxCharZeros_eq (skewAction 5) hfpf hnonvan hex_nl
    rw [gf2_units_card (d := 5) (by norm_num)] at h
    norm_num at h
    exact h
  exact ⟨hcard, hfit, hnil_F, hdl_F, hmaxDeg_F, hmaxZ, hnonvan⟩

end MoretoZeros.Proofs



