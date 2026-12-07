module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Proofs.GroupBridge
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Core Complex Character Theory, Induced Representations, and Frobenius Reciprocity

Foundational representation-theory tools for Track A and Track B, plus unconditional proofs of:
- `eq_2_1_quotient_mono_proved` (`C10`: `m(G / N) ≤ m(G)`)
- `tab_1_normal_abelian_lower_bound_proved` (`C25`: `A ≤ F(G)` and `|G : F(G)| · b(F(G)) ≤ |G : A|`)
-/

namespace MoretoZeros.Proofs

open MoretoZeros

/-! ### Basic `IsIrreducible` & `IsIrrChar` Utilities -/

/-- A `Representation.Equiv` induces an order isomorphism on `Subrepresentation`. -/
def subrepresentationOrderIsoOfEquiv {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : Representation.Equiv ρ σ) :
    Subrepresentation ρ ≃o Subrepresentation σ where
  toFun S :=
    { toSubmodule := S.toSubmodule.map e.toLinearEquiv.toLinearMap
      apply_mem_toSubmodule := by
        rintro g _ ⟨v, hv, rfl⟩
        refine ⟨ρ g v, S.apply_mem_toSubmodule g hv, ?_⟩
        exact LinearMap.congr_fun (e.isIntertwining' g) v }
  invFun S :=
    { toSubmodule := S.toSubmodule.map e.symm.toLinearEquiv.toLinearMap
      apply_mem_toSubmodule := by
        rintro g _ ⟨w, hw, rfl⟩
        refine ⟨σ g w, S.apply_mem_toSubmodule g hw, ?_⟩
        exact LinearMap.congr_fun (e.symm.isIntertwining' g) w }
  left_inv S := by
    apply Subrepresentation.toSubmodule_injective
    ext v
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, h⟩
      have heq : u = v := by simpa using h
      rwa [← heq]
    · intro hv
      exact ⟨e.toLinearEquiv v, ⟨v, hv, rfl⟩, e.toLinearEquiv.symm_apply_apply v⟩
  right_inv S := by
    apply Subrepresentation.toSubmodule_injective
    ext w
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨v, ⟨u, hu, rfl⟩, h⟩
      have heq : u = w := by simpa using h
      rwa [← heq]
    · intro hw
      exact ⟨e.symm.toLinearEquiv w, ⟨w, hw, rfl⟩, e.toLinearEquiv.apply_symm_apply w⟩
  map_rel_iff' := by
    intro S₁ S₂
    change S₁.toSubmodule.map e.toLinearEquiv.toLinearMap ≤
      S₂.toSubmodule.map e.toLinearEquiv.toLinearMap ↔ S₁.toSubmodule ≤ S₂.toSubmodule
    constructor
    · intro h v hv
      have h1 : e.toLinearEquiv v ∈ S₂.toSubmodule.map e.toLinearEquiv.toLinearMap :=
        h ⟨v, hv, rfl⟩
      obtain ⟨u, hu, heq⟩ := h1
      have : u = v := e.toLinearEquiv.injective heq
      rwa [← this]
    · rintro h w ⟨v, hv, rfl⟩
      exact ⟨v, h hv, rfl⟩

theorem isIrreducible_of_equiv {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : Representation.Equiv ρ σ) (hirr : ρ.IsIrreducible) :
    σ.IsIrreducible :=
  (subrepresentationOrderIsoOfEquiv e).isSimpleOrder_iff.mp hirr

theorem nontrivial_of_isIrreducible {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} (hirr : ρ.IsIrreducible) :
    Nontrivial V := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hbot_top : (⊥ : Subrepresentation ρ) = ⊤ := by
    apply Subrepresentation.toSubmodule_injective
    ext v; exact ⟨fun _ => trivial, fun _ => Subsingleton.elim v 0⟩
  exact hirr.bot_ne_top hbot_top

/-- Any finite-dimensional irreducible complex representation `ρ` on `V` has `IsIrrChar ρ.character`. -/
theorem isIrrChar_of_rep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hirr : ρ.IsIrreducible) :
    IsIrrChar ρ.character := by
  let d := Module.finrank ℂ V
  let e : V ≃ₗ[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ V).equivFun
  let ρ' : Representation ℂ G (Fin d → ℂ) :=
    { toFun := fun g => e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap)
      map_one' := by ext v; simp
      map_mul' := fun g h => by ext v; simp [map_mul] }
  let eqv : Representation.Equiv ρ ρ' :=
    { toLinearEquiv := e
      isIntertwining' := fun g => by ext v; simp [ρ'] }
  exact ⟨d, ρ', isIrreducible_of_equiv eqv hirr, Representation.char_iso eqv⟩

theorem isIrrChar_deg_pos {G : Type*} [Group G] {d : ℕ}
    {ρ : Representation ℂ G (Fin d → ℂ)} (hirr : ρ.IsIrreducible) :
    0 < d := by
  have hnt : Nontrivial (Fin d → ℂ) := nontrivial_of_isIrreducible hirr
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0
  exact not_subsingleton (Fin 0 → ℂ) inferInstance

/-- Every linear character `lam : G →* ℂˣ` gives an irreducible character of degree 1. -/
theorem isIrrChar_of_monoidHom_units {G : Type*} [Group G] (lam : G →* ℂˣ) :
    IsIrrChar (fun g : G => (lam g : ℂ)) := by
  let ρ : Representation ℂ G (Fin 1 → ℂ) :=
    { toFun := fun g => (lam g : ℂ) • LinearMap.id
      map_one' := by ext v i; simp
      map_mul' := fun g h => by
        apply LinearMap.ext; intro v; funext i
        change (lam (g * h) : ℂ) * v i = (lam g : ℂ) * ((lam h : ℂ) * v i)
        rw [map_mul, Units.val_mul, mul_assoc] }
  have hirr : ρ.IsIrreducible := by
    have hbot_ne : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
      intro h
      have h1 : (fun _ : Fin 1 => (1 : ℂ)) ∈ (⊥ : Subrepresentation ρ).toSubmodule := by
        rw [h]; trivial
      have h0 := congr_fun ((Submodule.mem_bot ℂ).mp h1) 0
      simp at h0
    refine @IsSimpleOrder.mk (Subrepresentation ρ) _ _ ⟨⟨⊥, ⊤, hbot_ne⟩⟩ fun S => ?_
    by_cases hbot : S = ⊥
    · exact Or.inl hbot
    · right
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = ⊤
      rw [eq_top_iff]
      have hex : ∃ v : Fin 1 → ℂ, v ∈ S.toSubmodule ∧ v ≠ 0 := by
        by_contra h; push Not at h
        apply hbot; apply Subrepresentation.toSubmodule_injective
        change S.toSubmodule = ⊥
        rw [eq_bot_iff]; exact h
      obtain ⟨v, hvS, hv0⟩ := hex
      have hv00 : v 0 ≠ 0 := fun h0 => hv0 (funext fun i => by rw [Fin.eq_zero i]; exact h0)
      intro w _
      have hw : w = (w 0 * (v 0)⁻¹) • v := by
        funext i; rw [Fin.eq_zero i]
        simp [mul_assoc, inv_mul_cancel₀ hv00]
      rw [hw]
      exact S.toSubmodule.smul_mem (w 0 * (v 0)⁻¹) hvS
  refine ⟨1, ρ, hirr, ?_⟩
  funext g
  simp [Representation.character, ρ]

theorem isIrrChar_trivial (G : Type*) [Group G] :
    IsIrrChar (fun _ : G => (1 : ℂ)) :=
  isIrrChar_of_monoidHom_units 1

/-- Pulling back an irreducible character along a surjective homomorphism gives an irreducible character. -/
theorem isIrrChar_comp_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) {χ : H → ℂ} (hχ : IsIrrChar χ) :
    IsIrrChar (χ ∘ f) := by
  obtain ⟨d, ρ, hirr, rfl⟩ := hχ
  let ρ' : Representation ℂ G (Fin d → ℂ) := ρ.comp f
  have hirr' : ρ'.IsIrreducible := by
    let e : Subrepresentation ρ' ≃o Subrepresentation ρ :=
      { toFun := fun S =>
          { toSubmodule := S.toSubmodule
            apply_mem_toSubmodule := fun h v hv => by
              obtain ⟨g, rfl⟩ := hf h
              exact S.apply_mem_toSubmodule g hv }
        invFun := fun S =>
          { toSubmodule := S.toSubmodule
            apply_mem_toSubmodule := fun g v hv => S.apply_mem_toSubmodule (f g) hv }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact e.isSimpleOrder_iff.mpr hirr
  exact ⟨d, ρ', hirr', rfl⟩

theorem isIrrChar_comp_equiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {χ : H → ℂ} (hχ : IsIrrChar χ) :
    IsIrrChar (χ ∘ e) :=
  isIrrChar_comp_surjective e.toMonoidHom e.surjective hχ

theorem isIrrChar_char_conj {G : Type*} [Group G] {χ : G → ℂ} (hχ : IsIrrChar χ) (g h : G) :
    χ (h * g * h⁻¹) = χ g := by
  obtain ⟨_, ρ, _, rfl⟩ := hχ
  exact ρ.char_conj g h

/-! ### `maxCharZeros` Utilities & Proof of Equation (2.1) (`C10`) -/

theorem charZeroClassCount_le_card_conjClasses {G : Type*} [Group G] [Finite G] (χ : G → ℂ) :
    charZeroClassCount χ ≤ Nat.card (ConjClasses G) := by
  unfold charZeroClassCount
  have : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem maxCharZeros_le_of_forall {G : Type*} [Group G] [Finite G] {m : ℕ}
    (h : ∀ χ : G → ℂ, IsIrrChar χ → charZeroClassCount χ ≤ m) :
    maxCharZeros G ≤ m := by
  unfold maxCharZeros
  refine csSup_le ?_ ?_
  · exact ⟨charZeroClassCount (fun _ : G => (1 : ℂ)), _, isIrrChar_trivial G, rfl⟩
  · rintro k ⟨χ, hχ, rfl⟩
    exact h χ hχ

theorem le_maxCharZeros_of_isIrrChar {G : Type*} [Group G] [Finite G]
    {χ : G → ℂ} (hχ : IsIrrChar χ) :
    charZeroClassCount χ ≤ maxCharZeros G := by
  unfold maxCharZeros
  refine le_csSup ?_ ⟨χ, hχ, rfl⟩
  exact ⟨Nat.card (ConjClasses G), by rintro k ⟨ψ, _, rfl⟩; exact charZeroClassCount_le_card_conjClasses ψ⟩

theorem maxCharZeros_eq_of_bounds {G : Type*} [Group G] [Finite G] {m : ℕ}
    (hle : ∀ χ : G → ℂ, IsIrrChar χ → charZeroClassCount χ ≤ m)
    (hge : ∃ χ : G → ℂ, IsIrrChar χ ∧ m ≤ charZeroClassCount χ) :
    maxCharZeros G = m := by
  apply le_antisymm (maxCharZeros_le_of_forall hle)
  obtain ⟨χ, hχ, hm⟩ := hge
  exact hm.trans (le_maxCharZeros_of_isIrrChar hχ)

theorem charZeroClassCount_le_of_surjective {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H) (hf : Function.Surjective f) (χ : H → ℂ) :
    charZeroClassCount χ ≤ charZeroClassCount (χ ∘ f) := by
  unfold charZeroClassCount
  have : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  let φ : {c : ConjClasses H // ∀ y : H, ConjClasses.mk y = c → χ y = 0} →
      {c : ConjClasses G // ∀ x : G, ConjClasses.mk x = c → (χ ∘ f) x = 0} := fun ⟨c, hc⟩ =>
    let y := Quotient.out c
    let x := Classical.choose (hf y)
    ⟨ConjClasses.mk x, fun x' hx' => by
      have hconj : IsConj x x' := ConjClasses.mk_eq_mk_iff_isConj.mp hx'.symm
      obtain ⟨g, hg⟩ := isConj_iff.mp hconj
      have hconj_f : IsConj (f x) (f x') := isConj_iff.mpr ⟨f g, by
        rw [← map_inv, ← map_mul, ← map_mul, hg]⟩
      have hfx : f x = y := Classical.choose_spec (hf y)
      have hmk : ConjClasses.mk (f x') = c := by
        rw [← ConjClasses.mk_eq_mk_iff_isConj.mpr hconj_f, hfx]
        exact Quotient.out_eq c
      exact hc (f x') hmk⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
    apply Subtype.ext
    have hmk : ConjClasses.mk (Classical.choose (hf (Quotient.out c₁))) =
        ConjClasses.mk (Classical.choose (hf (Quotient.out c₂))) :=
      congr_arg Subtype.val heq
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
    have hconj_f : IsConj (Quotient.out c₁) (Quotient.out c₂) := isConj_iff.mpr ⟨f g, by
      rw [← Classical.choose_spec (hf (Quotient.out c₁)),
        ← Classical.choose_spec (hf (Quotient.out c₂)),
        ← map_inv, ← map_mul, ← map_mul, hg]⟩
    have h1 : ConjClasses.mk (Quotient.out c₁) = ConjClasses.mk (Quotient.out c₂) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr hconj_f
    exact (Quotient.out_eq c₁).symm.trans (h1.trans (Quotient.out_eq c₂))
  exact Nat.card_le_card_of_injective φ hφ_inj

theorem maxCharZeros_le_of_surjective {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (f : G →* H) (hf : Function.Surjective f) :
    maxCharZeros H ≤ maxCharZeros G := by
  refine maxCharZeros_le_of_forall fun χ hχ => ?_
  exact (charZeroClassCount_le_of_surjective f hf χ).trans
    (le_maxCharZeros_of_isIrrChar (isIrrChar_comp_surjective f hf hχ))

theorem maxCharZeros_congr {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) : maxCharZeros G = maxCharZeros H :=
  le_antisymm (maxCharZeros_le_of_surjective e.symm.toMonoidHom e.symm.surjective)
    (maxCharZeros_le_of_surjective e.toMonoidHom e.surjective)

/-- Proof of Equation (2.1): `m(G / N) ≤ m(G)` for every normal subgroup `N ◁ G`. -/
theorem eq_2_1_quotient_mono_proved (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    maxCharZeros (G ⧸ N) ≤ maxCharZeros G :=
  maxCharZeros_le_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-! ### Explicit Induced Representation (`IndSpace` / `indRep`) & Frobenius Reciprocity -/

/-- The induced representation space `Ind_H^G(V)` realized explicitly as the submodule of
`H`-equivariant functions `{f : G → V | ∀ h ∈ H, ∀ g ∈ G, f (h * g) = ρ h (f g)}`. -/
def IndSpace {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (H : Subgroup G) (ρ : Representation ℂ H V) : Submodule ℂ (G → V) where
  carrier := {f : G → V | ∀ (h : H) (g : G), f (h.1 * g) = ρ h (f g)}
  add_mem' {f₁ f₂} hf₁ hf₂ h g := by
    change f₁ (h.1 * g) + f₂ (h.1 * g) = ρ h (f₁ g + f₂ g)
    rw [hf₁ h g, hf₂ h g, map_add]
  zero_mem' h g := by
    change (0 : V) = ρ h 0
    simp
  smul_mem' c {f} hf h g := by
    change c • f (h.1 * g) = ρ h (c • f g)
    rw [hf h g, map_smul]

/-- The induced representation `Ind_H^G(ρ)` acting by right translation `(g • f)(x) = f(x * g)`. -/
def indRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (H : Subgroup G) (ρ : Representation ℂ H V) : Representation ℂ G (IndSpace H ρ) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (x * g), fun h x => by
        change f.1 (h.1 * x * g) = ρ h (f.1 (x * g))
        rw [mul_assoc]; exact f.2 h (x * g)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext x
    change f.1 (x * 1) = f.1 x; rw [mul_one]
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext x
    change f.1 (x * (g₁ * g₂)) = f.1 (x * g₁ * g₂); rw [mul_assoc]

/-- Explicit `ℂ`-linear isomorphism `IndSpace H ρ ≃ₗ[ℂ] (G ⧸ H → V)` via `f ↦ (q ↦ f q.out⁻¹)`. -/
noncomputable def indSpaceEquiv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (H : Subgroup G) (ρ : Representation ℂ H V) :
    IndSpace H ρ ≃ₗ[ℂ] (G ⧸ H → V) where
  toFun f q := f.1 q.out⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨fun x =>
      let q : G ⧸ H := QuotientGroup.mk (x⁻¹)
      have hmem : x * q.out ∈ H := by
        have h1 : (QuotientGroup.mk q.out : G ⧸ H) = QuotientGroup.mk (x⁻¹) := QuotientGroup.out_eq' q
        have h2 : q.out⁻¹ * x⁻¹ ∈ H := QuotientGroup.eq.mp h1
        have h3 := Subgroup.inv_mem _ h2
        simpa [mul_assoc] using h3
      ρ ⟨x * q.out, hmem⟩ (v q),
     fun h x => by
      dsimp only
      have hq : (QuotientGroup.mk ((h.1 * x)⁻¹) : G ⧸ H) = QuotientGroup.mk (x⁻¹) := by
        rw [mul_inv_rev, QuotientGroup.eq]
        have h1 : (x⁻¹ * h.1⁻¹)⁻¹ * x⁻¹ = h.1 := by group
        rw [h1]; exact h.2
      set qx : G ⧸ H := QuotientGroup.mk (x⁻¹)
      set qhx : G ⧸ H := QuotientGroup.mk ((h.1 * x)⁻¹)
      have hmem_x : x * qx.out ∈ H := by
        have h1 : (QuotientGroup.mk qx.out : G ⧸ H) = QuotientGroup.mk (x⁻¹) := QuotientGroup.out_eq' qx
        have h2 : qx.out⁻¹ * x⁻¹ ∈ H := QuotientGroup.eq.mp h1
        have h3 := Subgroup.inv_mem _ h2
        simpa [mul_assoc] using h3
      have hmem_hx : h.1 * x * qhx.out ∈ H := by
        have h1 : (QuotientGroup.mk qhx.out : G ⧸ H) = QuotientGroup.mk ((h.1 * x)⁻¹) := QuotientGroup.out_eq' qhx
        have h2 : qhx.out⁻¹ * (h.1 * x)⁻¹ ∈ H := QuotientGroup.eq.mp h1
        have h3 := Subgroup.inv_mem _ h2
        simpa [mul_assoc] using h3
      have hsub : (⟨h.1 * x * qhx.out, hmem_hx⟩ : H) = h * ⟨x * qx.out, hmem_x⟩ := by
        apply Subtype.ext
        change h.1 * x * qhx.out = h.1 * (x * qx.out)
        rw [hq, mul_assoc]
      rw [hsub, map_mul, Module.End.mul_apply]
      change ρ h (ρ ⟨x * qx.out, hmem_x⟩ (v qhx)) = ρ h (ρ ⟨x * qx.out, hmem_x⟩ (v qx))
      rw [hq]⟩
  left_inv f := by
    apply Subtype.ext; funext x
    dsimp only
    set q : G ⧸ H := QuotientGroup.mk (x⁻¹)
    have hmem : x * q.out ∈ H := by
      have h1 : (QuotientGroup.mk q.out : G ⧸ H) = QuotientGroup.mk (x⁻¹) := QuotientGroup.out_eq' q
      have h2 : q.out⁻¹ * x⁻¹ ∈ H := QuotientGroup.eq.mp h1
      have h3 := Subgroup.inv_mem _ h2
      simpa [mul_assoc] using h3
    have h := f.2 ⟨x * q.out, hmem⟩ q.out⁻¹
    simp only [mul_assoc, mul_inv_cancel, mul_one] at h
    exact h.symm
  right_inv v := by
    funext q
    change ρ ⟨q.out⁻¹ * (QuotientGroup.mk ((q.out⁻¹)⁻¹) : G ⧸ H).out, _⟩
      (v (QuotientGroup.mk ((q.out⁻¹)⁻¹))) = v q
    have hq : (QuotientGroup.mk ((q.out⁻¹)⁻¹) : G ⧸ H) = q := by
      rw [inv_inv]; exact QuotientGroup.out_eq' q
    have hmem : q.out⁻¹ * (QuotientGroup.mk ((q.out⁻¹)⁻¹) : G ⧸ H).out ∈ H := by
      rw [hq, inv_mul_cancel]; exact Subgroup.one_mem H
    have hone : (⟨q.out⁻¹ * (QuotientGroup.mk ((q.out⁻¹)⁻¹) : G ⧸ H).out, hmem⟩ : H) = 1 := by
      apply Subtype.ext
      change q.out⁻¹ * (QuotientGroup.mk ((q.out⁻¹)⁻¹) : G ⧸ H).out = 1
      rw [hq, inv_mul_cancel]
    rw [hone, map_one, Module.End.one_apply, hq]

instance indSpace_finiteDimensional {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup G) (ρ : Representation ℂ H V) :
    FiniteDimensional ℂ (IndSpace H ρ) :=
  (indSpaceEquiv H ρ).symm.finiteDimensional

theorem finrank_indSpace {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup G) (ρ : Representation ℂ H V) :
    Module.finrank ℂ (IndSpace H ρ) = H.index * Module.finrank ℂ V := by
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  rw [(indSpaceEquiv H ρ).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl

/-- Frobenius reciprocity (`Hom_G(σ, Ind_H^G ρ) ≃ₗ[ℂ] Hom_H(Res_H σ, ρ)`). -/
def frobenius_reciprocity_equiv {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (H : Subgroup G) (ρ : Representation ℂ H V) (σ : Representation ℂ G W) :
    Representation.IntertwiningMap σ (indRep H ρ) ≃ₗ[ℂ]
      Representation.IntertwiningMap (σ.comp H.subtype) ρ where
  toFun Φ :=
    { toLinearMap :=
        { toFun := fun w => (Φ w).1 1
          map_add' := fun w₁ w₂ => by rw [map_add]; rfl
          map_smul' := fun c w => by rw [map_smul]; rfl }
      isIntertwining' := fun h => by
        apply LinearMap.ext; intro w
        change (Φ (σ h.1 w)).1 1 = ρ h ((Φ w).1 1)
        have hint := Φ.isIntertwining' h.1
        have hw := congr_arg (fun f : IndSpace H ρ => f.1 1) (LinearMap.congr_fun hint w)
        change (Φ (σ h.1 w)).1 1 = (Φ w).1 (1 * h.1) at hw
        rw [hw, one_mul, ← mul_one h.1]
        exact (Φ w).2 h 1 }
  invFun ψ :=
    { toLinearMap :=
        { toFun := fun w => ⟨fun g => ψ (σ g w), fun h g => by
            change ψ (σ (h.1 * g) w) = ρ h (ψ (σ g w))
            rw [map_mul, Module.End.mul_apply]
            exact LinearMap.congr_fun (ψ.isIntertwining' h) (σ g w)⟩
          map_add' := fun w₁ w₂ => by
            apply Subtype.ext; funext g; simp [map_add]
          map_smul' := fun c w => by
            apply Subtype.ext; funext g; simp [map_smul] }
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro w; apply Subtype.ext; funext x
        change ψ (σ x (σ g w)) = ψ (σ (x * g) w)
        rw [map_mul, Module.End.mul_apply] }
  left_inv Φ := by
    apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro w
    apply Subtype.ext; funext g
    change (Φ (σ g w)).1 1 = (Φ w).1 g
    have hint := Φ.isIntertwining' g
    have hw := congr_arg (fun f : IndSpace H ρ => f.1 1) (LinearMap.congr_fun hint w)
    change (Φ (σ g w)).1 1 = (Φ w).1 (1 * g) at hw
    rwa [one_mul] at hw
  right_inv ψ := by
    apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro w
    change ψ (σ 1 w) = ψ w
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open scoped Classical in
/-- Exact induced character formula:
`(indRep H ρ).character g = ∑ q : G ⧸ H, if h : q.out⁻¹ * g * q.out ∈ H then ρ.character ⟨..., h⟩ else 0`. -/
theorem indRep_character {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup G) (ρ : Representation ℂ H V) (g : G) :
    (indRep H ρ).character g =
      ∑ q : G ⧸ H,
        if h : q.out⁻¹ * g * q.out ∈ H then ρ.character ⟨q.out⁻¹ * g * q.out, h⟩ else 0 := by
  let e := indSpaceEquiv H ρ
  let T : (G ⧸ H → V) →ₗ[ℂ] (G ⧸ H → V) :=
    e.toLinearMap.comp ((indRep H ρ g).comp e.symm.toLinearMap)
  have htr : (indRep H ρ).character g = LinearMap.trace ℂ (G ⧸ H → V) T := by
    change LinearMap.trace ℂ _ (indRep H ρ g) = LinearMap.trace ℂ _ T
    exact (LinearMap.trace_conj' (indRep H ρ g) e).symm
  rw [htr]
  let bV := Module.finBasis ℂ V
  let b := Pi.basis (fun _ : G ⧸ H => bV)
  rw [LinearMap.trace_eq_matrix_trace ℂ b T, Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hdiag : ∀ i : Fin (Module.finrank ℂ V),
      (T (b ⟨q, i⟩)) q =
        if h : q.out⁻¹ * g * q.out ∈ H then ρ ⟨q.out⁻¹ * g * q.out, h⟩ (bV i) else 0 := by
    intro i
    rw [Pi.basis_apply]
    change (e (indRep H ρ g (e.symm (Pi.single q (bV i))))) q = _
    change (e.symm (Pi.single q (bV i))).1 (q.out⁻¹ * g) = _
    dsimp only [e, indSpaceEquiv, LinearEquiv.coe_symm_mk]
    set q' : G ⧸ H := QuotientGroup.mk ((q.out⁻¹ * g)⁻¹)
    have hq'_iff : q' = q ↔ q.out⁻¹ * g * q.out ∈ H := by
      change (QuotientGroup.mk ((q.out⁻¹ * g)⁻¹) : G ⧸ H) = q ↔ _
      conv_lhs => rhs; rw [← QuotientGroup.out_eq' q]
      rw [QuotientGroup.eq, inv_inv]
    split_ifs with hmem
    · have hqeq : q' = q := hq'_iff.mpr hmem
      have hmem' : q.out⁻¹ * g * q'.out ∈ H := hqeq ▸ hmem
      have hsub : (⟨q.out⁻¹ * g * q'.out, hmem'⟩ : H) = ⟨q.out⁻¹ * g * q.out, hmem⟩ := by
        apply Subtype.ext; change q.out⁻¹ * g * q'.out = q.out⁻¹ * g * q.out; rw [hqeq]
      change ρ ⟨q.out⁻¹ * g * q'.out, hmem'⟩ (Pi.single (M := fun _ : G ⧸ H => V) q (bV i) q') = _
      rw [hsub, hqeq, Pi.single_eq_same]
    · have hqne : q' ≠ q := fun heq => hmem (hq'_iff.mp heq)
      change ρ _ (Pi.single (M := fun _ : G ⧸ H => V) q (bV i) q') = 0
      rw [Pi.single_eq_of_ne hqne, map_zero]
  split_ifs with hmem
  · rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ bV (ρ ⟨q.out⁻¹ * g * q.out, hmem⟩),
      Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hrepr : b.repr (T (b ⟨q, i⟩)) ⟨q, i⟩ = bV.repr ((T (b ⟨q, i⟩)) q) i := rfl
    simp [hrepr, hdiag i, hmem]
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hrepr : b.repr (T (b ⟨q, i⟩)) ⟨q, i⟩ = bV.repr ((T (b ⟨q, i⟩)) q) i := rfl
    simp [hrepr, hdiag i, hmem]

/-! ### Semisimplicity, Schur Irreducibility Criterion, and Inertia Criterion -/

/-- Maschke complement helper for `Subrepresentation` over `ℂ` for any finite group `G`. -/
theorem exists_isCompl_subrepresentation {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (U : Subrepresentation ρ) :
    ∃ T : Subrepresentation ρ,
      U.toSubmodule ⊔ T.toSubmodule = ⊤ ∧ U.toSubmodule ⊓ T.toSubmodule = ⊥ := by
  have : IsUnit (Nat.card G : ℂ) := by
    rw [isUnit_iff_ne_zero, Nat.cast_ne_zero]; exact Nat.card_pos.ne'
  obtain ⟨T_mod, hcompl⟩ := ComplementedLattice.exists_isCompl U.asSubmodule
  let T : Subrepresentation ρ := Subrepresentation.ofSubmodule' T_mod
  refine ⟨T, ?_, ?_⟩
  · ext v
    simp only [Submodule.mem_top, iff_true]
    have hv : (Representation.asModuleEquiv ρ).symm v ∈
        (U.asSubmodule ⊔ T_mod : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :=
      hcompl.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨u, hu, t, ht, hEq⟩ := Submodule.mem_sup.mp hv
    exact Submodule.mem_sup.mpr ⟨u, hu, t, ht, hEq⟩
  · ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => by subst h; exact ⟨U.toSubmodule.zero_mem, T.toSubmodule.zero_mem⟩⟩
    have hv : (Representation.asModuleEquiv ρ).symm v ∈
        (U.asSubmodule ⊓ T_mod : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :=
      ⟨h1, h2⟩
    rw [hcompl.inf_eq_bot] at hv
    exact hv

/-- Projection intertwining map onto a complemented `Subrepresentation`. -/
noncomputable def projOfCompl {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (U T : Subrepresentation ρ)
    (hsup : U.toSubmodule ⊔ T.toSubmodule = ⊤) (hinf : U.toSubmodule ⊓ T.toSubmodule = ⊥) :
    Representation.IntertwiningMap ρ U.toRepresentation := by
  have hcompl : IsCompl U.toSubmodule T.toSubmodule := ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
  let e : (U.toSubmodule × T.toSubmodule) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl U.toSubmodule T.toSubmodule hcompl
  let π : V →ₗ[ℂ] U.toSubmodule := (LinearMap.fst ℂ U.toSubmodule T.toSubmodule).comp e.symm.toLinearMap
  have hπ_eq : ∀ (u : U.toSubmodule) (t : T.toSubmodule), π (u.1 + t.1) = u := by
    intro u t
    change (e.symm (e (u, t))).1 = u
    rw [e.symm_apply_apply]
  refine
    { toLinearMap := π
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro v
        have hv : v ∈ U.toSubmodule ⊔ T.toSubmodule := hsup ▸ Submodule.mem_top
        obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp hv
        change π (ρ g (u + t)) = U.toRepresentation g (π (u + t))
        rw [map_add]
        have h1 := hπ_eq ⟨u, hu⟩ ⟨t, ht⟩
        have h2 := hπ_eq ⟨ρ g u, U.apply_mem_toSubmodule g hu⟩ ⟨ρ g t, T.apply_mem_toSubmodule g ht⟩
        rw [h1, h2]; rfl }

theorem projOfCompl_apply_mem {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (U T : Subrepresentation ρ)
    (hsup : U.toSubmodule ⊔ T.toSubmodule = ⊤) (hinf : U.toSubmodule ⊓ T.toSubmodule = ⊥)
    (u : U.toSubmodule) :
    projOfCompl U T hsup hinf u.1 = u := by
  have hcompl : IsCompl U.toSubmodule T.toSubmodule := ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
  let e := Submodule.prodEquivOfIsCompl U.toSubmodule T.toSubmodule hcompl
  change (e.symm u.1).1 = u
  have h1 : e (u, 0) = u.1 := by simp [e]
  rw [← h1, e.symm_apply_apply]

theorem projOfCompl_apply_compl {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (U T : Subrepresentation ρ)
    (hsup : U.toSubmodule ⊔ T.toSubmodule = ⊤) (hinf : U.toSubmodule ⊓ T.toSubmodule = ⊥)
    (t : T.toSubmodule) :
    projOfCompl U T hsup hinf t.1 = 0 := by
  have hcompl : IsCompl U.toSubmodule T.toSubmodule := ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
  let e := Submodule.prodEquivOfIsCompl U.toSubmodule T.toSubmodule hcompl
  change (e.symm t.1).1 = 0
  have h1 : e (0, t) = t.1 := by simp [e]
  rw [← h1, e.symm_apply_apply]

/-- Every nontrivial finite-dimensional representation of a finite group over `ℂ` has an
irreducible subrepresentation. -/
theorem exists_irr_subrep_of_nontrivial {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hnt : Nontrivial V) :
    ∃ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible := by
  have hpos : 0 < Module.finrank ℂ V := Module.finrank_pos_iff.mpr hnt
  induction hn : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hirr : ρ.IsIrreducible
    · refine ⟨⊤, ?_⟩
      let e : Representation.Equiv ρ (⊤ : Subrepresentation ρ).toRepresentation :=
        { toLinearEquiv :=
            { toFun := fun v => ⟨v, trivial⟩
              invFun := Subtype.val
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          isIntertwining' := fun _ => rfl }
      exact isIrreducible_of_equiv e hirr
    · have hbot_ne : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
        intro heq
        obtain ⟨v, w, hvw⟩ := hnt
        have hv : v ∈ (⊥ : Subrepresentation ρ).toSubmodule := by rw [heq]; trivial
        have hw : w ∈ (⊥ : Subrepresentation ρ).toSubmodule := by rw [heq]; trivial
        exact hvw ((Submodule.mem_bot ℂ).mp hv |>.trans ((Submodule.mem_bot ℂ).mp hw).symm)
      have hex : ∃ U : Subrepresentation ρ, U ≠ ⊥ ∧ U ≠ ⊤ := by
        by_contra h
        push Not at h
        apply hirr
        exact @IsSimpleOrder.mk (Subrepresentation ρ) _ _ ⟨⟨⊥, ⊤, hbot_ne⟩⟩
          fun U => by by_cases hb : U = ⊥; exact Or.inl hb; exact Or.inr (h U hb)
      obtain ⟨U, hUbot, hUtop⟩ := hex
      have hU_nt : Nontrivial U.toSubmodule := by
        rw [Submodule.nontrivial_iff_ne_bot]
        intro hb; exact hUbot (Subrepresentation.toSubmodule_injective hb)
      have hU_lt : Module.finrank ℂ U.toSubmodule < n := by
        rw [← hn]
        refine Submodule.finrank_lt ?_
        intro ht; exact hUtop (Subrepresentation.toSubmodule_injective ht)
      obtain ⟨W, hWirr⟩ := ih (Module.finrank ℂ U.toSubmodule) hU_lt U.toRepresentation hU_nt
        (Module.finrank_pos_iff.mpr hU_nt) rfl
      let W' : Subrepresentation ρ :=
        { toSubmodule := W.toSubmodule.map U.toSubmodule.subtype
          apply_mem_toSubmodule := by
            rintro g _ ⟨u, hu, rfl⟩
            exact ⟨U.toRepresentation g u, W.apply_mem_toSubmodule g hu, rfl⟩ }
      let eW : Representation.Equiv W.toRepresentation W'.toRepresentation :=
        { toLinearEquiv := LinearEquiv.ofBijective
            { toFun := fun u : W.toSubmodule => (⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩ : W'.toSubmodule)
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
            ⟨fun a b h => Subtype.ext (Subtype.ext (congr_arg (Subtype.val : W'.toSubmodule → V) h)),
             fun ⟨v, u, hu, huv⟩ => ⟨⟨u, hu⟩, Subtype.ext huv⟩⟩
          isIntertwining' := fun g => by apply LinearMap.ext; intro u; rfl }
      exact ⟨W', isIrreducible_of_equiv eW hWirr⟩

/-- A finite-dimensional representation of a finite group over `ℂ` is irreducible if its
endomorphism space has `ℂ`-dimension 1. -/
theorem isIrreducible_of_finrank_end_eq_one {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)
    (h1 : Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1) :
    ρ.IsIrreducible := by
  have hnt : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : Subsingleton (Representation.IntertwiningMap ρ ρ) :=
      ⟨fun f g => by apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v; exact Subsingleton.elim _ _⟩
    have := Module.finrank_zero_of_subsingleton (R := ℂ) (M := Representation.IntertwiningMap ρ ρ)
    omega
  have hbot_ne : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro heq
    obtain ⟨v, w, hvw⟩ := hnt
    have hv : v ∈ (⊥ : Subrepresentation ρ).toSubmodule := by rw [heq]; trivial
    have hw : w ∈ (⊥ : Subrepresentation ρ).toSubmodule := by rw [heq]; trivial
    exact hvw ((Submodule.mem_bot ℂ).mp hv |>.trans ((Submodule.mem_bot ℂ).mp hw).symm)
  refine @IsSimpleOrder.mk (Subrepresentation ρ) _ _ ⟨⟨⊥, ⊤, hbot_ne⟩⟩ fun S => ?_
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    by_contra htop
    obtain ⟨T, hsup, hinf⟩ := exists_isCompl_subrepresentation ρ S
    have hTbot : T ≠ ⊥ := by
      intro hT
      have hTsub : T.toSubmodule = ⊥ := congr_arg Subrepresentation.toSubmodule hT
      have hST : S.toSubmodule = ⊤ := by rw [hTsub, sup_bot_eq] at hsup; exact hsup
      exact htop (Subrepresentation.toSubmodule_injective hST)
    let pS_sub := projOfCompl S T hsup hinf
    let pT_sub := projOfCompl T S (sup_comm S.toSubmodule T.toSubmodule ▸ hsup)
      (inf_comm S.toSubmodule T.toSubmodule ▸ hinf)
    let inclS : Representation.IntertwiningMap S.toRepresentation ρ :=
      { toLinearMap := S.toSubmodule.subtype, isIntertwining' := fun _ => rfl }
    let inclT : Representation.IntertwiningMap T.toRepresentation ρ :=
      { toLinearMap := T.toSubmodule.subtype, isIntertwining' := fun _ => rfl }
    let pS : Representation.IntertwiningMap ρ ρ := inclS.comp pS_sub
    let pT : Representation.IntertwiningMap ρ ρ := inclT.comp pT_sub
    have hSnt : Nontrivial S.toSubmodule := by
      rw [Submodule.nontrivial_iff_ne_bot]
      intro hb; exact hbot (Subrepresentation.toSubmodule_injective hb)
    have hTnt : Nontrivial T.toSubmodule := by
      rw [Submodule.nontrivial_iff_ne_bot]
      intro hb; exact hTbot (Subrepresentation.toSubmodule_injective hb)
    have hlin : LinearIndependent ℂ ![pS, pT] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      have hc0 : c 0 = 0 := by
        obtain ⟨u, hu0⟩ := exists_ne (0 : S.toSubmodule)
        have hev := LinearMap.congr_fun (congr_arg Representation.IntertwiningMap.toLinearMap hc) u.1
        have hpSu : pS u.1 = u.1 := congr_arg Subtype.val (projOfCompl_apply_mem S T hsup hinf u)
        have hpTu : pT u.1 = 0 := congr_arg Subtype.val (projOfCompl_apply_compl T S _ _ u)
        have hev' : c 0 • pS u.1 + c 1 • pT u.1 = 0 := by simpa using hev
        rw [hpSu, hpTu, smul_zero, add_zero] at hev'
        exact (smul_eq_zero.mp hev').resolve_right (fun h => hu0 (Subtype.ext h))
      have hc1 : c 1 = 0 := by
        obtain ⟨t, ht0⟩ := exists_ne (0 : T.toSubmodule)
        have hev := LinearMap.congr_fun (congr_arg Representation.IntertwiningMap.toLinearMap hc) t.1
        have hpSt : pS t.1 = 0 := congr_arg Subtype.val (projOfCompl_apply_compl S T hsup hinf t)
        have hpTt : pT t.1 = t.1 := congr_arg Subtype.val (projOfCompl_apply_mem T S _ _ t)
        have hev' : c 0 • pS t.1 + c 1 • pT t.1 = 0 := by simpa using hev
        rw [hpSt, hpTt, smul_zero, zero_add] at hev'
        exact (smul_eq_zero.mp hev').resolve_right (fun h => ht0 (Subtype.ext h))
      intro i; fin_cases i <;> assumption
    have h2le : 2 ≤ Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) := by
      have := hlin.fintype_card_le_finrank
      simpa using this
    omega

/-- Normal-subgroup inertia irreducibility criterion (Mackey/Clifford):
if `N ◁ G`, `ρ` is an irreducible complex representation of `N`, and no `g ∉ N` fixes
`ρ.character` under conjugation, then `indRep N ρ` is irreducible! -/
theorem indRep_isIrreducible_of_inertia_eq {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (N : Subgroup G) [N.Normal] (ρ : Representation ℂ N V) (hirr : ρ.IsIrreducible)
    (hinert : ∀ g : G, (∀ n : N,
      ρ.character ⟨g * n.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance n.1 n.2 g⟩ =
        ρ.character n) → g ∈ N) :
    (indRep N ρ).IsIrreducible := by
  classical
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
  apply isIrreducible_of_finrank_end_eq_one
  rw [(frobenius_reciprocity_equiv N ρ (indRep N ρ)).finrank_eq]
  let conjRep : G → Representation ℂ N V := fun g =>
    { toFun := fun n => ρ ⟨g⁻¹ * n.1 * g, by simpa using Subgroup.Normal.conj_mem inferInstance n.1 n.2 g⁻¹⟩
      map_one' := by
        have h1 : (⟨g⁻¹ * (1 : N).1 * g, by simp⟩ : N) = 1 := by
          apply Subtype.ext; simp
        rw [h1, map_one]
      map_mul' := fun n₁ n₂ => by
        rw [← map_mul]; congr 1; apply Subtype.ext
        change g⁻¹ * (n₁.1 * n₂.1) * g = (g⁻¹ * n₁.1 * g) * (g⁻¹ * n₂.1 * g); group }
  let e : Representation.IntertwiningMap ((indRep N ρ).comp N.subtype) ρ ≃ₗ[ℂ]
      ((q : G ⧸ N) → Representation.IntertwiningMap (conjRep q.out) ρ) :=
    { toFun := fun Φ q =>
        { toLinearMap :=
            { toFun := fun v => Φ ((indSpaceEquiv N ρ).symm (Pi.single q v))
              map_add' := fun v₁ v₂ => by rw [Pi.single_add, map_add, map_add]
              map_smul' := fun c v => by rw [Pi.single_smul, map_smul, map_smul]; rfl }
          isIntertwining' := fun n => by
            apply LinearMap.ext; intro v
            change Φ ((indSpaceEquiv N ρ).symm (Pi.single q (conjRep q.out n v))) =
              ρ n (Φ ((indSpaceEquiv N ρ).symm (Pi.single q v)))
            have hint := LinearMap.congr_fun (Φ.isIntertwining' n) ((indSpaceEquiv N ρ).symm (Pi.single q v))
            change Φ (indRep N ρ n.1 ((indSpaceEquiv N ρ).symm (Pi.single q v))) =
              ρ n (Φ ((indSpaceEquiv N ρ).symm (Pi.single q v))) at hint
            rw [← hint]
            congr 1
            apply (indSpaceEquiv N ρ).injective
            funext q'
            rw [(indSpaceEquiv N ρ).apply_symm_apply]
            symm
            change ((indSpaceEquiv N ρ).symm (Pi.single q v)).1 (q'.out⁻¹ * n.1) = _
            have hconj : q'.out⁻¹ * n.1 = (q'.out⁻¹ * n.1 * q'.out) * q'.out⁻¹ := by group
            have hmem : q'.out⁻¹ * n.1 * q'.out ∈ N := by
              simpa using Subgroup.Normal.conj_mem inferInstance n.1 n.2 q'.out⁻¹
            rw [hconj, ((indSpaceEquiv N ρ).symm (Pi.single q v)).2 ⟨q'.out⁻¹ * n.1 * q'.out, hmem⟩ q'.out⁻¹]
            have heval : ((indSpaceEquiv N ρ).symm (Pi.single (M := fun _ : G ⧸ N => V) q v)).1 q'.out⁻¹ =
                Pi.single (M := fun _ : G ⧸ N => V) q v q' :=
              congr_fun ((indSpaceEquiv N ρ).apply_symm_apply (Pi.single (M := fun _ : G ⧸ N => V) q v)) q'
            rw [heval]
            by_cases hqq : q' = q
            · subst hqq; simp [conjRep]
            · simp [Pi.single_eq_of_ne hqq] }
      invFun := fun Ψ =>
        { toLinearMap :=
            { toFun := fun f => ∑ q : G ⧸ N, Ψ q (indSpaceEquiv N ρ f q)
              map_add' := fun f₁ f₂ => by simp [Finset.sum_add_distrib]
              map_smul' := fun c f => by simp [Finset.smul_sum] }
          isIntertwining' := fun n => by
            apply LinearMap.ext; intro f
            simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
            change ∑ q : G ⧸ N, Ψ q (f.1 (q.out⁻¹ * n.1)) =
              ρ n (∑ q : G ⧸ N, Ψ q (f.1 q.out⁻¹))
            rw [map_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            have hconj : q.out⁻¹ * n.1 = (q.out⁻¹ * n.1 * q.out) * q.out⁻¹ := by group
            have hmem : q.out⁻¹ * n.1 * q.out ∈ N := by
              simpa using Subgroup.Normal.conj_mem inferInstance n.1 n.2 q.out⁻¹
            rw [hconj, f.2 ⟨q.out⁻¹ * n.1 * q.out, hmem⟩ q.out⁻¹]
            exact LinearMap.congr_fun ((Ψ q).isIntertwining' n) (f.1 q.out⁻¹) }
      left_inv := fun Φ => by
        apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro f
        change ∑ q : G ⧸ N, Φ ((indSpaceEquiv N ρ).symm (Pi.single q (indSpaceEquiv N ρ f q))) = Φ f
        rw [← map_sum, ← map_sum]
        congr 1
        apply (indSpaceEquiv N ρ).injective
        rw [(indSpaceEquiv N ρ).apply_symm_apply]
        funext q
        simp [Finset.sum_apply, Pi.single_apply]
      right_inv := fun Ψ => by
        funext q; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
        change ∑ q' : G ⧸ N, Ψ q' (indSpaceEquiv N ρ ((indSpaceEquiv N ρ).symm (Pi.single q v)) q') = Ψ q v
        simp_rw [(indSpaceEquiv N ρ).apply_symm_apply]
        rw [Finset.sum_eq_single q]
        · simp
        · intro q' _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ q) h
      map_add' := fun _ _ => by funext q; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v; rfl
      map_smul' := fun _ _ => by funext q; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v; rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  have hconj_irr : ∀ g : G, (conjRep g).IsIrreducible := by
    intro g
    let eS : Subrepresentation (conjRep g) ≃o Subrepresentation ρ :=
      { toFun := fun S =>
          { toSubmodule := S.toSubmodule
            apply_mem_toSubmodule := fun n v hv => by
              have hmem : g * n.1 * g⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance n.1 n.2 g
              have h := S.apply_mem_toSubmodule ⟨g * n.1 * g⁻¹, hmem⟩ hv
              have heq : (⟨g⁻¹ * (g * n.1 * g⁻¹) * g, by simpa using Subgroup.Normal.conj_mem inferInstance _ hmem g⁻¹⟩ : N) = n := by
                apply Subtype.ext; change g⁻¹ * (g * n.1 * g⁻¹) * g = n.1; group
              simpa [conjRep, heq] using h }
        invFun := fun S =>
          { toSubmodule := S.toSubmodule
            apply_mem_toSubmodule := fun n v hv => S.apply_mem_toSubmodule _ hv }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact eS.isSimpleOrder_iff.mpr hirr
  rw [Finset.sum_eq_single (1 : G ⧸ N)]
  · have h1mem : (1 : G ⧸ N).out ∈ N := (QuotientGroup.eq_one_iff _).mp (QuotientGroup.out_eq' 1)
    let g₁ : N := ⟨(1 : G ⧸ N).out, h1mem⟩
    let eqv : Representation.Equiv (conjRep (1 : G ⧸ N).out) ρ :=
      { toLinearEquiv := LinearEquiv.ofLinearMap (ρ g₁) (ρ g₁⁻¹)
          (by change ρ g₁ * ρ g₁⁻¹ = 1; rw [← map_mul, mul_inv_cancel, map_one])
          (by change ρ g₁⁻¹ * ρ g₁ = 1; rw [← map_mul, inv_mul_cancel, map_one])
        isIntertwining' := fun n => by
          apply LinearMap.ext; intro v
          change ρ g₁ (ρ ⟨g₁.1⁻¹ * n.1 * g₁.1, _⟩ v) = ρ n (ρ g₁ v)
          rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
          congr 2; apply Subtype.ext; change g₁.1 * (g₁.1⁻¹ * n.1 * g₁.1) = n.1 * g₁.1; group }
    let homEqv : Representation.IntertwiningMap (conjRep (1 : G ⧸ N).out) ρ ≃ₗ[ℂ]
        Representation.IntertwiningMap ρ ρ :=
      { toFun := fun f => f.comp eqv.symm.toIntertwiningMap
        invFun := fun f => f.comp eqv.toIntertwiningMap
        left_inv := fun f => by
          apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
          change f (ρ g₁⁻¹ (ρ g₁ v)) = f v
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        right_inv := fun f => by
          apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
          change f (ρ g₁ (ρ g₁⁻¹ v)) = f v
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [homEqv.finrank_eq]
    have hbij := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)
    have eℂ : ℂ ≃ₗ[ℂ] Representation.IntertwiningMap ρ ρ :=
      LinearEquiv.ofBijective
        { toFun := fun c => c • Representation.IntertwiningMap.id ρ
          map_add' := fun _ _ => add_smul _ _ _
          map_smul' := fun _ _ => mul_smul _ _ _ }
        hbij
    rw [← eℂ.finrank_eq, Module.finrank_self]
  · intro q _ hne
    have hsub : Subsingleton (Representation.IntertwiningMap (conjRep q.out) ρ) := by
      refine ⟨fun f₁ f₂ => ?_⟩
      have hzero : ∀ f : Representation.IntertwiningMap (conjRep q.out) ρ, f = 0 := by
        intro f
        have := hconj_irr q.out
        rcases Representation.IsIrreducible.bijective_or_eq_zero f with hbij | hz
        · exfalso
          let eqv : Representation.Equiv (conjRep q.out) ρ :=
            { toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hbij
              isIntertwining' := f.isIntertwining' }
          have hch := Representation.char_iso eqv
          have hmem : q.out⁻¹ ∈ N := hinert q.out⁻¹ (fun n => by
            have h1 := congr_fun hch n
            have hsub : (⟨q.out⁻¹ * n.1 * (q.out⁻¹)⁻¹, by simpa using Subgroup.Normal.conj_mem inferInstance n.1 n.2 q.out⁻¹⟩ : N) =
                ⟨q.out⁻¹ * n.1 * q.out, by simpa using Subgroup.Normal.conj_mem inferInstance n.1 n.2 q.out⁻¹⟩ := by
              apply Subtype.ext; simp
            rw [hsub]
            exact h1)
          have hmem' : q.out ∈ N := by simpa using Subgroup.inv_mem N hmem
          have hq1 : q = 1 := by
            rw [← QuotientGroup.out_eq' q]
            exact (QuotientGroup.eq_one_iff _).mpr hmem'
          exact hne hq1
        · exact hz
      rw [hzero f₁, hzero f₂]
    exact Module.finrank_zero_of_subsingleton
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Lying Over, Degree Bounds, and `tab_1_normal_abelian_lower_bound_proved` (`C25`) -/

/-- For any `H ≤ G` and irreducible `ρ` of `H`, there exists an irreducible `σ` of `G` on
`Fin d → ℂ` with a nonzero `H`-intertwining map `Res_H σ → ρ`. -/
theorem exists_irr_lying_over {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup G) (ρ : Representation ℂ H V) (hirr : ρ.IsIrreducible) :
    ∃ (d : ℕ) (σ : Representation ℂ G (Fin d → ℂ)),
      σ.IsIrreducible ∧
      ∃ f : Representation.IntertwiningMap (σ.comp H.subtype) ρ, f ≠ 0 := by
  have hntV : Nontrivial V := nontrivial_of_isIrreducible hirr
  have hntInd : Nontrivial (IndSpace H ρ) := by
    rw [← Module.finrank_pos_iff (R := ℂ), finrank_indSpace]
    exact Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (Module.finrank_pos_iff.mpr hntV)
  have hstep : ∀ (n : ℕ) (W : Type _) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ G W), Module.finrank ℂ W = n →
      ∀ Φ : Representation.IntertwiningMap τ (indRep H ρ), Φ ≠ 0 →
      ∃ (d : ℕ) (σ : Representation ℂ G (Fin d → ℂ)),
        σ.IsIrreducible ∧
        ∃ f : Representation.IntertwiningMap (σ.comp H.subtype) ρ, f ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ _ τ hdim Φ hΦ
      have hntW : Nontrivial W := by
        by_contra h
        rw [not_nontrivial_iff_subsingleton] at h
        apply hΦ
        apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro w
        rw [Subsingleton.elim w 0, map_zero]; rfl
      obtain ⟨U, hUirr⟩ := exists_irr_subrep_of_nontrivial τ hntW
      let ΦU : Representation.IntertwiningMap U.toRepresentation (indRep H ρ) :=
        { toLinearMap := Φ.toLinearMap.comp U.toSubmodule.subtype
          isIntertwining' := fun g => by
            apply LinearMap.ext; intro u
            exact LinearMap.congr_fun (Φ.isIntertwining' g) u.1 }
      by_cases hΦU : ΦU ≠ 0
      · let d := Module.finrank ℂ U.toSubmodule
        let e : U.toSubmodule ≃ₗ[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ U.toSubmodule).equivFun
        let σ : Representation ℂ G (Fin d → ℂ) :=
          { toFun := fun g => e.toLinearMap.comp ((U.toRepresentation g).comp e.symm.toLinearMap)
            map_one' := by ext v; simp
            map_mul' := fun g h => by ext v; simp [map_mul] }
        let eqv : Representation.Equiv U.toRepresentation σ :=
          { toLinearEquiv := e, isIntertwining' := fun g => by ext v; simp [σ] }
        have hσirr : σ.IsIrreducible := isIrreducible_of_equiv eqv hUirr
        let Φ' : Representation.IntertwiningMap σ (indRep H ρ) := ΦU.comp eqv.symm.toIntertwiningMap
        have hΦ' : Φ' ≠ 0 := by
          intro h0; apply hΦU
          apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro u
          have := LinearMap.congr_fun (congr_arg Representation.IntertwiningMap.toLinearMap h0) (e u)
          change ΦU (e.symm (e u)) = 0 at this
          rwa [e.symm_apply_apply] at this
        refine ⟨d, σ, hσirr, frobenius_reciprocity_equiv H ρ σ Φ', ?_⟩
        intro hz
        exact hΦ' ((frobenius_reciprocity_equiv H ρ σ).injective (hz.trans (map_zero _).symm))
      · push Not at hΦU
        obtain ⟨T, hsup, hinf⟩ := exists_isCompl_subrepresentation τ U
        have hTlt : Module.finrank ℂ T.toSubmodule < n := by
          rw [← hdim]
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule T.toSubmodule
          rw [hsup, hinf, finrank_top, finrank_bot, add_zero] at hsum
          have hUpos : 0 < Module.finrank ℂ U.toSubmodule :=
            Module.finrank_pos_iff.mpr (nontrivial_of_isIrreducible hUirr)
          omega
        let ΦT : Representation.IntertwiningMap T.toRepresentation (indRep H ρ) :=
          { toLinearMap := Φ.toLinearMap.comp T.toSubmodule.subtype
            isIntertwining' := fun g => by
              apply LinearMap.ext; intro t
              exact LinearMap.congr_fun (Φ.isIntertwining' g) t.1 }
        have hΦT : ΦT ≠ 0 := by
          intro h0; apply hΦ
          apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro w
          obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : w ∈ _)
          have h1 : Φ u = 0 := LinearMap.congr_fun (congr_arg Representation.IntertwiningMap.toLinearMap hΦU) ⟨u, hu⟩
          have h2 : Φ t = 0 := LinearMap.congr_fun (congr_arg Representation.IntertwiningMap.toLinearMap h0) ⟨t, ht⟩
          change Φ (u + t) = 0
          rw [map_add, h1, h2, add_zero]
        exact ih (Module.finrank ℂ T.toSubmodule) hTlt T.toSubmodule T.toRepresentation rfl ΦT hΦT
  have hid : Representation.IntertwiningMap.id (indRep H ρ) ≠ 0 := by
    intro h0
    obtain ⟨v, w, hvw⟩ := hntInd
    have hv := LinearMap.congr_fun (congr_arg Representation.IntertwiningMap.toLinearMap h0) v
    have hw := LinearMap.congr_fun (congr_arg Representation.IntertwiningMap.toLinearMap h0) w
    exact hvw (hv.trans hw.symm)
  exact hstep (Module.finrank ℂ (IndSpace H ρ)) (IndSpace H ρ) (indRep H ρ) rfl
    (Representation.IntertwiningMap.id (indRep H ρ)) hid

/-- If `σ` is irreducible on `G`, `ρ` is finite-dimensional on `H ≤ G`, and there is a nonzero
`H`-intertwining map `Res_H σ → ρ`, then `finrank σ ≤ |G : H| * finrank ρ`. -/
theorem deg_le_index_mul_of_intertwining {G V W : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (H : Subgroup G) (ρ : Representation ℂ H V) (σ : Representation ℂ G W)
    (hσ : σ.IsIrreducible)
    (f : Representation.IntertwiningMap (σ.comp H.subtype) ρ) (hf : f ≠ 0) :
    Module.finrank ℂ W ≤ H.index * Module.finrank ℂ V := by
  let Φ : Representation.IntertwiningMap σ (indRep H ρ) := (frobenius_reciprocity_equiv H ρ σ).symm f
  have hΦ : Φ ≠ 0 := by
    intro h0; apply hf
    have := congr_arg (frobenius_reciprocity_equiv H ρ σ) h0
    simpa [Φ] using this
  have hinj : Function.Injective Φ := (Representation.IsIrreducible.injective_or_eq_zero Φ).resolve_right hΦ
  rw [← finrank_indSpace H ρ]
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- Every irreducible complex representation `σ` of finite `G` has `dim σ ≤ Nat.card G`. -/
theorem irr_deg_le_card {G : Type*} [Group G] [Finite G] {d : ℕ}
    (σ : Representation ℂ G (Fin d → ℂ)) (hσ : σ.IsIrreducible) :
    d ≤ Nat.card G := by
  let ρ0 : Representation ℂ (⊥ : Subgroup G) (Fin 1 → ℂ) := Representation.trivial ℂ _ _
  have hd : 0 < d := isIrrChar_deg_pos hσ
  let f : Representation.IntertwiningMap (σ.comp (⊥ : Subgroup G).subtype) ρ0 :=
    { toLinearMap :=
        { toFun := fun v _ => v ⟨0, hd⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      isIntertwining' := fun h => by
        have h1 : h = 1 := Subtype.ext ((Subgroup.mem_bot).mp h.2)
        subst h1; apply LinearMap.ext; intro v; funext i; simp [ρ0] }
  have hf : f ≠ 0 := by
    intro h0
    have := LinearMap.congr_fun (congr_arg Representation.IntertwiningMap.toLinearMap h0)
      (Pi.single ⟨0, hd⟩ 1)
    have h1 := congr_fun this 0
    simp [f] at h1
  have hle := deg_le_index_mul_of_intertwining (⊥ : Subgroup G) ρ0 σ hσ f hf
  simpa [Subgroup.index_bot] using hle

theorem maxCharDeg_le_of_forall {G : Type*} [Group G] [Finite G] {B : ℕ}
    (h : ∀ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)), ρ.IsIrreducible → d ≤ B) :
    maxCharDeg G ≤ B := by
  unfold maxCharDeg
  refine csSup_le ?_ ?_
  · obtain ⟨d, ρ, hirr, _⟩ := isIrrChar_trivial G
    exact ⟨d, ρ, hirr⟩
  · rintro d ⟨ρ, hirr⟩
    exact h d ρ hirr

theorem le_maxCharDeg_of_isIrr {G : Type*} [Group G] [Finite G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) (hirr : ρ.IsIrreducible) :
    d ≤ maxCharDeg G := by
  unfold maxCharDeg
  refine le_csSup ?_ ⟨ρ, hirr⟩
  exact ⟨Nat.card G, by rintro k ⟨σ, hσ⟩; exact irr_deg_le_card σ hσ⟩

theorem exists_isIrr_of_maxCharDeg {G : Type*} [Group G] [Finite G] :
    ∃ ρ : Representation ℂ G (Fin (maxCharDeg G) → ℂ), ρ.IsIrreducible := by
  have hne : {d : ℕ | ∃ ρ : Representation ℂ G (Fin d → ℂ), ρ.IsIrreducible}.Nonempty := by
    obtain ⟨d, ρ, hirr, _⟩ := isIrrChar_trivial G
    exact ⟨d, ρ, hirr⟩
  have hbdd : BddAbove {d : ℕ | ∃ ρ : Representation ℂ G (Fin d → ℂ), ρ.IsIrreducible} :=
    ⟨Nat.card G, by rintro k ⟨σ, hσ⟩; exact irr_deg_le_card σ hσ⟩
  exact Nat.sSup_mem hne hbdd

theorem maxCharDeg_eq_one_of_comm {G : Type*} [Group G] [Finite G] [IsMulCommutative G] :
    maxCharDeg G = 1 := by
  apply le_antisymm
  · refine maxCharDeg_le_of_forall fun d ρ hirr => ?_
    have h1 := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (ρ := ρ)
    simpa using le_of_eq h1
  · obtain ⟨d, ρ, hirr, _⟩ := isIrrChar_trivial G
    exact (Nat.succ_le_of_lt (isIrrChar_deg_pos hirr)).trans (le_maxCharDeg_of_isIrr ρ hirr)

/-- If `A ≤ G` is abelian, then `b(G) ≤ |G : A|`. -/
theorem maxCharDeg_le_index_of_comm {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [IsMulCommutative A] :
    maxCharDeg G ≤ A.index := by
  refine maxCharDeg_le_of_forall fun d σ hσ => ?_
  have hnt : Nontrivial (Fin d → ℂ) := nontrivial_of_isIrreducible hσ
  obtain ⟨U, hUirr⟩ := exists_irr_subrep_of_nontrivial (σ.comp A.subtype) hnt
  have : Nontrivial U.toSubmodule := nontrivial_of_isIrreducible hUirr
  obtain ⟨T, hsup, hinf⟩ := exists_isCompl_subrepresentation (σ.comp A.subtype) U
  let f := projOfCompl U T hsup hinf
  have hf : f ≠ 0 := by
    intro h0
    obtain ⟨u, hu0⟩ := exists_ne (0 : U.toSubmodule)
    have hval := projOfCompl_apply_mem U T hsup hinf u
    rw [show projOfCompl U T hsup hinf = f from rfl, h0] at hval
    exact hu0 hval.symm
  have hle := deg_le_index_mul_of_intertwining A U.toRepresentation σ hσ f hf
  have hU1 : Module.finrank ℂ U.toSubmodule = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (ρ := U.toRepresentation)
  simpa [hU1] using hle

/-- For any subgroup `M ≤ P` of a finite group `P`, `b(P) ≤ |P : M| · b(M)`. -/
theorem maxCharDeg_le_index_mul_maxCharDeg {P : Type*} [Group P] [Finite P]
    (M : Subgroup P) :
    maxCharDeg P ≤ M.index * maxCharDeg M := by
  refine maxCharDeg_le_of_forall fun d σ hσ => ?_
  have hnt : Nontrivial (Fin d → ℂ) := nontrivial_of_isIrreducible hσ
  obtain ⟨U, hUirr⟩ := exists_irr_subrep_of_nontrivial (σ.comp M.subtype) hnt
  have : Nontrivial U.toSubmodule := nontrivial_of_isIrreducible hUirr
  obtain ⟨T, hsup, hinf⟩ := exists_isCompl_subrepresentation (σ.comp M.subtype) U
  let f := projOfCompl U T hsup hinf
  have hf : f ≠ 0 := by
    intro h0
    obtain ⟨u, hu0⟩ := exists_ne (0 : U.toSubmodule)
    have hval := projOfCompl_apply_mem U T hsup hinf u
    rw [show projOfCompl U T hsup hinf = f from rfl, h0] at hval
    exact hu0 hval.symm
  have hle := deg_le_index_mul_of_intertwining M U.toRepresentation σ hσ f hf
  have hU_le : Module.finrank ℂ U.toSubmodule ≤ maxCharDeg M := by
    let dU := Module.finrank ℂ U.toSubmodule
    let e : U.toSubmodule ≃ₗ[ℂ] (Fin dU → ℂ) := (Module.finBasis ℂ U.toSubmodule).equivFun
    let ρ' : Representation ℂ M (Fin dU → ℂ) :=
      { toFun := fun m => e.toLinearMap.comp ((U.toRepresentation m).comp e.symm.toLinearMap)
        map_one' := by ext v; simp
        map_mul' := fun m₁ m₂ => by ext v; simp [map_mul] }
    let eqv : Representation.Equiv U.toRepresentation ρ' :=
      { toLinearEquiv := e, isIntertwining' := fun m => by ext v; simp [ρ'] }
    exact le_maxCharDeg_of_isIrr ρ' (isIrreducible_of_equiv eqv hUirr)
  calc d = Module.finrank ℂ (Fin d → ℂ) := by simp
    _ ≤ M.index * Module.finrank ℂ U.toSubmodule := hle
    _ ≤ M.index * maxCharDeg M := Nat.mul_le_mul_left _ hU_le

/-- Proof of Table 1 caption lower bound (`C25`): for any finite group `G` and normal abelian
subgroup `A ◁ G`, `A ≤ F(G)` and `|G : F(G)| · b(F(G)) ≤ |G : A|`. -/
theorem tab_1_normal_abelian_lower_bound_proved (G : Type) [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (hab : IsMulCommutative A) :
    A ≤ fittingSubgroup G ∧
    (fittingSubgroup G).index * maxCharDeg (fittingSubgroup G) ≤ A.index := by
  have hAnil : Group.IsNilpotent A := by
    let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := hab.is_comm.comm }
    infer_instance
  have hAF : A ≤ fittingSubgroup G := le_fittingSubgroup A
  refine ⟨hAF, ?_⟩
  let A_in : Subgroup (fittingSubgroup G) := A.subgroupOf (fittingSubgroup G)
  have hA_in_comm : IsMulCommutative A_in := by
    constructor; constructor
    intro x y
    apply Subtype.ext; apply Subtype.ext
    have := hab.is_comm.comm ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
    exact congr_arg (Subtype.val : A → G) this
  have hdeg : maxCharDeg (fittingSubgroup G) ≤ A_in.index :=
    maxCharDeg_le_index_of_comm A_in
  have hmul : (fittingSubgroup G).index * A_in.index = A.index := by
    have hrel : A_in.index = A.relIndex (fittingSubgroup G) := rfl
    rw [hrel, mul_comm]
    exact Subgroup.relIndex_mul_index hAF
  calc (fittingSubgroup G).index * maxCharDeg (fittingSubgroup G)
      ≤ (fittingSubgroup G).index * A_in.index := Nat.mul_le_mul_left _ hdeg
    _ = A.index := hmul

/-- Every nonabelian finite group has a nonlinear irreducible complex representation (`d ≥ 2`). -/
theorem exists_nonlinear_isIrr_of_not_comm {G : Type*} [Group G] [Finite G]
    (hnonab : ¬ IsMulCommutative G) :
    ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)), ρ.IsIrreducible ∧ 2 ≤ d := by
  by_contra hall
  push Not at hall
  have hcomm_rep : ∀ (n : ℕ) (W : Type _) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ G W), Module.finrank ℂ W = n →
      ∀ (x y : G) (w : W), τ (x * y) w = τ (y * x) w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ _ τ hdim x y w
      by_cases hn0 : n = 0
      · have hsub : Subsingleton W := Module.finrank_zero_iff.mp (hdim.trans hn0)
        exact Subsingleton.elim _ _
      · have hnt : Nontrivial W := (Module.finrank_pos_iff (R := ℂ)).mp (by omega)
        obtain ⟨U, hUirr⟩ := exists_irr_subrep_of_nontrivial τ hnt
        have hU1 : Module.finrank ℂ U.toSubmodule = 1 := by
          let dU := Module.finrank ℂ U.toSubmodule
          let e : U.toSubmodule ≃ₗ[ℂ] (Fin dU → ℂ) := (Module.finBasis ℂ U.toSubmodule).equivFun
          let ρ' : Representation ℂ G (Fin dU → ℂ) :=
            { toFun := fun g => e.toLinearMap.comp ((U.toRepresentation g).comp e.symm.toLinearMap)
              map_one' := by ext v; simp
              map_mul' := fun g h => by ext v; simp [map_mul] }
          let eqv : Representation.Equiv U.toRepresentation ρ' :=
            { toLinearEquiv := e, isIntertwining' := fun g => by ext v; simp [ρ'] }
          have hirr' : ρ'.IsIrreducible := isIrreducible_of_equiv eqv hUirr
          have hpos := isIrrChar_deg_pos hirr'
          have hlt := hall dU ρ' hirr'
          omega
        have hUcomm : ∀ u : U.toSubmodule, τ (x * y) u.1 = τ (y * x) u.1 := by
          intro u
          let b := Module.finBasisOfFinrankEq ℂ U.toSubmodule hU1
          let e1 : U.toSubmodule ≃ₗ[ℂ] ℂ := b.equivFun.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
          have h1 : ∀ (a b : U.toSubmodule →ₗ[ℂ] U.toSubmodule) (z : U.toSubmodule),
              a (b z) = b (a z) := by
            intro a b z
            apply e1.injective
            have ha : ∀ t, e1 (a t) = e1 (a (e1.symm 1)) * e1 t := by
              intro t
              have ht : t = e1 t • e1.symm 1 := by apply e1.injective; simp
              conv_lhs => rw [ht]
              rw [map_smul, map_smul, smul_eq_mul, mul_comm]
            have hb : ∀ t, e1 (b t) = e1 (b (e1.symm 1)) * e1 t := by
              intro t
              have ht : t = e1 t • e1.symm 1 := by apply e1.injective; simp
              conv_lhs => rw [ht]
              rw [map_smul, map_smul, smul_eq_mul, mul_comm]
            rw [ha (b z), hb z, hb (a z), ha z]; ring
          have hxy := congr_arg Subtype.val (h1 (U.toRepresentation x) (U.toRepresentation y) u)
          change τ x (τ y u.1) = τ y (τ x u.1) at hxy
          rw [map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, hxy]
        obtain ⟨T, hsup, hinf⟩ := exists_isCompl_subrepresentation τ U
        have hTlt : Module.finrank ℂ T.toSubmodule < n := by
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule T.toSubmodule
          rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hdim, hU1] at hsum
          omega
        obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : w ∈ _)
        have hTcomm : τ (x * y) t = τ (y * x) t := congr_arg Subtype.val
          (ih (Module.finrank ℂ T.toSubmodule) hTlt T.toSubmodule T.toRepresentation rfl x y ⟨t, ht⟩)
        rw [map_add, map_add, hUcomm ⟨u, hu⟩, hTcomm]
  let ρreg := indRep (⊥ : Subgroup G) (Representation.trivial ℂ (⊥ : Subgroup G) (Fin 1 → ℂ))
  apply hnonab
  constructor; constructor
  intro x y
  classical
  let f : IndSpace (⊥ : Subgroup G) (Representation.trivial ℂ (⊥ : Subgroup G) (Fin 1 → ℂ)) :=
    ⟨fun g _ => if g = x * y then (1 : ℂ) else 0, fun h g => by
      have h1 : h.1 = 1 := (Subgroup.mem_bot).mp h.2
      rw [h1, one_mul]; rfl⟩
  have hEq := hcomm_rep (Module.finrank ℂ _) _ ρreg rfl x y f
  have hev := congr_fun (congr_arg (fun z => z.1 1) hEq) 0
  have hL : ((ρreg (x * y) f).1 1) 0 = (if 1 * (x * y) = x * y then (1 : ℂ) else 0) := rfl
  have hR : ((ρreg (y * x) f).1 1) 0 = (if 1 * (y * x) = x * y then (1 : ℂ) else 0) := rfl
  rw [hL, hR] at hev
  simp only [one_mul, ↓reduceIte] at hev
  by_contra hne
  have hne' : y * x ≠ x * y := fun h => hne h.symm
  simp [hne'] at hev

end MoretoZeros.Proofs
