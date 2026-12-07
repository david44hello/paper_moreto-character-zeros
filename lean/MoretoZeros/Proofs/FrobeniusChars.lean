module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Defs.CharacterZeros
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Tactic

@[expose] public section

/-!
# Shared Semidirect-Product, Fitting-Subgroup, and Character-Theory Infrastructure

Common machinery used across all three Track B counterexample / frontier families:
- `Part2aSuzuki.lean` (`G_n^{(d)} = (A(d, τ) × 𝔽_{2^d}^n) ⋊ C_{2^d - 1}`)
- `Part2bPadic.lean` (`H_n = (R / 2^n R) ⋊ C_{62}`)
- `FrontierSkew.lean` (`ℱ_{d-1}(𝔽_{2^d}) ⋊ C_{2^d - 1}`)
-/

namespace MoretoZeros.Proofs

open MoretoZeros

/-- Canonical equivalence `(Q ⋊[φ] H) ≃ Q × H`. -/
def semidirectEquivProd {Q H : Type*} [Group Q] [Group H] (φ : H →* MulAut Q) :
    (Q ⋊[φ] H) ≃ Q × H where
  toFun g := (g.left, g.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

instance finite_semidirectProduct {Q H : Type*} [Group Q] [Group H]
    [Finite Q] [Finite H] (φ : H →* MulAut Q) : Finite (Q ⋊[φ] H) :=
  Finite.of_equiv (Q × H) (semidirectEquivProd φ).symm

/-! ### Part 1: Semidirect-Product Group Structure, Fitting Subgroup, Derived Length -/

/-- Index from exact subgroup cardinality product: `|K| * m = |G| → K.index = m`. -/
lemma index_eq_of_card_mul {G : Type*} [Group G] [Finite G] (K : Subgroup G) (m : ℕ)
    (h : Nat.card K * m = Nat.card G) : K.index = m := by
  have h1 : K.index * Nat.card K = Nat.card G := Subgroup.index_mul_card K
  have hpos : 0 < Nat.card K := Nat.card_pos
  have h2 : K.index * Nat.card K = m * Nat.card K := by linarith
  exact Nat.eq_of_mul_eq_mul_right hpos h2

/-- A semidirect product of two solvable groups is solvable. -/
lemma isSolvable_semidirectProduct {Q H : Type*} [Group Q] [Group H]
    (φ : H →* MulAut Q) [Group.IsSolvable Q] [Group.IsSolvable H] :
    Group.IsSolvable (Q ⋊[φ] H) := by
  let kerR := MonoidHom.ker (SemidirectProduct.rightHom (N := Q) (G := H) (φ := φ))
  have hker : Group.IsSolvable kerR := by
    let e : Q ≃* kerR :=
      { toFun := fun q => ⟨SemidirectProduct.inl q, rfl⟩
        invFun := fun x => x.1.left
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨q, h⟩, hx⟩ => by
          have hh : h = 1 := hx
          subst hh
          rfl
        map_mul' := fun q₁ q₂ => by
          apply Subtype.ext
          exact map_mul SemidirectProduct.inl q₁ q₂ }
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  have hquot : Group.IsSolvable ((Q ⋊[φ] H) ⧸ kerR) := by
    let f : (Q ⋊[φ] H) ⧸ kerR →* H :=
      QuotientGroup.lift kerR (SemidirectProduct.rightHom (N := Q) (G := H) (φ := φ))
        (fun _ hx => hx)
    have hf : Function.Injective f := by
      intro x y hxy
      induction x using QuotientGroup.induction_on with
      | H x =>
        induction y using QuotientGroup.induction_on with
        | H y =>
          rw [QuotientGroup.eq]
          change (x⁻¹ * y).right = 1
          have hr : x.right = y.right := hxy
          simp [hr]
    exact Group.isSolvable_of_ker_le_range (1 : Unit →* (Q ⋊[φ] H) ⧸ kerR) f (fun z hz => by
      have hz1 : z = 1 := hf (hz.trans (map_one f).symm)
      exact ⟨(), by rw [map_one, hz1]⟩)
  exact Group.isSolvable_of_ker_le_range kerR.subtype (QuotientGroup.mk' kerR) (by simp)

/-- For a finite `p`-group `Q` and finite `p'`-group `H` acting faithfully on `Q`,
the Fitting subgroup of `Q ⋊[φ] H` is precisely `MonoidHom.range SemidirectProduct.inl`. -/
lemma fittingSubgroup_semidirectProduct_eq_inl {p : ℕ} [Fact p.Prime]
    {Q H : Type*} [Group Q] [Finite Q] [Group H] [Finite H]
    (φ : H →* MulAut Q)
    (hQ : IsPGroup p Q) (hH : Nat.Coprime (Nat.card H) p) (hfaith : Function.Injective φ) :
    fittingSubgroup (Q ⋊[φ] H) = MonoidHom.range (SemidirectProduct.inl (N := Q) (G := H) (φ := φ)) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (Q ⋊[φ] H) := Fintype.ofFinite _
  set K := MonoidHom.range (SemidirectProduct.inl (N := Q) (G := H) (φ := φ))
  have hK_norm : K.Normal := by
    have heq : K = MonoidHom.ker (SemidirectProduct.rightHom (N := Q) (G := H) (φ := φ)) := by
      ext ⟨q, h⟩
      simp only [K, MonoidHom.mem_range, MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right]
      constructor
      · rintro ⟨q', hq'⟩
        simpa using congr_arg SemidirectProduct.right hq'.symm
      · intro hh
        exact ⟨q, by ext <;> simp [hh]⟩
    rw [heq]
    exact MonoidHom.normal_ker _
  have hK_nil : Group.IsNilpotent K := by
    have _ : Group.IsNilpotent Q := hQ.isNilpotent
    let e : Q ≃* K :=
      { toFun := fun q => ⟨SemidirectProduct.inl q, ⟨q, rfl⟩⟩
        invFun := fun x => x.1.left
        left_inv := fun _ => rfl
        right_inv := fun x => by
          rcases x with ⟨g, q, hq⟩
          apply Subtype.ext
          change SemidirectProduct.inl g.left = g
          rw [← hq]; rfl
        map_mul' := fun q₁ q₂ => by
          apply Subtype.ext
          exact map_mul SemidirectProduct.inl q₁ q₂ }
    exact Group.nilpotent_of_surjective e.toMonoidHom e.surjective
  apply le_antisymm
  · refine sSup_le fun N ⟨hNnorm, hNnil⟩ => ?_
    have _ : Group.IsNilpotent N := hNnil
    intro g hg
    obtain ⟨k, hcardQ⟩ := IsPGroup.iff_card.mp hQ
    have hcopQH : Nat.Coprime (Nat.card H) (Nat.card Q) := by
      rw [hcardQ]
      exact hH.pow_right k
    let g0 : Q ⋊[φ] H := g ^ (Nat.card Q)
    have hg0N : g0 ∈ N := N.pow_mem hg (Nat.card Q)
    have hcardG : Nat.card (Q ⋊[φ] H) = Nat.card Q * Nat.card H := by
      rw [Nat.card_congr (semidirectEquivProd φ), Nat.card_prod]
    have hord_g0 : Nat.Coprime (orderOf g0) p := by
      have hdvd : orderOf g ∣ Nat.card (Q ⋊[φ] H) := orderOf_dvd_natCard g
      rw [hcardG] at hdvd
      have hdvd2 : orderOf g0 ∣ Nat.card H := by
        rw [orderOf_dvd_iff_pow_eq_one]
        change (g ^ Nat.card Q) ^ Nat.card H = 1
        rw [← pow_mul]
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd
      exact hH.coprime_dvd_left hdvd2
    have hpow_cardQ : ∀ q : Q, q ^ Nat.card Q = 1 := fun q => by
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hcomm_inl : ∀ x : Q, g0 * SemidirectProduct.inl x * g0⁻¹ = SemidirectProduct.inl x := by
      intro x
      set c := (SemidirectProduct.inl (N := Q) (G := H) (φ := φ) x)⁻¹ *
        (g0 * SemidirectProduct.inl x * g0⁻¹)
      have hcK : c ∈ K :=
        K.mul_mem (K.inv_mem ⟨x, rfl⟩) (hK_norm.conj_mem _ ⟨x, rfl⟩ g0)
      have hcN : c ∈ N := by
        have h1 : (SemidirectProduct.inl (N := Q) (G := H) (φ := φ) x)⁻¹ * g0 *
            SemidirectProduct.inl x ∈ N := by
          have := hNnorm.conj_mem g0 hg0N (SemidirectProduct.inl x)⁻¹
          simpa [inv_inv, mul_assoc] using this
        have h2 : c = ((SemidirectProduct.inl x)⁻¹ * g0 * SemidirectProduct.inl x) * g0⁻¹ := by
          simp only [c, mul_assoc]
        rw [h2]
        exact N.mul_mem h1 (N.inv_mem hg0N)
      have hc_pow : c ^ (Nat.card Q) = 1 := by
        rcases hcK with ⟨q, hq⟩
        rw [← hq, ← map_pow, hpow_cardQ q, map_one]
      have hord_c : orderOf c ∣ p ^ k := by
        rw [← hcardQ]
        exact orderOf_dvd_iff_pow_eq_one.mpr hc_pow
      have hcop_gc : Nat.Coprime (orderOf (⟨g0, hg0N⟩ : N)) (orderOf (⟨c, hcN⟩ : N)) := by
        rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk]
        exact (hord_g0.pow_right k).coprime_dvd_right hord_c
      have hgc_comm : Commute g0 c := by
        have h := Group.IsNilpotent.commute_of_orderOf_coprime hcop_gc
        exact congr_arg Subtype.val h
      have hconj_step : g0 * SemidirectProduct.inl x * g0⁻¹ = SemidirectProduct.inl x * c := by
        simp [c, mul_assoc]
      have hconj_pow : ∀ m : ℕ, g0 ^ m * SemidirectProduct.inl x * (g0 ^ m)⁻¹ =
          SemidirectProduct.inl x * c ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          calc g0 ^ (m + 1) * SemidirectProduct.inl x * (g0 ^ (m + 1))⁻¹
              = g0 * (g0 ^ m * SemidirectProduct.inl x * (g0 ^ m)⁻¹) * g0⁻¹ := by
                rw [pow_succ', mul_inv_rev]; group
            _ = g0 * (SemidirectProduct.inl x * c ^ m) * g0⁻¹ := by rw [ih]
            _ = (g0 * SemidirectProduct.inl x * g0⁻¹) * (g0 * c ^ m * g0⁻¹) := by group
            _ = (SemidirectProduct.inl x * c) * (c ^ m) := by
                rw [hconj_step, (hgc_comm.pow_right m).eq, mul_inv_cancel_right]
            _ = SemidirectProduct.inl x * c ^ (m + 1) := by rw [pow_succ', mul_assoc]
      have hcr : c ^ (orderOf g0) = 1 := by
        have h := hconj_pow (orderOf g0)
        rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at h
        exact mul_left_cancel (h.symm.trans (mul_one _).symm)
      have hc1 : c = 1 := by
        have h1 : orderOf c ∣ orderOf g0 := orderOf_dvd_iff_pow_eq_one.mpr hcr
        have h2 : Nat.Coprime (orderOf g0) (orderOf c) :=
          (hord_g0.pow_right k).coprime_dvd_right hord_c
        have h3 : orderOf c = 1 := Nat.eq_one_of_dvd_coprimes h2.symm (dvd_refl _) h1
        exact orderOf_eq_one_iff.mp h3
      rw [hconj_step, hc1, mul_one]
    have hphi : φ g0.right = MulAut.conj g0.left⁻¹ := by
      ext x
      have h2 : g0 * SemidirectProduct.inl x = SemidirectProduct.inl x * g0 :=
        eq_mul_of_mul_inv_eq (hcomm_inl x)
      have h3 := congr_arg SemidirectProduct.left h2
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] at h3
      rw [MulAut.conj_apply, inv_inv]
      calc φ g0.right x = g0.left⁻¹ * (g0.left * φ g0.right x) := by group
        _ = g0.left⁻¹ * (x * g0.left) := by rw [h3]
        _ = g0.left⁻¹ * x * g0.left := by group
    have hphi_pow : φ (g0.right ^ Nat.card Q) = 1 := by
      rw [map_pow, hphi, ← map_pow, hpow_cardQ g0.left⁻¹, map_one]
    have hg0r_pow : g0.right ^ Nat.card Q = 1 := hfaith (hphi_pow.trans (map_one φ).symm)
    have hg0r : g0.right = 1 := by
      have hdvd1 : orderOf g0.right ∣ Nat.card Q := orderOf_dvd_iff_pow_eq_one.mpr hg0r_pow
      have hdvd2 : orderOf g0.right ∣ Nat.card H := orderOf_dvd_natCard g0.right
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcopQH hdvd2 hdvd1)
    have hgr_pow : g.right ^ Nat.card Q = 1 := by
      have : g0.right = g.right ^ Nat.card Q := by
        change (SemidirectProduct.rightHom (g ^ Nat.card Q)) = g.right ^ Nat.card Q
        rw [map_pow]; rfl
      rw [← this, hg0r]
    have hgr : g.right = 1 := by
      have hdvd1 : orderOf g.right ∣ Nat.card Q := orderOf_dvd_iff_pow_eq_one.mpr hgr_pow
      have hdvd2 : orderOf g.right ∣ Nat.card H := orderOf_dvd_natCard g.right
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcopQH hdvd2 hdvd1)
    exact ⟨g.left, by ext <;> simp [hgr]⟩
  · exact le_sSup ⟨hK_norm, hK_nil⟩

/-- Derived length is invariant under group isomorphism. -/
lemma derivedLength_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    derivedLength G = derivedLength H := by
  have hser : ∀ n : ℕ, derivedSeries H n = (derivedSeries G n).map e.toMonoidHom := by
    intro n
    induction n with
    | zero =>
      simp only [derivedSeries_zero]
      exact (Subgroup.map_top_of_surjective e.toMonoidHom e.surjective).symm
    | succ n ih =>
      simp only [derivedSeries_succ, ih, Subgroup.map_commutator]
  have hset : {d : ℕ | derivedSeries G d = ⊥} = {d : ℕ | derivedSeries H d = ⊥} := by
    ext d
    change derivedSeries G d = ⊥ ↔ derivedSeries H d = ⊥
    rw [hser d]
    constructor
    · intro h; rw [h, Subgroup.map_bot]
    · intro h
      ext x
      simp only [Subgroup.mem_bot]
      constructor
      · intro hx
        have : e x ∈ (derivedSeries G d).map e.toMonoidHom := ⟨x, hx, rfl⟩
        rw [h, Subgroup.mem_bot] at this
        exact e.injective (this.trans (map_one e).symm)
      · rintro rfl; exact Subgroup.one_mem _
  simp only [derivedLength, hset]

/-- Exact derived length criterion when `derivedSeries G n = ⊥` and `derivedSeries G (n - 1) ≠ ⊥`. -/
lemma derivedLength_eq_of_derivedSeries {G : Type*} [Group G] {n : ℕ} (hn : 1 ≤ n)
    (hbot : derivedSeries G n = ⊥) (hne : derivedSeries G (n - 1) ≠ ⊥) :
    derivedLength G = n := by
  apply le_antisymm
  · exact Nat.sInf_le hbot
  · apply le_csInf ⟨n, hbot⟩
    intro d hd
    by_contra hlt
    push Not at hlt
    have hle : d ≤ n - 1 := by omega
    have hanti : derivedSeries G (n - 1) ≤ derivedSeries G d := derivedSeries_antitone (G := G) hle
    rw [hd] at hanti
    exact hne (le_bot_iff.mp hanti)

/-! ### Part 2: Finite-Dimensional Complex Representation & Character Helpers -/

/-- Any finite-dimensional irreducible complex representation produces an `IsIrrChar`. -/
lemma sd_isIrrChar_of_rep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hirr : ρ.IsIrreducible) :
    IsIrrChar ρ.character := by
  let b := Module.finBasis ℂ V
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := b.equivFun
  let σ : Representation ℂ G (Fin (Module.finrank ℂ V) → ℂ) :=
    { toFun := fun g => e.toLinearMap ∘ₗ (ρ g) ∘ₗ e.symm.toLinearMap
      map_one' := by
        apply LinearMap.ext; intro v; simp
      map_mul' := fun g₁ g₂ => by
        apply LinearMap.ext; intro v; simp }
  let eqv : ρ.Equiv σ :=
    Representation.Equiv.mk e fun g => by
      apply LinearMap.ext; intro v; simp [σ]
  have hchar : ρ.character = σ.character := Representation.char_iso eqv
  have hirrσ : σ.IsIrreducible := by
    let oiso : Subrepresentation σ ≃o Subrepresentation ρ :=
      { toFun := fun W =>
          { toSubmodule := W.toSubmodule.comap e.toLinearMap
            apply_mem_toSubmodule := fun g v hv => by
              have h := W.apply_mem_toSubmodule g hv
              simpa [σ] using h }
        invFun := fun W =>
          { toSubmodule := W.toSubmodule.map e.toLinearMap
            apply_mem_toSubmodule := fun g v hv => by
              rcases hv with ⟨w, hw, rfl⟩
              exact ⟨ρ g w, W.apply_mem_toSubmodule g hw, by simp [σ]⟩ }
        left_inv := fun W => by
          apply Subrepresentation.toSubmodule_injective
          exact Submodule.map_comap_eq_of_surjective e.surjective _
        right_inv := fun W => by
          apply Subrepresentation.toSubmodule_injective
          exact Submodule.comap_map_eq_of_injective e.injective _
        map_rel_iff' := fun {W₁ W₂} => by
          change W₁.toSubmodule.comap e.toLinearMap ≤ W₂.toSubmodule.comap e.toLinearMap ↔
            W₁.toSubmodule ≤ W₂.toSubmodule
          exact Submodule.comap_le_comap_iff_of_surjective e.surjective }
    exact OrderIso.isSimpleOrder oiso
  exact ⟨Module.finrank ℂ V, σ, hirrσ, hchar⟩

/-- Character norm-1 irreducibility criterion for complex representations of finite groups. -/
lemma isIrreducible_of_char_norm_one {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)
    (hnorm : ∑ g : G, ρ.character g * ρ.character g⁻¹ = (Nat.card G : ℂ)) :
    ρ.IsIrreducible := by
  have hcard_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard_ne
  have _ : NeZero (Nat.card G : ℂ) := ⟨hcard_ne⟩
  have hfin : Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 1 := by
    have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
    rw [hnorm, inv_mul_cancel₀ hcard_ne] at h
    exact Nat.cast_injective (R := ℂ) (by simpa using h.symm)
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have _ : Subsingleton V := hsub
    have _ : Subsingleton (Representation.IntertwiningMap ρ ρ) :=
      ⟨fun f g => Representation.IntertwiningMap.ext (Subsingleton.elim _ _)⟩
    have : Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  have _ : Nontrivial V := hnt
  have hnt_sub : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun hbt => ?_⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have : v ∈ (⊥ : Subrepresentation ρ) := by rw [hbt]; trivial
    exact hv this
  have hid_ne : Representation.IntertwiningMap.id ρ ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have : (Representation.IntertwiningMap.id ρ) v = 0 := by rw [h0]; rfl
    exact hv this
  refine @IsSimpleOrder.mk (Subrepresentation ρ) _ _ hnt_sub (fun W => ?_)
  obtain ⟨q, hcompl⟩ := MonoidAlgebra.Submodule.exists_isCompl W.asSubmodule
  let proj_mod : ρ.asModule →ₗ[MonoidAlgebra ℂ G] ρ.asModule :=
    W.asSubmodule.subtype.comp (Submodule.projectionOnto W.asSubmodule q hcompl)
  let proj : Representation.IntertwiningMap ρ ρ :=
    (Representation.IntertwiningMap.equivLinearMapAsModule ρ ρ).symm proj_mod
  have hspan : ∀ f : Representation.IntertwiningMap ρ ρ,
      ∃ c : ℂ, f = c • Representation.IntertwiningMap.id ρ := by
    intro f
    have hlin : ¬ LinearIndependent ℂ ![Representation.IntertwiningMap.id ρ, f] := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      simp [hfin] at hle
    rw [Fintype.not_linearIndependent_iff] at hlin
    obtain ⟨g, hsum, i, hi⟩ := hlin
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    by_cases hg1 : g 1 = 0
    · rw [hg1, zero_smul, add_zero] at hsum
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hid_ne
      fin_cases i
      · exact absurd hg0 hi
      · exact absurd hg1 hi
    · refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
      have h1 : g 1 • f = -(g 0 • Representation.IntertwiningMap.id ρ) :=
        eq_neg_of_add_eq_zero_right hsum
      have h2 : f = (g 1)⁻¹ • (-(g 0 • Representation.IntertwiningMap.id ρ)) := by
        rw [← h1, inv_smul_smul₀ hg1]
      rw [h2, smul_neg, smul_smul, neg_mul, neg_smul]
  obtain ⟨c, hc⟩ := hspan proj
  have hidem : ∀ v : V, proj (proj v) = proj v := by
    intro v
    change proj_mod (proj_mod v) = proj_mod v
    simp only [proj_mod, LinearMap.comp_apply, Submodule.coe_subtype]
    exact congr_arg Subtype.val
      (Submodule.projectionOnto_apply_left hcompl
        ⟨_, (Submodule.projectionOnto W.asSubmodule q hcompl v).2⟩)
  have hc_sq : c * c = c := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 := hidem v
    rw [hc] at h1
    change c • (c • v) = c • v at h1
    rw [smul_smul, ← sub_eq_zero, ← sub_smul] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hv)
  have hc_cases : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by linear_combination hc_sq
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hc_cases with rfl | rfl
  · left
    apply Subrepresentation.toSubmodule_injective
    ext v
    change v ∈ W.toSubmodule ↔ v = 0
    constructor
    · intro hv
      have h1 : proj v = v := by
        change proj_mod v = v
        simp only [proj_mod]
        exact congr_arg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨v, hv⟩)
      rw [hc] at h1
      change (0 : ℂ) • v = v at h1
      rw [zero_smul] at h1
      exact h1.symm
    · rintro rfl; exact W.toSubmodule.zero_mem
  · right
    apply Subrepresentation.toSubmodule_injective
    ext v
    change v ∈ W.toSubmodule ↔ True
    refine iff_true_intro ?_
    have h1 : proj v ∈ W.asSubmodule := (Submodule.projectionOnto W.asSubmodule q hcompl v).2
    rw [hc] at h1
    change (1 : ℂ) • v ∈ W.asSubmodule at h1
    rwa [one_smul] at h1

/-- Character norm-1 criterion yielding `IsIrrChar`. -/
lemma isIrrChar_of_char_norm_one {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V)
    (hnorm : ∑ g : G, ρ.character g * ρ.character g⁻¹ = (Nat.card G : ℂ)) :
    IsIrrChar ρ.character :=
  sd_isIrrChar_of_rep ρ (isIrreducible_of_char_norm_one ρ hnorm)

/-- Any multiplicative homomorphism `λ : G →* ℂˣ` gives an irreducible linear character. -/
lemma isIrrChar_of_mulHom {G : Type*} [Group G] [Finite G] (lam : G →* ℂˣ) :
    IsIrrChar (fun g => (lam g : ℂ)) := by
  let _ : Fintype G := Fintype.ofFinite G
  let ρ : Representation ℂ G (Fin 1 → ℂ) :=
    { toFun := fun g => (lam g : ℂ) • (1 : Module.End ℂ (Fin 1 → ℂ))
      map_one' := by simp
      map_mul' := fun g₁ g₂ => by
        apply LinearMap.ext; intro v
        simp [smul_smul, mul_comm] }
  have hchar : ∀ g : G, ρ.character g = (lam g : ℂ) := by
    intro g
    simp [Representation.character, ρ, Module.End.one_eq_id, LinearMap.trace_id]
  have hnorm : ∑ g : G, ρ.character g * ρ.character g⁻¹ = (Nat.card G : ℂ) := by
    simp_rw [hchar, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    simp [Nat.card_eq_fintype_card]
  have h := isIrrChar_of_char_norm_one ρ hnorm
  have hfun : ρ.character = fun g => (lam g : ℂ) := funext hchar
  rwa [hfun] at h

/-- An irreducible character is a class function. -/
lemma sd_isIrrChar_char_conj {G : Type*} [Group G] {χ : G → ℂ} (hχ : IsIrrChar χ) (g h : G) :
    χ (h * g * h⁻¹) = χ g := by
  rcases hχ with ⟨d, ρ, _, rfl⟩
  exact ρ.char_conj g h

/-- If `χ` is irreducible and `χ 1 = 1`, then `χ` is a multiplicative homomorphism into `ℂˣ`
and never vanishes. -/
lemma isIrrChar_linear_mul {G : Type*} [Group G] {χ : G → ℂ} (hχ : IsIrrChar χ) (h1 : χ 1 = 1) :
    (∀ g h : G, χ (g * h) = χ g * χ h) ∧ (∀ g : G, χ g ≠ 0) := by
  rcases hχ with ⟨d, ρ, _, rfl⟩
  have hd : d = 1 := by
    have hc := ρ.char_one
    rw [Module.finrank_fin_fun] at hc
    exact Nat.cast_injective (R := ℂ) (by simpa [hc] using h1)
  subst hd
  have hval : ∀ g : G, ρ.character g = ρ g (fun _ => 1) 0 := by
    intro g
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 1))]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one, LinearMap.toMatrix_apply,
      Pi.basisFun_repr, Pi.basisFun_apply]
    have hsingle : (Pi.single (0 : Fin 1) (1 : ℂ)) = (fun _ : Fin 1 => (1 : ℂ)) := by
      ext i; fin_cases i; simp
    rw [hsingle]
  have hlin : ∀ g : G, ∀ v : Fin 1 → ℂ, ρ g v = (ρ.character g) • v := by
    intro g v
    ext i; fin_cases i
    have hv : v = v 0 • (fun _ : Fin 1 => (1 : ℂ)) := by
      ext j; fin_cases j; simp
    conv_lhs => rw [hv]
    rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    change v 0 * ρ g (fun _ => 1) 0 = ρ.character g * v 0
    rw [← hval g, mul_comm]
  have hmul : ∀ g h : G, ρ.character (g * h) = ρ.character g * ρ.character h := by
    intro g h
    have h2 : ρ (g * h) (fun _ => 1) 0 = (ρ g (ρ h (fun _ => 1))) 0 := by simp
    rw [hval, h2, hlin h, map_smul, hlin g]
    simp [mul_comm]
  refine ⟨hmul, fun g hg => ?_⟩
  have hprod := hmul g g⁻¹
  rw [mul_inv_cancel, h1, hg, zero_mul] at hprod
  exact one_ne_zero hprod

/-- Every irreducible character of a finite abelian group has degree 1. -/
lemma isIrrChar_abelian_one {G : Type*} [Group G] [IsMulCommutative G]
    {χ : G → ℂ} (hχ : IsIrrChar χ) : χ 1 = 1 := by
  rcases hχ with ⟨d, ρ, hirr, rfl⟩
  have _ : ρ.IsIrreducible := hirr
  rw [ρ.char_one, Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ, Nat.cast_one]

/-- Schur's lemma on the center: every central element acts as a root-of-unity scalar. -/
lemma isIrreducible_central_scalar {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] {z : G} (hz : z ∈ Subgroup.center G) :
    ∃ c : ℂ, ρ z = c • (1 : Module.End ℂ V) ∧ c ^ (orderOf z) = 1 ∧ c ≠ 0 := by
  let f : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := ρ z
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro v
        change ρ z (ρ g v) = ρ g (ρ z v)
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
          (Subgroup.mem_center_iff.mp hz g).symm] }
  have hbij := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)
  obtain ⟨c, hc⟩ := hbij.2 f
  have hρz : ρ z = c • (1 : Module.End ℂ V) := by
    have h1 := congr_arg Representation.IntertwiningMap.toLinearMap hc
    apply LinearMap.ext; intro v
    have h2 := congr_arg (fun l : V →ₗ[ℂ] V => l v) h1
    simpa [f, Algebra.algebraMap_eq_smul_one] using h2.symm
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have _ : Subsingleton V := hsub
    have _ : Subsingleton (Subrepresentation ρ) :=
      ⟨fun A B => Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)⟩
    exact bot_ne_top (Subsingleton.elim (⊥ : Subrepresentation ρ) ⊤)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hpow : ∀ n : ℕ, ρ (z ^ n) v = c ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, hρz, LinearMap.smul_apply,
        Module.End.one_apply, smul_smul, pow_succ']
  have hcpow : c ^ orderOf z = 1 := by
    have h1 := hpow (orderOf z)
    rw [pow_orderOf_eq_one, map_one, Module.End.one_apply] at h1
    have h2 : (c ^ orderOf z - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv)
  have hcne : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (orderOf_pos z).ne'] at hcpow
    exact zero_ne_one hcpow
  exact ⟨c, hρz, hcpow, hcne⟩

/-- Commutator vanishing: if `ρ` acts as scalar `c ≠ 1` on `z`, and `h * g * h⁻¹ = g * z`,
then `ρ.character g = 0`. -/
lemma char_eq_zero_of_conj_mul_scalar {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) {g h z : G} {c : ℂ}
    (hconj : h * g * h⁻¹ = g * z) (hρz : ρ z = c • (1 : Module.End ℂ V)) (hc : c ≠ 1) :
    ρ.character g = 0 := by
  have h1 : ρ.character g = ρ.character (g * z) := by
    rw [← hconj, ρ.char_conj]
  have h2 : ρ.character (g * z) = c * ρ.character g := by
    simp only [Representation.character, map_mul, hρz, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
  rw [h2] at h1
  have h3 : (c - 1) * ρ.character g = 0 := by linear_combination h1.symm
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hc)

/-- Decompose any finite-dimensional complex representation of a finite group into a finite list
of irreducible representations whose characters sum to its character. -/
lemma exists_irred_list_char_sum {Q V : Type*} [Group Q] [Finite Q]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Q V) :
    ∃ (l : List (Σ (d : ℕ), {σ : Representation ℂ Q (Fin d → ℂ) // σ.IsIrreducible})),
      ∀ q : Q, ρ.character q = (l.map fun x => x.2.1.character q).sum := by
  have _ : NeZero (Nat.card Q : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hmain : ∀ n : ℕ, ∀ (W : Type _) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ Q W), Module.finrank ℂ W = n →
      ∃ (l : List (Σ (d : ℕ), {σ : Representation ℂ Q (Fin d → ℂ) // σ.IsIrreducible})),
        ∀ q : Q, τ.character q = (l.map fun x => x.2.1.character q).sum := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ _ τ hdim
      by_cases h0 : n = 0
      · subst h0
        have _ : Subsingleton W := Module.finrank_zero_iff.mp hdim
        refine ⟨[], fun q => ?_⟩
        simp only [List.map_nil, List.sum_nil, Representation.character]
        have : τ q = 0 := Subsingleton.elim _ _
        rw [this, map_zero]
      · have hex_pos : ∃ k : ℕ, 0 < k ∧ ∃ U : Subrepresentation τ, Module.finrank ℂ U.toSubmodule = k := by
          refine ⟨n, Nat.pos_of_ne_zero h0, ⊤, ?_⟩
          rw [← hdim]
          exact LinearEquiv.finrank_eq Submodule.topEquiv
        classical
        let m := Nat.find hex_pos
        obtain ⟨hm_pos, U, hU_dim⟩ := Nat.find_spec hex_pos
        have hU_irr : U.toRepresentation.IsIrreducible := by
          have hnt : Nontrivial U.toSubmodule := Module.finrank_pos_iff.mp (hU_dim.symm ▸ hm_pos)
          have hnt_sub : Nontrivial (Subrepresentation U.toRepresentation) := by
            refine ⟨⊥, ⊤, fun hbt => ?_⟩
            obtain ⟨u, hu⟩ := exists_ne (0 : U.toSubmodule)
            have : u ∈ (⊥ : Subrepresentation U.toRepresentation) := by rw [hbt]; trivial
            exact hu this
          refine @IsSimpleOrder.mk (Subrepresentation U.toRepresentation) _ _ hnt_sub (fun S => ?_)
          by_cases hS0 : S = ⊥
          · exact Or.inl hS0
          · right
            let S' : Subrepresentation τ :=
              { toSubmodule := S.toSubmodule.map U.toSubmodule.subtype
                apply_mem_toSubmodule := fun q v hv => by
                  rcases hv with ⟨⟨u, hu⟩, huS, rfl⟩
                  exact ⟨⟨τ q u, U.apply_mem_toSubmodule q hu⟩,
                    S.apply_mem_toSubmodule q huS, rfl⟩ }
            have hS'_dim : Module.finrank ℂ S'.toSubmodule = Module.finrank ℂ S.toSubmodule :=
              Submodule.finrank_map_subtype_eq U.toSubmodule S.toSubmodule
            have hS_pos : 0 < Module.finrank ℂ S.toSubmodule := by
              rw [Module.finrank_pos_iff]
              by_contra hsub
              rw [not_nontrivial_iff_subsingleton] at hsub
              have _ : Subsingleton S.toSubmodule := hsub
              apply hS0
              apply Subrepresentation.toSubmodule_injective
              ext x
              change x ∈ S.toSubmodule ↔ x = 0
              constructor
              · intro hx
                have : (⟨x, hx⟩ : S.toSubmodule) = 0 := Subsingleton.elim _ _
                exact congr_arg Subtype.val this
              · rintro rfl; exact S.toSubmodule.zero_mem
            have hge : m ≤ Module.finrank ℂ S.toSubmodule := by
              rw [← hS'_dim]
              exact Nat.find_min' hex_pos ⟨hS'_dim.symm ▸ hS_pos, S', rfl⟩
            have hle : Module.finrank ℂ S.toSubmodule ≤ m := by
              change Module.finrank ℂ S.toSubmodule ≤ Nat.find hex_pos
              rw [← hU_dim]
              exact Submodule.finrank_le S.toSubmodule
            have heq_dim : Module.finrank ℂ S.toSubmodule = Module.finrank ℂ U.toSubmodule := by
              omega
            apply Subrepresentation.toSubmodule_injective
            exact Submodule.eq_top_of_finrank_eq heq_dim
        obtain ⟨U'_mod, hcompl⟩ := MonoidAlgebra.Submodule.exists_isCompl U.asSubmodule
        let U' : Subrepresentation τ := Subrepresentation.ofSubmodule' U'_mod
        have hcompl_sub : IsCompl U.toSubmodule U'.toSubmodule := by
          constructor
          · rw [disjoint_iff]
            ext v
            simp only [Submodule.mem_inf, Submodule.mem_bot]
            constructor
            · rintro ⟨h1, h2⟩
              have hv : v ∈ U.asSubmodule ⊓ U'_mod := ⟨h1, h2⟩
              rw [hcompl.disjoint.eq_bot] at hv
              exact hv
            · rintro rfl; exact ⟨U.toSubmodule.zero_mem, U'.toSubmodule.zero_mem⟩
          · rw [codisjoint_iff]
            ext v
            simp only [Submodule.mem_top, iff_true]
            have hv : v ∈ (U.asSubmodule ⊔ U'_mod : Submodule (MonoidAlgebra ℂ Q) τ.asModule) := by
              rw [hcompl.codisjoint.eq_top]; trivial
            rcases (Submodule.mem_sup (p := U.asSubmodule) (p' := U'_mod)).mp hv with
              ⟨a, ha, b, hb, hab⟩
            exact Submodule.mem_sup.mpr ⟨a, ha, b, hb, hab⟩
        let ρprod : Representation ℂ Q (U.toSubmodule × U'.toSubmodule) :=
          { toFun := fun q => LinearMap.prodMap (U.toRepresentation q) (U'.toRepresentation q)
            map_one' := by
              apply LinearMap.ext; rintro ⟨u, u'⟩; simp
            map_mul' := fun q₁ q₂ => by
              apply LinearMap.ext; rintro ⟨u, u'⟩; simp }
        let eqv_lin := Submodule.prodEquivOfIsCompl U.toSubmodule U'.toSubmodule hcompl_sub
        let eqv_rep : ρprod.Equiv τ :=
          Representation.Equiv.mk eqv_lin fun q => by
            apply LinearMap.ext; rintro ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩
            change (τ q u + τ q u' : W) = τ q (u + u')
            rw [map_add]
        have hchar_split : ∀ q : Q, τ.character q =
            U.toRepresentation.character q + U'.toRepresentation.character q := by
          intro q
          rw [← Representation.char_iso eqv_rep]
          exact LinearMap.trace_prodMap' (U.toRepresentation q) (U'.toRepresentation q)
        have hU'_dim : Module.finrank ℂ U'.toSubmodule < n := by
          have hsum := Submodule.finrank_add_eq_of_isCompl hcompl_sub
          omega
        obtain ⟨l', hl'⟩ := ih (Module.finrank ℂ U'.toSubmodule) hU'_dim U'.toSubmodule
          U'.toRepresentation rfl
        obtain ⟨dU, σU, hσU_irr, hσU_char⟩ := sd_isIrrChar_of_rep U.toRepresentation hU_irr
        refine ⟨⟨dU, ⟨σU, hσU_irr⟩⟩ :: l', fun q => ?_⟩
        simp only [List.map_cons, List.sum_cons, hchar_split q, hl' q, hσU_char]
  exact hmain (Module.finrank ℂ V) V ρ rfl

private lemma list_sum_mul_const (l : List ℂ) (c : ℂ) :
    l.sum * c = (l.map (· * c)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [add_mul, ih]

private lemma const_mul_list_sum (c : ℂ) (l : List ℂ) :
    c * l.sum = (l.map (c * ·)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [mul_add, ih]

private lemma finset_sum_list_sum {α : Type*} (s : Finset α) (l : List (α → ℂ)) :
    ∑ a ∈ s, (l.map (fun f => f a)).sum = (l.map (fun f => ∑ a ∈ s, f a)).sum := by
  induction l with
  | nil => simp
  | cons f tl ih => simp [Finset.sum_add_distrib, ih]

/-- Clifford restriction + Frobenius vanishing for `G = Q ⋊[φ] H` with `H` abelian. -/
theorem clifford_semidirectProduct {Q H : Type*} [Group Q] [Finite Q]
    [Group H] [Fintype H] [IsMulCommutative H] (φ : H →* MulAut Q)
    {χ : (Q ⋊[φ] H) → ℂ} (hχ : IsIrrChar χ) :
    (χ 1 = 1 ∧ ∀ g : Q ⋊[φ] H, χ g ≠ 0) ∨
    (χ 1 ≠ 1 ∧
      (∀ h : H, (∀ x : Q, φ h x = x → x = 1) → ∀ q : Q, χ ⟨q, h⟩ = 0) ∧
      ∃ (θ : Q → ℂ) (e : ℕ) (O : Finset (Q → ℂ)),
        IsIrrChar θ ∧ (∃ q : Q, θ q ≠ θ 1) ∧ 1 ≤ e ∧
        (∀ ψ : Q → ℂ, ψ ∈ O ↔ ∃ h : H, ψ = fun q : Q => θ (φ h q)) ∧
        (∀ q : Q, χ (SemidirectProduct.inl q) = (e : ℂ) * ∑ ψ ∈ O, ψ q) ∧
        ((∀ h : H, h ≠ 1 → ∀ x : Q, φ h x = x → x = 1) → e ^ 2 * O.card = Nat.card H)) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype (Q ⋊[φ] H) := Fintype.ofFinite _
  classical
  rcases hχ with ⟨d, ρ, hirr, rfl⟩
  have _ : ρ.IsIrreducible := hirr
  by_cases hlin : ρ.character 1 = 1
  · left
    exact ⟨hlin, (isIrrChar_linear_mul ⟨d, ρ, hirr, rfl⟩ hlin).2⟩
  · right
    have htriv_false : ¬ ∀ q : Q, ρ (SemidirectProduct.inl q) = 1 := by
      intro htriv
      let ρH : Representation ℂ H (Fin d → ℂ) := ρ.comp SemidirectProduct.inr
      have hρH_irr : ρH.IsIrreducible := by
        let oiso : Subrepresentation ρH ≃o Subrepresentation ρ :=
          { toFun := fun W =>
              { toSubmodule := W.toSubmodule
                apply_mem_toSubmodule := fun ⟨q, h⟩ v hv => by
                  have hsplit : (⟨q, h⟩ : Q ⋊[φ] H) =
                      SemidirectProduct.inl q * SemidirectProduct.inr h := by
                    ext <;> simp
                  rw [hsplit, map_mul, Module.End.mul_apply, htriv q, Module.End.one_apply]
                  exact W.apply_mem_toSubmodule h hv }
            invFun := fun W =>
              { toSubmodule := W.toSubmodule
                apply_mem_toSubmodule := fun h v hv =>
                  W.apply_mem_toSubmodule (SemidirectProduct.inr h) hv }
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_rel_iff' := Iff.rfl }
        exact OrderIso.isSimpleOrder oiso
      have _ : ρH.IsIrreducible := hρH_irr
      have hd1 : d = 1 := by
        have h := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρH
        simpa [Module.finrank_fin_fun] using h
      apply hlin
      rw [ρ.char_one, Module.finrank_fin_fun, hd1, Nat.cast_one]
    push Not at htriv_false
    obtain ⟨q₀, hq₀⟩ := htriv_false
    -- Step 1: V^Q = ⊥, so ∑ q, ρ (inl q) = 0.
    let VQ : Subrepresentation ρ :=
      { toSubmodule :=
          { carrier := {v | ∀ q : Q, ρ (SemidirectProduct.inl q) v = v}
            add_mem' := fun {a b} ha hb q => by rw [map_add, ha q, hb q]
            zero_mem' := fun q => map_zero _
            smul_mem' := fun c {a} ha q => by rw [map_smul, ha q] }
        apply_mem_toSubmodule := fun g v hv q => by
          have hconj : SemidirectProduct.inl q * g =
              g * SemidirectProduct.inl (φ g.right⁻¹ (g.left⁻¹ * q * g.left)) := by
            ext
            · simp [SemidirectProduct.mul_left, mul_assoc]
            · simp
          rw [← Module.End.mul_apply, ← map_mul, hconj, map_mul, Module.End.mul_apply, hv] }
    have hVQ_bot : VQ = ⊥ := by
      rcases (IsSimpleOrder.eq_bot_or_eq_top VQ) with hb | ht
      · exact hb
      · exfalso
        apply hq₀
        apply LinearMap.ext; intro v
        have hv : v ∈ VQ := by rw [ht]; trivial
        exact hv q₀
    have hsumQ : (∑ q : Q, ρ (SemidirectProduct.inl q)) = 0 := by
      apply LinearMap.ext; intro v
      have hmem : (∑ q : Q, ρ (SemidirectProduct.inl q)) v ∈ VQ := by
        intro q₁
        rw [LinearMap.sum_apply, map_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft q₁) _ _ fun q => ?_
        change ρ (SemidirectProduct.inl q₁) (ρ (SemidirectProduct.inl q) v) =
          ρ (SemidirectProduct.inl (q₁ * q)) v
        rw [← Module.End.mul_apply, ← map_mul, ← map_mul]
      rw [hVQ_bot] at hmem
      exact hmem
    -- Step 2: Vanishing on fixed-point-free cosets (q, h).
    have hvanish : ∀ h : H, (∀ x : Q, φ h x = x → x = 1) → ∀ q : Q, ρ.character ⟨q, h⟩ = 0 := by
      intro h hfpf q
      have hinj : Function.Injective (fun x : Q => x * φ h x⁻¹) := by
        intro x y hxy
        dsimp only at hxy
        have h1 : y⁻¹ * x = φ h (y⁻¹ * x) := by
          rw [map_mul, map_inv]
          calc y⁻¹ * x = y⁻¹ * (x * φ h x⁻¹) * φ h x := by
                rw [mul_assoc y⁻¹ (x * φ h x⁻¹), mul_assoc x, ← map_mul, inv_mul_cancel,
                  map_one, mul_one]
            _ = y⁻¹ * (y * φ h y⁻¹) * φ h x := by rw [hxy]
            _ = (φ h y)⁻¹ * φ h x := by
                rw [← mul_assoc, inv_mul_cancel, one_mul, map_inv]
        have h2 := hfpf (y⁻¹ * x) h1.symm
        exact (inv_mul_eq_one.mp h2).symm
      have hsurj : Function.Surjective (fun x : Q => x * φ h x⁻¹) :=
        Finite.surjective_of_injective hinj
      have hconst : ∀ q' : Q, ρ.character ⟨q', h⟩ = ρ.character ⟨1, h⟩ := by
        intro q'
        obtain ⟨x, hx⟩ := hsurj q'
        have hconj : SemidirectProduct.inl x * (⟨1, h⟩ : Q ⋊[φ] H) *
            (SemidirectProduct.inl x)⁻¹ = (⟨q', h⟩ : Q ⋊[φ] H) := by
          ext
          · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
              SemidirectProduct.left_inl, SemidirectProduct.right_inl,
              SemidirectProduct.mul_right,
              map_one, MulAut.one_apply, one_mul, mul_one, inv_one]
            exact hx
          · simp
        rw [← hconj, ρ.char_conj]
      have htr : ∑ q' : Q, ρ.character ⟨q', h⟩ = 0 := by
        have h1 : (∑ q' : Q, ρ (SemidirectProduct.inl q')) * ρ (SemidirectProduct.inr h) = 0 := by
          rw [hsumQ, zero_mul]
        have h2 := congr_arg (LinearMap.trace ℂ (Fin d → ℂ)) h1
        rw [map_zero, Finset.sum_mul, map_sum] at h2
        rw [← h2]
        refine Finset.sum_congr rfl fun q' _ => ?_
        have hmul : SemidirectProduct.inl q' * SemidirectProduct.inr h = (⟨q', h⟩ : Q ⋊[φ] H) := by
          ext <;> simp
        change LinearMap.trace ℂ (Fin d → ℂ) (ρ ⟨q', h⟩) =
          LinearMap.trace ℂ (Fin d → ℂ) (ρ (SemidirectProduct.inl q') * ρ (SemidirectProduct.inr h))
        rw [← map_mul, hmul]
      rw [hconst q]
      have htr2 : ∑ _q' : Q, ρ.character ⟨1, h⟩ = 0 := by
        rw [← htr]
        exact Finset.sum_congr rfl fun q' _ => (hconst q').symm
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htr2
      exact (mul_eq_zero.mp htr2).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    -- Step 3: Decompose ρ_Q into irreducibles and apply Clifford's theorem.
    let ρQ : Representation ℂ Q (Fin d → ℂ) := ρ.comp SemidirectProduct.inl
    obtain ⟨l, hl⟩ := exists_irred_list_char_sum ρQ
    have hdpos : 0 < d := by
      by_contra h0d
      have hd0 : d = 0 := by omega
      subst hd0
      have _ : Subsingleton (Subrepresentation ρ) :=
        ⟨fun A B => Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)⟩
      exact bot_ne_top (Subsingleton.elim (⊥ : Subrepresentation ρ) ⊤)
    have hl_ne : l ≠ [] := by
      intro hempty
      have h0 : ρ.character 1 = 0 := by
        have := hl 1
        simp only [hempty, List.map_nil, List.sum_nil] at this
        simpa [ρQ, Representation.character] using this
      rw [ρ.char_one, Module.finrank_fin_fun] at h0
      exact (Nat.cast_ne_zero.mpr hdpos.ne') h0
    obtain ⟨x₀, l_tail, rfl⟩ := List.exists_cons_of_ne_nil hl_ne
    let σ₀ : Representation ℂ Q (Fin x₀.1 → ℂ) := x₀.2.1
    have _ : σ₀.IsIrreducible := x₀.2.2
    let θ : Q → ℂ := σ₀.character
    have hθ_irr : IsIrrChar θ := ⟨x₀.1, σ₀, x₀.2.2, rfl⟩
    let σtwist : H → Representation ℂ Q (Fin x₀.1 → ℂ) := fun h =>
      { toFun := fun q => σ₀ (φ h q)
        map_one' := by simp
        map_mul' := fun q₁ q₂ => by simp }
    have htwist_irr : ∀ h : H, (σtwist h).IsIrreducible := by
      intro h
      let oiso : Subrepresentation (σtwist h) ≃o Subrepresentation σ₀ :=
        { toFun := fun W =>
            { toSubmodule := W.toSubmodule
              apply_mem_toSubmodule := fun q v hv => by
                have := W.apply_mem_toSubmodule (φ h⁻¹ q) hv
                simpa [σtwist] using this }
          invFun := fun W =>
            { toSubmodule := W.toSubmodule
              apply_mem_toSubmodule := fun q v hv => W.apply_mem_toSubmodule (φ h q) hv }
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact OrderIso.isSimpleOrder oiso
    let _ : Invertible (Nat.card Q : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have hmult_formula : ∀ {m : ℕ} (τ : Representation ℂ Q (Fin m → ℂ)) [τ.IsIrreducible],
        (Module.finrank ℂ (Representation.IntertwiningMap τ ρQ) : ℂ) =
          ((x₀ :: l_tail).countP (fun y => decide (y.2.1.character = τ.character)) : ℂ) := by
      intro m τ _
      have h1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ ρQ
      rw [← h1]
      have hsum_eq : ∑ q : Q, ρQ.character q * τ.character q⁻¹ =
          ((x₀ :: l_tail).map fun y => ∑ q : Q, y.2.1.character q * τ.character q⁻¹).sum := by
        have hstep : ∀ q : Q, ρQ.character q * τ.character q⁻¹ =
            ((x₀ :: l_tail).map fun y => y.2.1.character q * τ.character q⁻¹).sum := by
          intro q
          rw [hl q, list_sum_mul_const, List.map_map]; rfl
        simp_rw [hstep]
        have hcomm := finset_sum_list_sum Finset.univ
          ((x₀ :: l_tail).map fun y => fun q : Q => y.2.1.character q * τ.character q⁻¹)
        simp only [List.map_map] at hcomm
        exact hcomm
      rw [hsum_eq, const_mul_list_sum, List.map_map]
      have hterm : ∀ y ∈ (x₀ :: l_tail),
          (Nat.card Q : ℂ)⁻¹ * ∑ q : Q, y.2.1.character q * τ.character q⁻¹ =
            if decide (y.2.1.character = τ.character) then (1 : ℂ) else 0 := by
        intro y _
        have _ : y.2.1.IsIrreducible := y.2.2
        have horth := Representation.char_orthonormal y.2.1 τ
        rw [horth]
        by_cases hc : y.2.1.character = τ.character
        · rw [decide_eq_true_eq.mpr hc, ite_eq_left rfl]
          by_cases heqv : Nonempty (τ.Equiv y.2.1)
          · simp [heqv]
          · exfalso
            have hself := Representation.char_orthonormal τ τ
            rw [ite_eq_left ⟨Representation.Equiv.refl τ⟩] at hself
            rw [hc] at horth
            rw [horth, ite_eq_right heqv] at hself
            exact zero_ne_one hself
        · rw [decide_eq_false hc, ite_eq_right Bool.false_ne_true]
          have hno : ¬ Nonempty (τ.Equiv y.2.1) := fun ⟨eqv⟩ => hc (Representation.char_iso eqv).symm
          simp [hno]
      have hmap_eq : List.map ((fun x => (Nat.card Q : ℂ)⁻¹ * x) ∘
            fun y : Σ (d : ℕ), {σ : Representation ℂ Q (Fin d → ℂ) // σ.IsIrreducible} =>
              ∑ q : Q, y.2.1.character q * τ.character q⁻¹) (x₀ :: l_tail) =
          List.map (fun y => if decide (y.2.1.character = τ.character) then (1 : ℂ) else 0) (x₀ :: l_tail) :=
        List.map_congr_left fun y hy => hterm y hy
      rw [hmap_eq]
      clear hmap_eq hterm hsum_eq h1
      induction (x₀ :: l_tail) with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        by_cases hc : a.2.1.character = τ.character <;> simp [hc, add_comm]
    let e : ℕ := Module.finrank ℂ (Representation.IntertwiningMap σ₀ ρQ)
    have he_pos : 1 ≤ e := by
      have hc := hmult_formula σ₀
      have hge1 : 1 ≤ (x₀ :: l_tail).countP (fun y => decide (y.2.1.character = σ₀.character)) := by
        simp [σ₀]
      have heeq : e = (x₀ :: l_tail).countP (fun y => decide (y.2.1.character = σ₀.character)) :=
        Nat.cast_injective (R := ℂ) hc
      omega
    have hmult_twist : ∀ h : H,
        Module.finrank ℂ (Representation.IntertwiningMap (σtwist h) ρQ) = e := by
      intro h
      let eqvH : Representation.IntertwiningMap σ₀ ρQ ≃ₗ[ℂ]
          Representation.IntertwiningMap (σtwist h) ρQ :=
        { toFun := fun f =>
            { toLinearMap := ρ (SemidirectProduct.inr h⁻¹) ∘ₗ f.toLinearMap
              isIntertwining' := fun q => by
                apply LinearMap.ext; intro v
                have hf := LinearMap.congr_fun (f.isIntertwining' (φ h q)) v
                change f (σ₀ (φ h q) v) = ρ (SemidirectProduct.inl (φ h q)) (f v) at hf
                change ρ (SemidirectProduct.inr h⁻¹) (f (σ₀ (φ h q) v)) =
                  ρ (SemidirectProduct.inl q) (ρ (SemidirectProduct.inr h⁻¹) (f v))
                rw [hf]
                change (ρ (SemidirectProduct.inr h⁻¹) * ρ (SemidirectProduct.inl (φ h q))) (f v) =
                  (ρ (SemidirectProduct.inl q) * ρ (SemidirectProduct.inr h⁻¹)) (f v)
                rw [← map_mul, ← map_mul]
                congr 2
                ext <;> simp }
          invFun := fun f =>
            { toLinearMap := ρ (SemidirectProduct.inr h) ∘ₗ f.toLinearMap
              isIntertwining' := fun q => by
                apply LinearMap.ext; intro v
                have hf := LinearMap.congr_fun (f.isIntertwining' (φ h⁻¹ q)) v
                change f (σ₀ (φ h (φ h⁻¹ q)) v) = ρ (SemidirectProduct.inl (φ h⁻¹ q)) (f v) at hf
                simp only [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
                  MulAut.one_apply] at hf
                change ρ (SemidirectProduct.inr h) (f (σ₀ q v)) =
                  ρ (SemidirectProduct.inl q) (ρ (SemidirectProduct.inr h) (f v))
                rw [hf]
                change (ρ (SemidirectProduct.inr h) * ρ (SemidirectProduct.inl (φ h⁻¹ q))) (f v) =
                  (ρ (SemidirectProduct.inl q) * ρ (SemidirectProduct.inr h)) (f v)
                rw [← map_mul, ← map_mul]
                congr 2
                ext <;> simp }
          map_add' := fun _ _ => Representation.IntertwiningMap.ext (LinearMap.ext fun _ => by simp)
          map_smul' := fun _ _ => Representation.IntertwiningMap.ext (LinearMap.ext fun _ => by simp)
          left_inv := fun f => Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
            change (ρ (SemidirectProduct.inr h) * ρ (SemidirectProduct.inr h⁻¹)) (f v) = f v
            rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Module.End.one_apply])
          right_inv := fun f => Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
            change (ρ (SemidirectProduct.inr h⁻¹) * ρ (SemidirectProduct.inr h)) (f v) = f v
            rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, Module.End.one_apply]) }
      exact (LinearEquiv.finrank_eq eqvH).symm
    let O : Finset (Q → ℂ) := Finset.univ.image (fun h : H => fun q : Q => θ (φ h q))
    have hO_mem : ∀ ψ : Q → ℂ, ψ ∈ O ↔ ∃ h : H, ψ = fun q : Q => θ (φ h q) := fun ψ => by
      simp [O, eq_comm]
    have hall_in_O : ∀ y ∈ (x₀ :: l_tail), y.2.1.character ∈ O := by
      intro y hy
      obtain ⟨f₀, hf₀⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (by omega : 0 < e)
      let S : Subrepresentation ρ :=
        { toSubmodule := ⨆ h : H, (f₀.range.toSubmodule).map (ρ (SemidirectProduct.inr h))
          apply_mem_toSubmodule := fun ⟨q, h₁⟩ v hv => by
            let tgt : Submodule ℂ (Fin d → ℂ) :=
              (⨆ h : H, (f₀.range.toSubmodule).map (ρ (SemidirectProduct.inr h))).comap (ρ ⟨q, h₁⟩)
            have hle : (⨆ h : H, (f₀.range.toSubmodule).map (ρ (SemidirectProduct.inr h))) ≤ tgt := by
              refine iSup_le fun h => ?_
              rintro _ ⟨u, ⟨x, rfl⟩, rfl⟩
              change ρ ⟨q, h₁⟩ (ρ (SemidirectProduct.inr h) (f₀ x)) ∈
                ⨆ h' : H, (f₀.range.toSubmodule).map (ρ (SemidirectProduct.inr h'))
              refine Submodule.mem_iSup_of_mem (h₁ * h) ?_
              have hsplit : (⟨q, h₁⟩ : Q ⋊[φ] H) * SemidirectProduct.inr h =
                  SemidirectProduct.inr (h₁ * h) * SemidirectProduct.inl (φ (h₁ * h)⁻¹ q) := by
                ext <;> simp [SemidirectProduct.mul_left]
              refine ⟨f₀ (σ₀ (φ (h₁ * h)⁻¹ q) x), ⟨_, rfl⟩, ?_⟩
              rw [f₀.isIntertwining]
              change (ρ (SemidirectProduct.inr (h₁ * h)) *
                ρ (SemidirectProduct.inl (φ (h₁ * h)⁻¹ q))) (f₀ x) =
                (ρ ⟨q, h₁⟩ * ρ (SemidirectProduct.inr h)) (f₀ x)
              rw [← map_mul, ← map_mul, hsplit]
            exact hle hv }
      have hS_ne_bot : S ≠ ⊥ := by
        intro hbot
        apply hf₀
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext; intro x
        have hxS : f₀ x ∈ S := by
          refine Submodule.mem_iSup_of_mem (1 : H) ⟨f₀ x, ⟨x, rfl⟩, ?_⟩
          simp
        rw [hbot] at hxS
        exact hxS
      have hS_top : S = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left hS_ne_bot
      have _ : y.2.1.IsIrreducible := y.2.2
      have hmult_y : 0 < Module.finrank ℂ (Representation.IntertwiningMap y.2.1 ρQ) := by
        have hc := hmult_formula y.2.1
        have hpos : 0 < (x₀ :: l_tail).countP (fun z => decide (z.2.1.character = y.2.1.character)) := by
          rw [List.countP_pos_iff]
          exact ⟨y, hy, by simp⟩
        have heq : Module.finrank ℂ (Representation.IntertwiningMap y.2.1 ρQ) =
            (x₀ :: l_tail).countP (fun z => decide (z.2.1.character = y.2.1.character)) :=
          Nat.cast_injective (R := ℂ) hc
        omega
      have hmult_y_dual : 0 < Module.finrank ℂ (Representation.IntertwiningMap ρQ y.2.1) := by
        have h1 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρQ y.2.1
        have h2 := Representation.card_inv_mul_sum_char_mul_char_eq_finrank y.2.1 ρQ
        have hsum_symm : ∑ q : Q, y.2.1.character q * ρQ.character q⁻¹ =
            ∑ q : Q, ρQ.character q * y.2.1.character q⁻¹ := by
          refine Fintype.sum_equiv (Equiv.inv Q) _ _ fun q => ?_
          simp [mul_comm]
        rw [hsum_symm, h2] at h1
        have heq : Module.finrank ℂ (Representation.IntertwiningMap ρQ y.2.1) =
            Module.finrank ℂ (Representation.IntertwiningMap y.2.1 ρQ) :=
          Nat.cast_injective (R := ℂ) h1.symm
        omega
      obtain ⟨π, hπ⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hmult_y_dual
      have hex_h : ∃ h : H, ∃ x : Fin x₀.1 → ℂ, π (ρ (SemidirectProduct.inr h) (f₀ x)) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hπ
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext; intro v
        have hle_ker : S.toSubmodule ≤ LinearMap.ker π.toLinearMap := by
          refine iSup_le fun h => ?_
          rintro _ ⟨u, ⟨x, rfl⟩, rfl⟩
          exact hall h x
        have hvS : v ∈ S.toSubmodule := by
          have : v ∈ S := by rw [hS_top]; trivial
          exact this
        exact hle_ker hvS
      obtain ⟨h, x, hx⟩ := hex_h
      let ψmap : Representation.IntertwiningMap (σtwist h⁻¹) y.2.1 :=
        { toLinearMap := π.toLinearMap ∘ₗ ρ (SemidirectProduct.inr h) ∘ₗ f₀.toLinearMap
          isIntertwining' := fun q => by
            apply LinearMap.ext; intro v
            change π (ρ (SemidirectProduct.inr h) (f₀ (σ₀ (φ h⁻¹ q) v))) =
              y.2.1 q (π (ρ (SemidirectProduct.inr h) (f₀ v)))
            rw [f₀.isIntertwining, ← π.isIntertwining]
            congr 1
            change (ρ (SemidirectProduct.inr h) * ρ (SemidirectProduct.inl (φ h⁻¹ q))) (f₀ v) =
              (ρ (SemidirectProduct.inl q) * ρ (SemidirectProduct.inr h)) (f₀ v)
            rw [← map_mul, ← map_mul]
            congr 2
            ext <;> simp }
      have hψ_ne : ψmap ≠ 0 := by
        intro h0
        have : ψmap x = 0 := by rw [h0]; rfl
        exact hx this
      have _ : (σtwist h⁻¹).IsIrreducible := htwist_irr h⁻¹
      have hbij : Function.Bijective ψmap :=
        (Representation.IsIrreducible.bijective_or_eq_zero ψmap).resolve_right hψ_ne
      let eqv : (σtwist h⁻¹).Equiv y.2.1 := ψmap.ofBijective hbij
      have hchar_eq : y.2.1.character = fun q => θ (φ h⁻¹ q) :=
        (Representation.char_iso eqv).symm
      rw [hchar_eq]
      exact Finset.mem_image.mpr ⟨h⁻¹, Finset.mem_univ _, rfl⟩
    have hθ_nontriv : ∃ q : Q, θ q ≠ θ 1 := by
      by_contra htriv_θ
      push Not at htriv_θ
      have hall1 : ∀ q : Q, ρQ.character q = ρQ.character 1 := by
        intro q
        rw [hl q, hl 1]
        congr 1
        refine List.map_congr_left fun y hy => ?_
        rcases Finset.mem_image.mp (hall_in_O y hy) with ⟨h, _, hh⟩
        rw [← hh]
        simpa [map_one] using htriv_θ (φ h q)
      have htr0 : ∑ q : Q, ρQ.character q = 0 := by
        have := congr_arg (LinearMap.trace ℂ (Fin d → ℂ)) hsumQ
        rw [map_zero, map_sum] at this
        exact this
      have htr1 : ∑ _q : Q, ρQ.character 1 = 0 := by
        rw [← htr0]
        exact Finset.sum_congr rfl fun q _ => (hall1 q).symm
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htr1
      have hc1 : ρ.character 1 = 0 :=
        (mul_eq_zero.mp htr1).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      rw [ρ.char_one, Module.finrank_fin_fun] at hc1
      exact (Nat.cast_ne_zero.mpr hdpos.ne') hc1
    have hsum_O : ∀ q : Q, ρ.character (SemidirectProduct.inl q) = (e : ℂ) * ∑ ψ ∈ O, ψ q := by
      intro q
      change ρQ.character q = (e : ℂ) * ∑ ψ ∈ O, ψ q
      rw [hl q]
      have hgen : ∀ (L : List (Σ (d : ℕ), {σ : Representation ℂ Q (Fin d → ℂ) // σ.IsIrreducible})),
          (∀ y ∈ L, y.2.1.character ∈ O) →
          (L.map fun y => y.2.1.character q).sum =
            ∑ ψ ∈ O, (L.countP (fun y => decide (y.2.1.character = ψ)) : ℂ) * ψ q := by
        intro L hL
        induction L with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons]
          rw [ih fun y hy => hL y (List.mem_cons_of_mem a hy)]
          have haO : a.2.1.character ∈ O := hL a (List.mem_cons_self ..)
          have hite : a.2.1.character q = ∑ ψ ∈ O, if ψ = a.2.1.character then ψ q else 0 := by
            rw [Finset.sum_ite_eq' O a.2.1.character (fun ψ => ψ q), ite_eq_left haO]
          rw [hite, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ψ _ => ?_
          by_cases hc : a.2.1.character = ψ
          · subst hc; simp [add_mul, add_comm]
          · have hc' : ψ ≠ a.2.1.character := Ne.symm hc
            simp [hc, hc']
      rw [hgen (x₀ :: l_tail) hall_in_O, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ hψ => ?_
      rcases Finset.mem_image.mp hψ with ⟨h, _, rfl⟩
      have _ : (σtwist h).IsIrreducible := htwist_irr h
      have hcount : ((x₀ :: l_tail).countP (fun y => decide (y.2.1.character = (σtwist h).character)) : ℂ) =
          (e : ℂ) := by
        rw [← hmult_formula (σtwist h), hmult_twist h]
      exact congr_arg (· * _) hcount
    have hnorm_frob : (∀ h : H, h ≠ 1 → ∀ x : Q, φ h x = x → x = 1) →
        e ^ 2 * O.card = Nat.card H := by
      intro hfrob
      let _ : Invertible (Nat.card (Q ⋊[φ] H) : ℂ) :=
        invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      have horthG := Representation.char_orthonormal ρ ρ
      rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩] at horthG
      have hsumG : ∑ g : Q ⋊[φ] H, ρ.character g * ρ.character g⁻¹ =
          (Nat.card (Q ⋊[φ] H) : ℂ) := by
        have hcard_ne : (Nat.card (Q ⋊[φ] H) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
        calc ∑ g : Q ⋊[φ] H, ρ.character g * ρ.character g⁻¹
            = (Nat.card (Q ⋊[φ] H) : ℂ) *
                ((Nat.card (Q ⋊[φ] H) : ℂ)⁻¹ * ∑ g : Q ⋊[φ] H, ρ.character g * ρ.character g⁻¹) := by
              rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul]
          _ = (Nat.card (Q ⋊[φ] H) : ℂ) := by rw [horthG]; simp
      have hsumQ_only : ∑ g : Q ⋊[φ] H, ρ.character g * ρ.character g⁻¹ =
          ∑ q : Q, ρ.character (SemidirectProduct.inl q) *
            ρ.character (SemidirectProduct.inl q⁻¹) := by
        rw [Fintype.sum_equiv (semidirectEquivProd φ) _
          (fun p : Q × H => ρ.character ⟨p.1, p.2⟩ * ρ.character (⟨p.1, p.2⟩ : Q ⋊[φ] H)⁻¹)
          (fun ⟨_, _⟩ => rfl)]
        rw [Fintype.sum_prod_type_right]
        rw [Finset.sum_eq_single (1 : H)]
        · refine Finset.sum_congr rfl fun q _ => ?_
          congr 2
          ext <;> simp
        · intro h _ hh
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [hvanish h (hfrob h hh) q, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsum_eval : ∑ q : Q, ρ.character (SemidirectProduct.inl q) *
            ρ.character (SemidirectProduct.inl q⁻¹) =
          (e : ℂ) ^ 2 * (O.card : ℂ) * (Nat.card Q : ℂ) := by
        simp_rw [hsum_O]
        calc ∑ q : Q, ((e : ℂ) * ∑ ψ ∈ O, ψ q) * ((e : ℂ) * ∑ ψ' ∈ O, ψ' q⁻¹)
            = (e : ℂ) ^ 2 * ∑ q : Q, (∑ ψ ∈ O, ψ q) * (∑ ψ' ∈ O, ψ' q⁻¹) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
          _ = (e : ℂ) ^ 2 * ∑ ψ ∈ O, ∑ ψ' ∈ O, ∑ q : Q, ψ q * ψ' q⁻¹ := by
              congr 1
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ψ _ => Finset.sum_comm
          _ = (e : ℂ) ^ 2 * ∑ ψ ∈ O, (Nat.card Q : ℂ) := by
              congr 1
              refine Finset.sum_congr rfl fun ψ hψ => ?_
              rcases Finset.mem_image.mp hψ with ⟨h₁, _, rfl⟩
              rw [Finset.sum_eq_single (fun q => θ (φ h₁ q))]
              · have _ : (σtwist h₁).IsIrreducible := htwist_irr h₁
                have ho := Representation.char_orthonormal (σtwist h₁) (σtwist h₁)
                rw [ite_eq_left ⟨Representation.Equiv.refl _⟩] at ho
                have hQne : (Nat.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
                calc ∑ q : Q, θ (φ h₁ q) * θ (φ h₁ q⁻¹)
                    = (Nat.card Q : ℂ) * ((Nat.card Q : ℂ)⁻¹ *
                        ∑ q : Q, (σtwist h₁).character q * (σtwist h₁).character q⁻¹) := by
                      rw [← mul_assoc, mul_inv_cancel₀ hQne, one_mul]; rfl
                  _ = (Nat.card Q : ℂ) := by rw [ho]; simp
              · intro ψ' hψ' hne
                rcases Finset.mem_image.mp hψ' with ⟨h₂, _, rfl⟩
                have _ : (σtwist h₁).IsIrreducible := htwist_irr h₁
                have _ : (σtwist h₂).IsIrreducible := htwist_irr h₂
                have ho := Representation.char_orthonormal (σtwist h₁) (σtwist h₂)
                have hno : ¬ Nonempty ((σtwist h₂).Equiv (σtwist h₁)) := fun ⟨eqv⟩ =>
                  hne (Representation.char_iso eqv)
                rw [ite_eq_right hno] at ho
                have hQne : (Nat.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
                have hctw : ∀ h q, (σtwist h).character q = θ (φ h q) := fun _ _ => rfl
                simp only [hctw] at ho
                exact (mul_eq_zero.mp ho).resolve_left (inv_ne_zero hQne)
              · intro h; exact absurd hψ h
          _ = (e : ℂ) ^ 2 * (O.card : ℂ) * (Nat.card Q : ℂ) := by
              simp [mul_assoc]
      have hcardG : (Nat.card (Q ⋊[φ] H) : ℂ) = (Nat.card Q : ℂ) * (Nat.card H : ℂ) := by
        rw [Nat.card_congr (semidirectEquivProd φ), Nat.card_prod, Nat.cast_mul]
      rw [hsumQ_only, hsum_eval, hcardG] at hsumG
      have hQne : (Nat.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hcancel : (e : ℂ) ^ 2 * (O.card : ℂ) = (Nat.card H : ℂ) :=
        mul_right_cancel₀ hQne (by linear_combination hsumG)
      exact Nat.cast_injective (R := ℂ) (by push_cast; exact hcancel)
    exact ⟨hlin, hvanish, θ, e, O, hθ_irr, hθ_nontriv, he_pos, hO_mem, hsum_O, hnorm_frob⟩

/-! ### Part 3: Explicit Induced Representations and Frobenius Conjugacy Classes -/

/-- Explicit induced representation of `σ : Representation ℂ Q W` from `Q` to `Q ⋊[φ] H`
realized on `H → W`. -/
noncomputable def sdIndRep {Q H W : Type*} [Group Q] [Group H] [AddCommGroup W] [Module ℂ W]
    (φ : H →* MulAut Q) (σ : Representation ℂ Q W) :
    Representation ℂ (Q ⋊[φ] H) (H → W) where
  toFun g :=
    { toFun := fun f k => σ (φ k⁻¹ g.left) (f (g.right⁻¹ * k))
      map_add' := fun f₁ f₂ => by ext k; simp [map_add]
      map_smul' := fun c f => by ext k; simp [map_smul] }
  map_one' := by
    apply LinearMap.ext; intro f; ext k; simp
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro f; ext k
    change σ (φ k⁻¹ (g₁.left * φ g₁.right g₂.left)) (f ((g₁.right * g₂.right)⁻¹ * k)) =
      σ (φ k⁻¹ g₁.left) (σ (φ (g₁.right⁻¹ * k)⁻¹ g₂.left) (f (g₂.right⁻¹ * (g₁.right⁻¹ * k))))
    rw [map_mul, map_mul, Module.End.mul_apply]
    have h1 : φ k⁻¹ (φ g₁.right g₂.left) = φ (g₁.right⁻¹ * k)⁻¹ g₂.left := by
      rw [mul_inv_rev, inv_inv, map_mul, MulAut.mul_apply]
    have h2 : (g₁.right * g₂.right)⁻¹ * k = g₂.right⁻¹ * (g₁.right⁻¹ * k) := by
      rw [mul_inv_rev, mul_assoc]
    rw [h1, h2]

/-- Induced representation from a 1-dimensional character `lam : Q →* ℂˣ`. -/
noncomputable def indLinearRep {Q H : Type*} [Group Q] [Group H]
    (φ : H →* MulAut Q) (lam : Q →* ℂˣ) :
    Representation ℂ (Q ⋊[φ] H) (H → ℂ) :=
  sdIndRep φ
    { toFun := fun q => (lam q : ℂ) • (1 : Module.End ℂ ℂ)
      map_one' := by simp
      map_mul' := fun q₁ q₂ => by
        apply LinearMap.ext; intro v
        simp [smul_smul, mul_comm] }

lemma indLinearRep_character {Q H : Type*} [Group Q] [Group H] [Fintype H] [DecidableEq H]
    (φ : H →* MulAut Q) (lam : Q →* ℂˣ) (g : Q ⋊[φ] H) :
    (indLinearRep φ lam).character g =
      if g.right = 1 then ∑ k : H, (lam (φ k⁻¹ g.left) : ℂ) else 0 := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ H)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr]
  by_cases hh : g.right = 1
  · rw [ite_eq_left hh]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [indLinearRep, sdIndRep, hh]
  · rw [ite_eq_right hh]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : g.right⁻¹ * k ≠ k := by
      intro heq
      have : g.right⁻¹ = 1 := mul_right_cancel (heq.trans (one_mul k).symm)
      exact hh (inv_eq_one.mp this)
    simp [indLinearRep, sdIndRep, hne]

/-- If `lam : Q →* ℂˣ` has trivial stabilizer in `H`, then `indLinearRep φ lam` is irreducible. -/
lemma indLinear_isIrrChar {Q H : Type*} [Group Q] [Finite Q] [Group H] [Fintype H] [DecidableEq H]
    (φ : H →* MulAut Q) (lam : Q →* ℂˣ)
    (hfree : ∀ h : H, h ≠ 1 → ∃ q : Q, lam (φ h q) ≠ lam q) :
    IsIrrChar (fun g : Q ⋊[φ] H =>
      if g.right = 1 then ∑ k : H, (lam (φ k⁻¹ g.left) : ℂ) else 0) := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype (Q ⋊[φ] H) := Fintype.ofFinite _
  let ρ := indLinearRep φ lam
  have hchar : ρ.character = fun g : Q ⋊[φ] H =>
      if g.right = 1 then ∑ k : H, (lam (φ k⁻¹ g.left) : ℂ) else 0 :=
    funext (indLinearRep_character φ lam)
  have hnorm : ∑ g : Q ⋊[φ] H, ρ.character g * ρ.character g⁻¹ = (Nat.card (Q ⋊[φ] H) : ℂ) := by
    rw [hchar]
    rw [Fintype.sum_equiv (semidirectEquivProd φ) _ (fun p : Q × H =>
      (if p.2 = 1 then ∑ k : H, (lam (φ k⁻¹ p.1) : ℂ) else 0) *
      (if (⟨p.1, p.2⟩ : Q ⋊[φ] H)⁻¹.right = 1 then ∑ k : H, (lam (φ k⁻¹ (⟨p.1, p.2⟩ : Q ⋊[φ] H)⁻¹.left) : ℂ) else 0))
      (fun ⟨_, _⟩ => rfl)]
    rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single (1 : H)]
    · simp only [↓reduceIte, SemidirectProduct.inv_right, inv_one, SemidirectProduct.inv_left,
        map_one, MulAut.one_apply]
      calc ∑ q : Q, (∑ k : H, (lam (φ k⁻¹ q) : ℂ)) * (∑ l : H, (lam (φ l⁻¹ q⁻¹) : ℂ))
          = ∑ k : H, ∑ l : H, ∑ q : Q, (lam (φ k⁻¹ q) : ℂ) * (lam (φ l⁻¹ q⁻¹) : ℂ) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ k : H, (Nat.card Q : ℂ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · simp_rw [map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
              simp [Nat.card_eq_fintype_card]
            · intro l _ hlk
              have hne : k⁻¹ * l ≠ 1 := fun h1 => hlk (inv_mul_eq_one.mp h1).symm
              obtain ⟨q₀, hq₀⟩ := hfree (k⁻¹ * l) hne
              let q₁ := φ l q₀
              have hψne : (lam (φ k⁻¹ q₁) : ℂ) * (lam (φ l⁻¹ q₁⁻¹) : ℂ) ≠ 1 := by
                have h1 : φ k⁻¹ q₁ = φ (k⁻¹ * l) q₀ := by simp [q₁, map_mul]
                have h2 : φ l⁻¹ q₁⁻¹ = q₀⁻¹ := by simp [q₁, map_inv]
                rw [h1, h2, map_inv, ← Units.val_mul]
                intro heq
                have hu : lam (φ (k⁻¹ * l) q₀) * (lam q₀)⁻¹ = 1 := Units.ext heq
                exact hq₀ (mul_inv_eq_one.mp hu)
              have hshift : ∑ q : Q, (lam (φ k⁻¹ q) : ℂ) * (lam (φ l⁻¹ q⁻¹) : ℂ) =
                  ((lam (φ k⁻¹ q₁) : ℂ) * (lam (φ l⁻¹ q₁⁻¹) : ℂ)) *
                  ∑ q : Q, (lam (φ k⁻¹ q) : ℂ) * (lam (φ l⁻¹ q⁻¹) : ℂ) := by
                rw [Finset.mul_sum]
                refine (Fintype.sum_equiv (Equiv.mulLeft q₁) _ _ fun q => ?_).symm
                change (lam (φ k⁻¹ q₁) : ℂ) * (lam (φ l⁻¹ q₁⁻¹) : ℂ) *
                    ((lam (φ k⁻¹ q) : ℂ) * (lam (φ l⁻¹ q⁻¹) : ℂ)) =
                  (lam (φ k⁻¹ (q₁ * q)) : ℂ) * (lam (φ l⁻¹ (q₁ * q)⁻¹) : ℂ)
                simp only [map_mul, mul_inv_rev, Units.val_mul]
                ring
              have hsub : ((lam (φ k⁻¹ q₁) : ℂ) * (lam (φ l⁻¹ q₁⁻¹) : ℂ) - 1) *
                  ∑ q : Q, (lam (φ k⁻¹ q) : ℂ) * (lam (φ l⁻¹ q⁻¹) : ℂ) = 0 := by
                linear_combination -hshift
              exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hψne)
            · intro h; exact absurd (Finset.mem_univ k) h
        _ = (Nat.card (Q ⋊[φ] H) : ℂ) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [Nat.card_congr (semidirectEquivProd φ), Nat.card_prod,
              Nat.card_eq_fintype_card (α := H), Nat.cast_mul, mul_comm]
    · intro h _ hh
      simp [hh]
    · intro h; exact absurd (Finset.mem_univ 1) h
  have hirr := isIrrChar_of_char_norm_one ρ hnorm
  rwa [hchar] at hirr

/-- For a Frobenius group `G = Q ⋊[φ] H` (`H` abelian, fixed-point-free on `Q \ {1}`),
the conjugacy classes outside `inl(Q)` are in bijection with `{h : H // h ≠ 1}`. -/
lemma frobenius_conjClasses_outside_card {Q H : Type*} [Group Q] [Finite Q]
    [Group H] [Finite H] [IsMulCommutative H] (φ : H →* MulAut Q)
    (hfrob : ∀ h : H, h ≠ 1 → ∀ x : Q, φ h x = x → x = 1) :
    Nat.card {c : ConjClasses (Q ⋊[φ] H) // ∀ q : Q, ConjClasses.mk (SemidirectProduct.inl q) ≠ c} =
      Nat.card H - 1 := by
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (Q ⋊[φ] H) := Fintype.ofFinite _
  classical
  have hconj_h : ∀ (h : H), h ≠ 1 → ∀ q : Q,
      ConjClasses.mk (⟨q, h⟩ : Q ⋊[φ] H) = ConjClasses.mk (⟨1, h⟩ : Q ⋊[φ] H) := by
    intro h hh q
    have hinj : Function.Injective (fun x : Q => x * φ h x⁻¹) := by
      intro x y hxy
      dsimp only at hxy
      have h1 : y⁻¹ * x = φ h (y⁻¹ * x) := by
        rw [map_mul, map_inv]
        calc y⁻¹ * x = y⁻¹ * (x * φ h x⁻¹) * φ h x := by
              rw [mul_assoc y⁻¹ (x * φ h x⁻¹), mul_assoc x, ← map_mul, inv_mul_cancel,
                map_one, mul_one]
          _ = y⁻¹ * (y * φ h y⁻¹) * φ h x := by rw [hxy]
          _ = (φ h y)⁻¹ * φ h x := by
              rw [← mul_assoc, inv_mul_cancel, one_mul, map_inv]
      exact (inv_mul_eq_one.mp (hfrob h hh (y⁻¹ * x) h1.symm)).symm
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj q
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    refine ⟨(SemidirectProduct.inl x)⁻¹, ?_⟩
    ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
        SemidirectProduct.left_inl, SemidirectProduct.right_inl,
        SemidirectProduct.inv_right, SemidirectProduct.mul_right,
        map_one, MulAut.one_apply, one_mul, inv_one, inv_inv]
      have hx' : x * φ h x⁻¹ = q := hx
      calc x⁻¹ * q * φ h x = x⁻¹ * (x * φ h x⁻¹) * φ h x := by rw [hx']
        _ = 1 := by rw [← mul_assoc, inv_mul_cancel, one_mul, ← map_mul, inv_mul_cancel, map_one]
    · simp
  have hright_conj : ∀ g₁ g₂ : Q ⋊[φ] H, ConjClasses.mk g₁ = ConjClasses.mk g₂ → g₁.right = g₂.right := by
    intro g₁ g₂ h
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h
    rcases h with ⟨x, hx⟩
    have hr := congr_arg SemidirectProduct.right hx
    simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right] at hr
    rw [IsMulCommutative.is_comm.comm x.right g₁.right, mul_assoc, mul_inv_cancel, mul_one] at hr
    exact hr
  let e : {h : H // h ≠ 1} ≃
      {c : ConjClasses (Q ⋊[φ] H) // ∀ q : Q, ConjClasses.mk (SemidirectProduct.inl q) ≠ c} :=
    { toFun := fun ⟨h, hh⟩ =>
        ⟨ConjClasses.mk ⟨1, h⟩, fun q hq => hh (hright_conj _ _ hq).symm⟩
      invFun := fun ⟨c, hc⟩ =>
        let g := Quot.out c
        ⟨g.right, fun h1 => by
          have hg : g = SemidirectProduct.inl g.left := by ext <;> simp [h1]
          have hmk : ConjClasses.mk g = c := Quot.out_eq c
          rw [hg] at hmk
          exact hc g.left hmk⟩
      left_inv := fun ⟨h, _⟩ => by
        apply Subtype.ext
        have hmk : ConjClasses.mk (Quot.out (ConjClasses.mk (⟨1, h⟩ : Q ⋊[φ] H))) =
            ConjClasses.mk (⟨1, h⟩ : Q ⋊[φ] H) := Quot.out_eq _
        exact hright_conj _ _ hmk
      right_inv := fun ⟨c, hc⟩ => by
        apply Subtype.ext
        dsimp only
        have hmk : ConjClasses.mk (Quot.out c) = c := Quot.out_eq c
        have hne : (Quot.out c).right ≠ 1 := by
          intro h1
          have hg : Quot.out c = SemidirectProduct.inl (Quot.out c).left := by ext <;> simp [h1]
          rw [hg] at hmk
          exact hc _ hmk
        rw [← hconj_h _ hne (Quot.out c).left, hmk] }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Nat.card_eq_fintype_card]

/-- Exact `charZeroClassCount` for a character on a Frobenius group `Q ⋊[φ] H`
that is nonzero on `inl(Q)` and zero outside `inl(Q)`. -/
lemma frobenius_charZeroClassCount_eq {Q H : Type*} [Group Q] [Finite Q]
    [Group H] [Finite H] [IsMulCommutative H] (φ : H →* MulAut Q)
    (hfrob : ∀ h : H, h ≠ 1 → ∀ x : Q, φ h x = x → x = 1)
    {χ : (Q ⋊[φ] H) → ℂ}
    (hQ : ∀ q : Q, χ (SemidirectProduct.inl q) ≠ 0)
    (hout : ∀ g : Q ⋊[φ] H, g.right ≠ 1 → χ g = 0) :
    charZeroClassCount χ = Nat.card H - 1 := by
  have heq : {c : ConjClasses (Q ⋊[φ] H) // ∀ g, ConjClasses.mk g = c → χ g = 0} ≃
      {c : ConjClasses (Q ⋊[φ] H) // ∀ q : Q, ConjClasses.mk (SemidirectProduct.inl q) ≠ c} :=
    { toFun := fun ⟨c, hc⟩ => ⟨c, fun q hq => hQ q (hc _ hq)⟩
      invFun := fun ⟨c, hc⟩ => ⟨c, fun g hg => hout g fun h1 => by
        have hgl : g = SemidirectProduct.inl g.left := by ext <;> simp [h1]
        rw [hgl] at hg
        exact hc g.left hg⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [charZeroClassCount, Nat.card_congr heq]
  exact frobenius_conjClasses_outside_card φ hfrob

/-- Exact `maxCharZeros` for a Frobenius group `Q ⋊[φ] H`:
if every nonlinear irreducible character is nonzero on `inl(Q)` and at least one nonlinear
irreducible character exists, then `maxCharZeros (Q ⋊[φ] H) = Nat.card H - 1`. -/
lemma frobenius_maxCharZeros_eq {Q H : Type*} [Group Q] [Finite Q]
    [Group H] [Fintype H] [IsMulCommutative H] (φ : H →* MulAut Q)
    (hfrob : ∀ h : H, h ≠ 1 → ∀ x : Q, φ h x = x → x = 1)
    (hnonvan : ∀ χ : (Q ⋊[φ] H) → ℂ, IsIrrChar χ → χ 1 ≠ 1 → ∀ q : Q, χ (SemidirectProduct.inl q) ≠ 0)
    (hex : ∃ χ : (Q ⋊[φ] H) → ℂ, IsIrrChar χ ∧ χ 1 ≠ 1) :
    maxCharZeros (Q ⋊[φ] H) = Nat.card H - 1 := by
  have hchar_le : ∀ χ : (Q ⋊[φ] H) → ℂ, IsIrrChar χ → charZeroClassCount χ ≤ Nat.card H - 1 := by
    intro χ hχ
    rcases clifford_semidirectProduct φ hχ with ⟨_, hnz⟩ | ⟨hnl, hvan, _⟩
    · have _ : IsEmpty {c : ConjClasses (Q ⋊[φ] H) // ∀ g, ConjClasses.mk g = c → χ g = 0} :=
        ⟨fun ⟨c, hc⟩ => hnz (Quot.out c) (hc _ (Quot.out_eq c))⟩
      have hzero : charZeroClassCount χ = 0 := by
        simp [charZeroClassCount]
      rw [hzero]
      exact Nat.zero_le _
    · rw [frobenius_charZeroClassCount_eq φ hfrob (hnonvan χ hχ hnl)
        (fun g hg => hvan g.right (hfrob g.right hg) g.left)]
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · obtain ⟨χ, hχ, _⟩ := hex
      exact ⟨charZeroClassCount χ, χ, hχ, rfl⟩
    · rintro k ⟨χ, hχ, rfl⟩
      exact hchar_le χ hχ
  · obtain ⟨χ, hχ, hnl⟩ := hex
    rcases clifford_semidirectProduct φ hχ with ⟨h1, _⟩ | ⟨_, hvan, _⟩
    · exact absurd h1 hnl
    · have hcnt : charZeroClassCount χ = Nat.card H - 1 :=
        frobenius_charZeroClassCount_eq φ hfrob (hnonvan χ hχ hnl)
          (fun g hg => hvan g.right (hfrob g.right hg) g.left)
      rw [← hcnt]
      refine le_csSup ⟨Nat.card H - 1, fun k hk => by
        rcases hk with ⟨ψ, hψ, rfl⟩; exact hchar_le ψ hψ⟩ ⟨χ, hχ, rfl⟩

end MoretoZeros.Proofs
