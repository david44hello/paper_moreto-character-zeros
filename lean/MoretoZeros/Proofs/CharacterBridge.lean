module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Proofs.CharacterCore
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Clifford Theory, Unitary Averaging, Orthogonality, and `D_0(4) = 1` (`C22`)

Re-exports `CharacterCore` (and `GroupBridge`) and adds:
- `clifford_supp_subset`: Clifford support inclusion over any normal subgroup `N ◁ G`.
- `inertiaSubgroup` and `clifford_abelian_eigenspace`: full Clifford correspondence over
  an abelian normal subgroup `A ◁ G`.
- `char_inv_eq_conj`, `char_norm_le_deg`, `char_orthogonality_norm_sq`: unitary averaging
  and character norm-squared orthogonality.
- `centralChar`, `centralChar_spec`, `char_mul_central`, `centralChar_norm_one`: Schur's lemma
  for central elements.
- `sec_6_D0_le_4_proved` (`C22`): full orbit covering with `|G : Q| ≤ 4` forces `Q` abelian.
-/

namespace MoretoZeros.Proofs

open MoretoZeros
open scoped commutatorElement

/-! ### Clifford Support Inclusion Over a Normal Subgroup -/

/-- Clifford support inclusion: if `N ◁ G`, `σ` is irreducible on `G`, `ρ` is irreducible on `N`,
and there is a nonzero `N`-intertwining map `Res_N σ → ρ`, then for every `n : N`,
`σ.character n ≠ 0` implies `∃ q : G ⧸ N, ρ.character ⟨q.out⁻¹ * n.1 * q.out, _⟩ ≠ 0`. -/
theorem clifford_supp_subset {G V W : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (N : Subgroup G) [N.Normal] (ρ : Representation ℂ N V) (hirrρ : ρ.IsIrreducible)
    (σ : Representation ℂ G W) (hirrσ : σ.IsIrreducible)
    (f : Representation.IntertwiningMap (σ.comp N.subtype) ρ) (hf : f ≠ 0) :
    ∀ n : N, σ.character n.1 ≠ 0 →
      ∃ q : G ⧸ N, ρ.character ⟨q.out⁻¹ * n.1 * q.out,
        by simpa using Subgroup.Normal.conj_mem inferInstance n.1 n.2 q.out⁻¹⟩ ≠ 0 := by
  classical
  have hsurj : Function.Surjective f :=
    (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right hf
  let kerSub : Subrepresentation (σ.comp N.subtype) :=
    { toSubmodule := LinearMap.ker f.toLinearMap
      apply_mem_toSubmodule := fun n w hw => by
        rw [LinearMap.mem_ker] at hw ⊢
        have hint := LinearMap.congr_fun (f.isIntertwining' n) w
        change f.toLinearMap (σ n.1 w) = ρ n (f.toLinearMap w) at hint
        change f.toLinearMap (σ n.1 w) = 0
        rw [hint, hw, map_zero] }
  obtain ⟨U₀, hsupK, hinfK⟩ := exists_isCompl_subrepresentation (σ.comp N.subtype) kerSub
  have hU₀_eqv : Representation.Equiv U₀.toRepresentation ρ := by
    refine
      { toLinearEquiv := LinearEquiv.ofBijective (f.toLinearMap.comp U₀.toSubmodule.subtype) ⟨?_, ?_⟩
        isIntertwining' := fun n => by
          apply LinearMap.ext; intro u
          exact LinearMap.congr_fun (f.isIntertwining' n) u.1 }
    · intro a b hab
      have hker : a.1 - b.1 ∈ kerSub.toSubmodule := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hab
      have hU : a.1 - b.1 ∈ U₀.toSubmodule := U₀.toSubmodule.sub_mem a.2 b.2
      have h0 : a.1 - b.1 = 0 := by
        have : a.1 - b.1 ∈ (⊥ : Submodule ℂ W) := hinfK ▸ ⟨hker, hU⟩
        exact this
      exact Subtype.ext (sub_eq_zero.mp h0)
    · intro v
      obtain ⟨w, rfl⟩ := hsurj v
      obtain ⟨k, hk, u, hu, rfl⟩ := Submodule.mem_sup.mp (hsupK ▸ Submodule.mem_top : w ∈ _)
      refine ⟨⟨u, hu⟩, ?_⟩
      change f u = f (k + u)
      have hfk : f k = 0 := LinearMap.mem_ker.mp hk
      rw [map_add, hfk, zero_add]
  let gU : G → Subrepresentation (σ.comp N.subtype) := fun g =>
    { toSubmodule := U₀.toSubmodule.map (σ g)
      apply_mem_toSubmodule := by
        rintro n _ ⟨u, hu, rfl⟩
        have hmem : g⁻¹ * n.1 * g ∈ N := by
          simpa using Subgroup.Normal.conj_mem inferInstance n.1 n.2 g⁻¹
        refine ⟨σ (g⁻¹ * n.1 * g) u, U₀.apply_mem_toSubmodule ⟨g⁻¹ * n.1 * g, hmem⟩ hu, ?_⟩
        change σ g (σ (g⁻¹ * n.1 * g) u) = σ n.1 (σ g u)
        rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
        congr 1; group }
  let sumAll : Subrepresentation σ :=
    { toSubmodule := ⨆ g : G, (gU g).toSubmodule
      apply_mem_toSubmodule := fun g w hw => by
        have hle : (⨆ x : G, (gU x).toSubmodule).map (σ g) ≤ ⨆ x : G, (gU x).toSubmodule := by
          rw [Submodule.map_iSup]
          refine iSup_le fun x => ?_
          refine le_trans ?_ (le_iSup (fun y : G => (gU y).toSubmodule) (g * x))
          rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          refine ⟨u, hu, ?_⟩
          rw [map_mul, Module.End.mul_apply]
        exact hle ⟨w, hw, rfl⟩ }
  have hsum_top : sumAll.toSubmodule = ⊤ := by
    have hne : sumAll ≠ ⊥ := by
      intro h0
      have hntV : Nontrivial V := nontrivial_of_isIrreducible hirrρ
      have : Nontrivial U₀.toSubmodule := hU₀_eqv.toLinearEquiv.symm.injective.nontrivial
      obtain ⟨u, hu0⟩ := exists_ne (0 : U₀.toSubmodule)
      have hu_mem : u.1 ∈ sumAll.toSubmodule :=
        le_iSup (fun g : G => (gU g).toSubmodule) 1 ⟨u.1, u.2, by simp⟩
      have hbot : u.1 ∈ (⊥ : Subrepresentation σ).toSubmodule := by
        rw [← h0]; exact hu_mem
      exact hu0 (Subtype.ext ((Submodule.mem_bot ℂ).mp hbot))
    have htop := (IsSimpleOrder.eq_bot_or_eq_top sumAll).resolve_left hne
    exact congr_arg Subrepresentation.toSubmodule htop
  have hgU_char : ∀ (g : G) (n : N),
      (gU g).toRepresentation.character n =
        ρ.character ⟨g⁻¹ * n.1 * g, by simpa using Subgroup.Normal.conj_mem inferInstance n.1 n.2 g⁻¹⟩ := by
    intro g n
    let conjρ : Representation ℂ N V :=
      { toFun := fun m => ρ ⟨g⁻¹ * m.1 * g, by simpa using Subgroup.Normal.conj_mem inferInstance m.1 m.2 g⁻¹⟩
        map_one' := by
          have h1 : (⟨g⁻¹ * (1 : N).1 * g, by simp⟩ : N) = 1 := by apply Subtype.ext; simp
          rw [h1, map_one]
        map_mul' := fun m₁ m₂ => by
          rw [← map_mul]; congr 1; apply Subtype.ext
          change g⁻¹ * (m₁.1 * m₂.1) * g = (g⁻¹ * m₁.1 * g) * (g⁻¹ * m₂.1 * g); group }
    let eUg : U₀.toSubmodule ≃ₗ[ℂ] (gU g).toSubmodule :=
      LinearEquiv.ofBijective
        { toFun := fun u : U₀.toSubmodule => (⟨σ g u.1, ⟨u.1, u.2, rfl⟩⟩ : (gU g).toSubmodule)
          map_add' := fun _ _ => by apply Subtype.ext; exact map_add _ _ _
          map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul _ _ _ }
        ⟨fun a b h => by
          apply Subtype.ext
          have h1 : σ g a.1 = σ g b.1 := congr_arg (Subtype.val : (gU g).toSubmodule → W) h
          have h2 := congr_arg (σ g⁻¹) h1
          simpa [← Module.End.mul_apply, ← map_mul] using h2,
         fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩⟩
    let e_g : Representation.Equiv (gU g).toRepresentation conjρ :=
      { toLinearEquiv := eUg.symm.trans hU₀_eqv.toLinearEquiv
        isIntertwining' := fun m => by
          apply LinearMap.ext; rintro ⟨_, u, hu, rfl⟩
          have hmem : g⁻¹ * m.1 * g ∈ N := by
            simpa using Subgroup.Normal.conj_mem inferInstance m.1 m.2 g⁻¹
          have hact : (gU g).toRepresentation m ⟨σ g u, ⟨u, hu, rfl⟩⟩ =
              eUg ⟨σ (g⁻¹ * m.1 * g) u, U₀.apply_mem_toSubmodule ⟨g⁻¹ * m.1 * g, hmem⟩ hu⟩ := by
            apply Subtype.ext
            change σ m.1 (σ g u) = σ g (σ (g⁻¹ * m.1 * g) u)
            rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
            congr 1; group
          have hint := LinearMap.congr_fun (hU₀_eqv.isIntertwining' ⟨g⁻¹ * m.1 * g, hmem⟩) ⟨u, hu⟩
          change hU₀_eqv.toLinearEquiv (eUg.symm ((gU g).toRepresentation m ⟨σ g u, ⟨u, hu, rfl⟩⟩)) =
            conjρ m (hU₀_eqv.toLinearEquiv (eUg.symm (eUg ⟨u, hu⟩)))
          rw [hact, eUg.symm_apply_apply, eUg.symm_apply_apply]
          exact hint }
    exact congr_fun (Representation.char_iso e_g) n
  have hgU_irr : ∀ g : G, (gU g).toRepresentation.IsIrreducible := by
    intro g
    let conjρ : Representation ℂ N V :=
      { toFun := fun m => ρ ⟨g⁻¹ * m.1 * g, by simpa using Subgroup.Normal.conj_mem inferInstance m.1 m.2 g⁻¹⟩
        map_one' := by
          have h1 : (⟨g⁻¹ * (1 : N).1 * g, by simp⟩ : N) = 1 := by apply Subtype.ext; simp
          rw [h1, map_one]
        map_mul' := fun m₁ m₂ => by
          rw [← map_mul]; congr 1; apply Subtype.ext
          change g⁻¹ * (m₁.1 * m₂.1) * g = (g⁻¹ * m₁.1 * g) * (g⁻¹ * m₂.1 * g); group }
    let eS : Subrepresentation conjρ ≃o Subrepresentation ρ :=
      { toFun := fun S =>
          { toSubmodule := S.toSubmodule
            apply_mem_toSubmodule := fun n v hv => by
              have hmem : g * n.1 * g⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance n.1 n.2 g
              have h := S.apply_mem_toSubmodule ⟨g * n.1 * g⁻¹, hmem⟩ hv
              have heq : (⟨g⁻¹ * (g * n.1 * g⁻¹) * g, by simpa using Subgroup.Normal.conj_mem inferInstance _ hmem g⁻¹⟩ : N) = n := by
                apply Subtype.ext; change g⁻¹ * (g * n.1 * g⁻¹) * g = n.1; group
              simpa [conjρ, heq] using h }
        invFun := fun S =>
          { toSubmodule := S.toSubmodule
            apply_mem_toSubmodule := fun n v hv => S.apply_mem_toSubmodule _ hv }
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hconj_irr : conjρ.IsIrreducible := eS.isSimpleOrder_iff.mpr hirrρ
    let eUg : U₀.toSubmodule ≃ₗ[ℂ] (gU g).toSubmodule :=
      LinearEquiv.ofBijective
        { toFun := fun u : U₀.toSubmodule => (⟨σ g u.1, ⟨u.1, u.2, rfl⟩⟩ : (gU g).toSubmodule)
          map_add' := fun _ _ => by apply Subtype.ext; exact map_add _ _ _
          map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul _ _ _ }
        ⟨fun a b h => by
          apply Subtype.ext
          have h1 : σ g a.1 = σ g b.1 := congr_arg (Subtype.val : (gU g).toSubmodule → W) h
          have h2 := congr_arg (σ g⁻¹) h1
          simpa [← Module.End.mul_apply, ← map_mul] using h2,
         fun ⟨_, u, hu, rfl⟩ => ⟨⟨u, hu⟩, rfl⟩⟩
    let e_g : Representation.Equiv (gU g).toRepresentation conjρ :=
      { toLinearEquiv := eUg.symm.trans hU₀_eqv.toLinearEquiv
        isIntertwining' := fun m => by
          apply LinearMap.ext; rintro ⟨_, u, hu, rfl⟩
          have hmem : g⁻¹ * m.1 * g ∈ N := by
            simpa using Subgroup.Normal.conj_mem inferInstance m.1 m.2 g⁻¹
          have hact : (gU g).toRepresentation m ⟨σ g u, ⟨u, hu, rfl⟩⟩ =
              eUg ⟨σ (g⁻¹ * m.1 * g) u, U₀.apply_mem_toSubmodule ⟨g⁻¹ * m.1 * g, hmem⟩ hu⟩ := by
            apply Subtype.ext
            change σ m.1 (σ g u) = σ g (σ (g⁻¹ * m.1 * g) u)
            rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
            congr 1; group
          have hint := LinearMap.congr_fun (hU₀_eqv.isIntertwining' ⟨g⁻¹ * m.1 * g, hmem⟩) ⟨u, hu⟩
          change hU₀_eqv.toLinearEquiv (eUg.symm ((gU g).toRepresentation m ⟨σ g u, ⟨u, hu, rfl⟩⟩)) =
            conjρ m (hU₀_eqv.toLinearEquiv (eUg.symm (eUg ⟨u, hu⟩)))
          rw [hact, eUg.symm_apply_apply, eUg.symm_apply_apply]
          exact hint }
    exact isIrreducible_of_equiv e_g.symm hconj_irr
  have htrace_zero : ∀ (s : Finset G) (n : N),
      (∀ g ∈ s, ρ.character ⟨g⁻¹ * n.1 * g,
        by simpa using Subgroup.Normal.conj_mem inferInstance n.1 n.2 g⁻¹⟩ = 0) →
      (s.sup gU).toRepresentation.character n = 0 := by
    intro s n hzero
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      have : Subsingleton (⊥ : Subrepresentation (σ.comp N.subtype)).toSubmodule :=
        ⟨fun a b => Subtype.ext (((Submodule.mem_bot ℂ).mp a.2).trans ((Submodule.mem_bot ℂ).mp b.2).symm)⟩
      have h0 : (⊥ : Subrepresentation (σ.comp N.subtype)).toRepresentation n = 0 := by
        apply LinearMap.ext; intro v; exact Subsingleton.elim _ _
      rw [Representation.character, h0, map_zero]
    | insert a s ha ih =>
      rw [Finset.sup_insert]
      let S := s.sup gU
      have hS0 : S.toRepresentation.character n = 0 :=
        ih fun g hg => hzero g (Finset.mem_insert_of_mem hg)
      have := hgU_irr a
      let I : Subrepresentation (gU a).toRepresentation :=
        { toSubmodule := S.toSubmodule.comap (gU a).toSubmodule.subtype
          apply_mem_toSubmodule := fun m u hu => S.apply_mem_toSubmodule m hu }
      rcases IsSimpleOrder.eq_bot_or_eq_top I with hbot | htop
      · have hdisj : (gU a).toSubmodule ⊓ S.toSubmodule = ⊥ := by
          rw [eq_bot_iff]
          intro w ⟨hw1, hw2⟩
          have : (⟨w, hw1⟩ : (gU a).toSubmodule) ∈ I.toSubmodule := hw2
          rw [congr_arg Subrepresentation.toSubmodule hbot] at this
          exact congr_arg Subtype.val this
        let sumMap : ((gU a).toSubmodule × S.toSubmodule) →ₗ[ℂ] (gU a ⊔ S).toSubmodule :=
          { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem _
              (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)⟩
            map_add' := fun p q => by
              apply Subtype.ext
              change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1)
              abel
            map_smul' := fun c p => by
              apply Subtype.ext
              change c • p.1.1 + c • p.2.1 = c • (p.1.1 + p.2.1)
              rw [smul_add] }
        let eSum : ((gU a).toSubmodule × S.toSubmodule) ≃ₗ[ℂ] (gU a ⊔ S).toSubmodule :=
          LinearEquiv.ofBijective sumMap
            ⟨by
              rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
              have heq : x₁.1 + y₁.1 = x₂.1 + y₂.1 :=
                congr_arg (Subtype.val : (gU a ⊔ S).toSubmodule → W) h
              have hdiff : x₁.1 - x₂.1 = y₂.1 - y₁.1 := by
                rw [sub_eq_sub_iff_add_eq_add]; exact heq.trans (add_comm _ _)
              have hmem : x₁.1 - x₂.1 ∈ (gU a).toSubmodule ⊓ S.toSubmodule :=
                ⟨(gU a).toSubmodule.sub_mem x₁.2 x₂.2, hdiff ▸ S.toSubmodule.sub_mem y₂.2 y₁.2⟩
              rw [hdisj] at hmem
              have hx : x₁ = x₂ := Subtype.ext (sub_eq_zero.mp hmem)
              have hy : y₁ = y₂ := Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hmem)).symm
              exact Prod.ext hx hy,
             fun ⟨w, hw⟩ => by
              obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
              exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩⟩
        have hconj_map :
            eSum.symm.toLinearMap.comp (((gU a ⊔ S).toRepresentation n).comp eSum.toLinearMap) =
              LinearMap.prodMap ((gU a).toRepresentation n) (S.toRepresentation n) := by
          apply LinearMap.ext; rintro ⟨x, y⟩
          apply eSum.injective
          change eSum (eSum.symm ((gU a ⊔ S).toRepresentation n (eSum (x, y)))) =
            eSum ((gU a).toRepresentation n x, S.toRepresentation n y)
          rw [eSum.apply_symm_apply]
          apply Subtype.ext
          change σ n.1 (x.1 + y.1) = σ n.1 x.1 + σ n.1 y.1
          exact map_add _ _ _
        have htr_sum : (gU a ⊔ S).toRepresentation.character n =
            (gU a).toRepresentation.character n + S.toRepresentation.character n := by
          change LinearMap.trace ℂ _ ((gU a ⊔ S).toRepresentation n) = _
          rw [← LinearMap.trace_conj' ((gU a ⊔ S).toRepresentation n) eSum.symm,
            LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_assoc, hconj_map,
            LinearMap.trace_prodMap']
          rfl
        rw [htr_sum, hgU_char a n, hzero a (Finset.mem_insert_self a s), hS0, add_zero]
      · have hle : gU a ≤ S := by
          intro w hw
          have : (⟨w, hw⟩ : (gU a).toSubmodule) ∈ I.toSubmodule := by
            rw [congr_arg Subrepresentation.toSubmodule htop]; trivial
          exact this
        have heq : gU a ⊔ S = S := sup_eq_right.mpr hle
        rw [heq]; exact hS0
  intro n hne
  by_contra hall
  push Not at hall
  have hzero_all : ∀ g : G, ρ.character ⟨g⁻¹ * n.1 * g,
      by simpa using Subgroup.Normal.conj_mem inferInstance n.1 n.2 g⁻¹⟩ = 0 := by
    intro g
    let q : G ⧸ N := QuotientGroup.mk g
    have hq_mem : q.out⁻¹ * g ∈ N := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    let k : N := ⟨q.out⁻¹ * g, hq_mem⟩
    have hconj : (⟨g⁻¹ * n.1 * g, by simpa using Subgroup.Normal.conj_mem inferInstance n.1 n.2 g⁻¹⟩ : N) =
        k⁻¹ * ⟨q.out⁻¹ * n.1 * q.out, by simpa using Subgroup.Normal.conj_mem inferInstance n.1 n.2 q.out⁻¹⟩ * k := by
      apply Subtype.ext
      change g⁻¹ * n.1 * g = (q.out⁻¹ * g)⁻¹ * (q.out⁻¹ * n.1 * q.out) * (q.out⁻¹ * g)
      group
    rw [hconj]
    have hcc := ρ.char_conj ⟨q.out⁻¹ * n.1 * q.out, by simpa using Subgroup.Normal.conj_mem inferInstance n.1 n.2 q.out⁻¹⟩ k⁻¹
    simp only [inv_inv] at hcc
    rw [hcc]
    exact hall q
  let _ : Fintype G := Fintype.ofFinite G
  have hsup_eq : (Finset.univ.sup gU).toSubmodule = ⊤ := by
    rw [← hsum_top]
    apply le_antisymm
    · have hle : Finset.univ.sup gU ≤ (sumAll.toSubmodule |> fun _ =>
          { toSubmodule := sumAll.toSubmodule
            apply_mem_toSubmodule := fun m v hv => sumAll.apply_mem_toSubmodule m.1 hv } :
          Subrepresentation (σ.comp N.subtype)) :=
        Finset.sup_le fun g _ => le_iSup (fun x : G => (gU x).toSubmodule) g
      exact hle
    · refine iSup_le fun g => ?_
      have hle : gU g ≤ Finset.univ.sup gU := Finset.le_sup (f := gU) (Finset.mem_univ g)
      exact hle
  have htr0 := htrace_zero Finset.univ n (fun g _ => hzero_all g)
  let eTop : Representation.Equiv (Finset.univ.sup gU).toRepresentation (σ.comp N.subtype) :=
    { toLinearEquiv := LinearEquiv.ofBijective (Finset.univ.sup gU).toSubmodule.subtype
        ⟨Subtype.val_injective, fun w => ⟨⟨w, hsup_eq ▸ Submodule.mem_top⟩, rfl⟩⟩
      isIntertwining' := fun m => by apply LinearMap.ext; intro u; rfl }
  have hch_eq := congr_fun (Representation.char_iso eTop) n
  exact hne (hch_eq.symm.trans htr0)

/-! ### Inertia Subgroup & Full Clifford Correspondence Over Abelian Normal Subgroup -/

/-- Inertia subgroup `I_G(lam)` of a linear character `lam : A →* ℂˣ` of `A ◁ G`. -/
def inertiaSubgroup {G : Type*} [Group G] (A : Subgroup G) [A.Normal] (lam : A →* ℂˣ) :
    Subgroup G where
  carrier := {g : G | ∀ a : A, lam ⟨g⁻¹ * a.1 * g, by simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 g⁻¹⟩ = lam a}
  mul_mem' {g₁ g₂} hg₁ hg₂ a := by
    have hmem : g₁⁻¹ * a.1 * g₁ ∈ A := by simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 g₁⁻¹
    have hmem12 : (g₁ * g₂)⁻¹ * a.1 * (g₁ * g₂) ∈ A := by
      simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 (g₁ * g₂)⁻¹
    have hmem2 : g₂⁻¹ * (g₁⁻¹ * a.1 * g₁) * g₂ ∈ A := by
      simpa using Subgroup.Normal.conj_mem inferInstance _ hmem g₂⁻¹
    have h1 := hg₂ ⟨g₁⁻¹ * a.1 * g₁, hmem⟩
    have h2 := hg₁ a
    have heq : (⟨(g₁ * g₂)⁻¹ * a.1 * (g₁ * g₂), hmem12⟩ : A) = ⟨g₂⁻¹ * (g₁⁻¹ * a.1 * g₁) * g₂, hmem2⟩ := by
      apply Subtype.ext; change (g₁ * g₂)⁻¹ * a.1 * (g₁ * g₂) = g₂⁻¹ * (g₁⁻¹ * a.1 * g₁) * g₂; group
    rw [heq, h1, h2]
  one_mem' a := by
    have h1 : (⟨(1 : G)⁻¹ * a.1 * 1, by simp [a.2]⟩ : A) = a := by apply Subtype.ext; simp
    rw [h1]
  inv_mem' {g} hg a := by
    have hmem : g * a.1 * g⁻¹ ∈ A := Subgroup.Normal.conj_mem inferInstance a.1 a.2 g
    have h1 := hg ⟨g * a.1 * g⁻¹, hmem⟩
    have hmem1 : g⁻¹ * (g * a.1 * g⁻¹) * g ∈ A := by
      simpa using Subgroup.Normal.conj_mem inferInstance _ hmem g⁻¹
    have heq : (⟨g⁻¹ * (g * a.1 * g⁻¹) * g, hmem1⟩ : A) = a := by
      apply Subtype.ext; change g⁻¹ * (g * a.1 * g⁻¹) * g = a.1; group
    rw [heq] at h1
    have hmem2 : (g⁻¹)⁻¹ * a.1 * g⁻¹ ∈ A := by simpa using hmem
    have heq2 : (⟨(g⁻¹)⁻¹ * a.1 * g⁻¹, hmem2⟩ : A) = ⟨g * a.1 * g⁻¹, hmem⟩ := by
      apply Subtype.ext; simp
    rw [heq2]
    exact h1.symm

/-- Full Clifford correspondence over an abelian normal subgroup `A ◁ G`:
for any irreducible `σ` of finite `G` on `Fin d → ℂ`, there exist `lam : A →* ℂˣ`,
`T = inertiaSubgroup A lam` (`A ≤ T`), `d₀ : ℕ`, and irreducible `η : Representation ℂ T (Fin d₀ → ℂ)`
such that `d = |G : T| * d₀`, `η` acts by scalars `lam` on `A`, and
`supp(σ) ⊆ ⋃_{q : G ⧸ T} supp(η)^{q.out}`. -/
theorem clifford_abelian_eigenspace {G : Type} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] [hAcomm : IsMulCommutative A]
    {d : ℕ} (σ : Representation ℂ G (Fin d → ℂ)) (hσ : σ.IsIrreducible) :
    ∃ (lam : A →* ℂˣ) (d₀ : ℕ)
      (η : Representation ℂ (inertiaSubgroup A lam) (Fin d₀ → ℂ)),
      A ≤ inertiaSubgroup A lam ∧
      η.IsIrreducible ∧
      d = (inertiaSubgroup A lam).index * d₀ ∧
      (∀ (a : A) (ha : a.1 ∈ inertiaSubgroup A lam),
        η ⟨a.1, ha⟩ = (lam a : ℂ) • LinearMap.id) ∧
      (∀ (t : inertiaSubgroup A lam) (a : A) (ha : a.1 ∈ inertiaSubgroup A lam),
        η.character (t * ⟨a.1, ha⟩) = (lam a : ℂ) * η.character t) ∧
      (∀ g : G, σ.character g ≠ 0 →
        ∃ (q : G ⧸ inertiaSubgroup A lam) (h : q.out⁻¹ * g * q.out ∈ inertiaSubgroup A lam),
          η.character ⟨q.out⁻¹ * g * q.out, h⟩ ≠ 0) := by
  classical
  have hnt : Nontrivial (Fin d → ℂ) := nontrivial_of_isIrreducible hσ
  obtain ⟨U, hUirr⟩ := exists_irr_subrep_of_nontrivial (σ.comp A.subtype) hnt
  have hU1 : Module.finrank ℂ U.toSubmodule = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (ρ := U.toRepresentation)
  let b := Module.finBasisOfFinrankEq ℂ U.toSubmodule hU1
  let u₀ : U.toSubmodule := b 0
  have hu₀_ne : u₀ ≠ 0 := b.ne_zero 0
  have heig : ∀ a : A, ∃ c : ℂ, U.toRepresentation a u₀ = c • u₀ := by
    intro a
    refine ⟨b.repr (U.toRepresentation a u₀) 0, ?_⟩
    have := b.sum_repr (U.toRepresentation a u₀)
    simpa [u₀] using this.symm
  let lamFun : A → ℂ := fun a => Classical.choose (heig a)
  have hlamFun : ∀ a : A, σ a.1 u₀.1 = lamFun a • u₀.1 := fun a =>
    congr_arg Subtype.val (Classical.choose_spec (heig a))
  have hlam_mul : ∀ a₁ a₂ : A, lamFun (a₁ * a₂) = lamFun a₁ * lamFun a₂ := by
    intro a₁ a₂
    have h1 := hlamFun (a₁ * a₂)
    rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply, hlamFun a₂, map_smul, hlamFun a₁,
      smul_smul, mul_comm] at h1
    exact (smul_left_injective ℂ (show u₀.1 ≠ 0 from fun h => hu₀_ne (Subtype.ext h)) h1).symm
  have hlam_one : lamFun 1 = 1 := by
    have h1 := hlamFun 1
    simp only [Subgroup.coe_one, map_one, Module.End.one_apply] at h1
    exact smul_left_injective ℂ (show u₀.1 ≠ 0 from fun h => hu₀_ne (Subtype.ext h))
      (h1.symm.trans (one_smul ℂ u₀.1).symm)
  let lam : A →* ℂˣ :=
    { toFun := fun a =>
        { val := lamFun a
          inv := lamFun a⁻¹
          val_inv := by rw [← hlam_mul, mul_inv_cancel, hlam_one]
          inv_val := by rw [← hlam_mul, inv_mul_cancel, hlam_one] }
      map_one' := Units.ext hlam_one
      map_mul' := fun a₁ a₂ => Units.ext (hlam_mul a₁ a₂) }
  let T := inertiaSubgroup A lam
  have hAT : A ≤ T := by
    intro a ha b
    have hmem : a⁻¹ * b.1 * a ∈ A := by simpa using Subgroup.Normal.conj_mem inferInstance b.1 b.2 a⁻¹
    have heq : (⟨a⁻¹ * b.1 * a, hmem⟩ : A) = b := by
      apply Subtype.ext
      have hcomm : b.1 * a = a * b.1 := congr_arg (Subtype.val : A → G) (hAcomm.is_comm.comm b ⟨a, ha⟩)
      change a⁻¹ * b.1 * a = b.1
      rw [mul_assoc, hcomm, inv_mul_cancel_left]
    rw [heq]
  let Wlam : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {v | ∀ a : A, σ a.1 v = (lam a : ℂ) • v}
      add_mem' := fun {v₁ v₂} hv₁ hv₂ a => by rw [map_add, hv₁ a, hv₂ a, smul_add]
      zero_mem' := fun a => by simp
      smul_mem' := fun c {v} hv a => by rw [map_smul, hv a, smul_comm] }
  let η0 : Representation ℂ T Wlam :=
    { toFun := fun t =>
        { toFun := fun v => ⟨σ t.1 v.1, fun a => by
            have hmem : t.1⁻¹ * a.1 * t.1 ∈ A := by
              simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 t.1⁻¹
            have h1 : σ a.1 (σ t.1 v.1) = σ t.1 (σ (t.1⁻¹ * a.1 * t.1) v.1) := by
              rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
              congr 1; group
            rw [h1, v.2 ⟨t.1⁻¹ * a.1 * t.1, hmem⟩, map_smul]
            have hlam_eq := t.2 a
            exact congr_arg (fun u : ℂˣ => (u : ℂ) • σ t.1 v.1) hlam_eq⟩
          map_add' := fun _ _ => by apply Subtype.ext; exact map_add _ _ _
          map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul _ _ _ }
      map_one' := by apply LinearMap.ext; intro v; apply Subtype.ext; simp
      map_mul' := fun t₁ t₂ => by apply LinearMap.ext; intro v; apply Subtype.ext; simp [map_mul] }
  have hu₀_mem : u₀.1 ∈ Wlam := fun a => hlamFun a
  let lamConj : G → (A →* ℂˣ) := fun g =>
    { toFun := fun a => lam ⟨g⁻¹ * a.1 * g, by simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 g⁻¹⟩
      map_one' := by
        have h1 : (⟨g⁻¹ * (1 : A).1 * g, by simp⟩ : A) = 1 := by apply Subtype.ext; simp
        rw [h1, map_one]
      map_mul' := fun a₁ a₂ => by
        rw [← map_mul]; congr 1; apply Subtype.ext
        change g⁻¹ * (a₁.1 * a₂.1) * g = (g⁻¹ * a₁.1 * g) * (g⁻¹ * a₂.1 * g); group }
  have hlamConj_eq : ∀ g₁ g₂ : G, lamConj g₁ = lamConj g₂ ↔ (QuotientGroup.mk g₁ : G ⧸ T) = QuotientGroup.mk g₂ := by
    intro g₁ g₂
    rw [QuotientGroup.eq]
    constructor
    · intro h a
      have hmem : g₁ * a.1 * g₁⁻¹ ∈ A := Subgroup.Normal.conj_mem inferInstance a.1 a.2 g₁
      have h1 := DFunLike.congr_fun h ⟨g₁ * a.1 * g₁⁻¹, hmem⟩
      have hmem1 : g₁⁻¹ * (g₁ * a.1 * g₁⁻¹) * g₁ ∈ A := by
        simpa using Subgroup.Normal.conj_mem inferInstance _ hmem g₁⁻¹
      have hmem2 : g₂⁻¹ * (g₁ * a.1 * g₁⁻¹) * g₂ ∈ A := by
        simpa using Subgroup.Normal.conj_mem inferInstance _ hmem g₂⁻¹
      have hmem3 : (g₁⁻¹ * g₂)⁻¹ * a.1 * (g₁⁻¹ * g₂) ∈ A := by
        simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 (g₁⁻¹ * g₂)⁻¹
      have heq1 : (⟨g₁⁻¹ * (g₁ * a.1 * g₁⁻¹) * g₁, hmem1⟩ : A) = a := by
        apply Subtype.ext; change g₁⁻¹ * (g₁ * a.1 * g₁⁻¹) * g₁ = a.1; group
      have heq2 : (⟨g₂⁻¹ * (g₁ * a.1 * g₁⁻¹) * g₂, hmem2⟩ : A) = ⟨(g₁⁻¹ * g₂)⁻¹ * a.1 * (g₁⁻¹ * g₂), hmem3⟩ := by
        apply Subtype.ext; change g₂⁻¹ * (g₁ * a.1 * g₁⁻¹) * g₂ = (g₁⁻¹ * g₂)⁻¹ * a.1 * (g₁⁻¹ * g₂); group
      change lam ⟨g₁⁻¹ * (g₁ * a.1 * g₁⁻¹) * g₁, hmem1⟩ = lam ⟨g₂⁻¹ * (g₁ * a.1 * g₁⁻¹) * g₂, hmem2⟩ at h1
      rw [heq1, heq2] at h1
      exact h1.symm
    · intro h
      ext a
      have hmem : g₁⁻¹ * a.1 * g₁ ∈ A := by
        simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 g₁⁻¹
      have h1 := h ⟨g₁⁻¹ * a.1 * g₁, hmem⟩
      have hmem2 : (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * a.1 * g₁) * (g₁⁻¹ * g₂) ∈ A := by
        simpa using Subgroup.Normal.conj_mem inferInstance _ hmem (g₁⁻¹ * g₂)⁻¹
      have hmem3 : g₂⁻¹ * a.1 * g₂ ∈ A := by
        simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 g₂⁻¹
      have heq : (⟨(g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * a.1 * g₁) * (g₁⁻¹ * g₂), hmem2⟩ : A) = ⟨g₂⁻¹ * a.1 * g₂, hmem3⟩ := by
        apply Subtype.ext
        change (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * a.1 * g₁) * (g₁⁻¹ * g₂) = g₂⁻¹ * a.1 * g₂
        group
      rw [heq] at h1
      exact congr_arg Units.val h1.symm
  have hindep : ∀ (s : Finset (G ⧸ T)) (v : G ⧸ T → (Fin d → ℂ)),
      (∀ q ∈ s, ∀ a : A, σ a.1 (v q) = (lamConj q.out a : ℂ) • v q) →
      (∑ q ∈ s, v q = 0) → ∀ q ∈ s, v q = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ _ q hq; exact absurd hq (Finset.notMem_empty q)
    | insert q₀ s hq₀ ih =>
      intro v hv hsum q hq
      have hrest : ∀ q' ∈ s, v q' = 0 := by
        have hkill : ∀ a : A, ∑ q' ∈ s, ((lamConj q'.out a : ℂ) - (lamConj q₀.out a : ℂ)) • v q' = 0 := by
          intro a
          have h1 := congr_arg (fun w => σ a.1 w - (lamConj q₀.out a : ℂ) • w) hsum
          simp only [Finset.sum_insert hq₀, map_add, smul_add, map_sum, Finset.smul_sum,
            map_zero, smul_zero, sub_self] at h1
          have hq0_term : σ a.1 (v q₀) - (lamConj q₀.out a : ℂ) • v q₀ = 0 := by
            rw [hv q₀ (Finset.mem_insert_self q₀ s) a, sub_self]
          have hrearr :
              (σ a.1 (v q₀) + ∑ q' ∈ s, σ a.1 (v q')) -
                ((lamConj q₀.out a : ℂ) • v q₀ + ∑ q' ∈ s, (lamConj q₀.out a : ℂ) • v q') =
              (σ a.1 (v q₀) - (lamConj q₀.out a : ℂ) • v q₀) +
                ∑ q' ∈ s, (σ a.1 (v q') - (lamConj q₀.out a : ℂ) • v q') := by
            rw [Finset.sum_sub_distrib]; abel
          rw [hrearr, hq0_term, zero_add] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun q' hq' => ?_
          rw [hv q' (Finset.mem_insert_of_mem hq') a, sub_smul]
        intro q' hq'
        have hne : lamConj q'.out ≠ lamConj q₀.out := by
          intro heq
          have hqeq := (hlamConj_eq q'.out q₀.out).mp heq
          rw [QuotientGroup.out_eq' q', QuotientGroup.out_eq' q₀] at hqeq
          exact hq₀ (hqeq ▸ hq')
        have hex_a : ∃ a : A, (lamConj q'.out a : ℂ) ≠ (lamConj q₀.out a : ℂ) := by
          by_contra hall; push Not at hall
          exact hne (MonoidHom.ext fun a => Units.ext (hall a))
        obtain ⟨a, ha⟩ := hex_a
        have h0 := ih (fun r => ((lamConj r.out a : ℂ) - (lamConj q₀.out a : ℂ)) • v r)
          (fun r hr b => by
            rw [map_smul, hv r (Finset.mem_insert_of_mem hr) b, smul_comm])
          (hkill a) q' hq'
        exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha)
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · rw [Finset.sum_insert hq₀, Finset.sum_eq_zero hrest, add_zero] at hsum
        exact hsum
      · exact hrest q hqs
  let _ : Fintype (G ⧸ T) := Fintype.ofFinite _
  let sumE : Subrepresentation σ :=
    { toSubmodule := ⨆ q : G ⧸ T, Wlam.map (σ q.out)
      apply_mem_toSubmodule := fun g w hw => by
        have hle : (⨆ q : G ⧸ T, Wlam.map (σ q.out)).map (σ g) ≤
            ⨆ q : G ⧸ T, Wlam.map (σ q.out) := by
          rw [Submodule.map_iSup]
          refine iSup_le fun q => ?_
          let q' : G ⧸ T := QuotientGroup.mk (g * q.out)
          refine le_trans ?_ (le_iSup (fun r : G ⧸ T => Wlam.map (σ r.out)) q')
          rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          have ht : q'.out⁻¹ * (g * q.out) ∈ T := QuotientGroup.eq.mp (QuotientGroup.out_eq' q')
          refine ⟨σ (q'.out⁻¹ * (g * q.out)) u, (η0 ⟨q'.out⁻¹ * (g * q.out), ht⟩ ⟨u, hu⟩).2, ?_⟩
          rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
          congr 1; group
        exact hle ⟨w, hw, rfl⟩ }
  let q1 : G ⧸ T := QuotientGroup.mk 1
  have hsumE_top : sumE.toSubmodule = ⊤ := by
    have hne : sumE ≠ ⊥ := by
      intro h0
      have hu_mem : σ q1.out u₀.1 ∈ sumE.toSubmodule :=
        le_iSup (fun q : G ⧸ T => Wlam.map (σ q.out)) q1 ⟨u₀.1, hu₀_mem, rfl⟩
      have hbot : σ q1.out u₀.1 ∈ (⊥ : Subrepresentation σ).toSubmodule := by
        rw [← h0]; exact hu_mem
      have hzero : u₀.1 = 0 := by
        have := congr_arg (σ q1.out⁻¹) ((Submodule.mem_bot ℂ).mp hbot)
        simpa [← Module.End.mul_apply, ← map_mul] using this
      exact hu₀_ne (Subtype.ext hzero)
    exact congr_arg Subrepresentation.toSubmodule
      ((IsSimpleOrder.eq_bot_or_eq_top sumE).resolve_left hne)
  let Ψ : (G ⧸ T → Wlam) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun v => ∑ q : G ⧸ T, σ q.out (v q).1
      map_add' := fun v₁ v₂ => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [map_smul, Finset.smul_sum] }
  have hΨ_bij : Function.Bijective Ψ := by
    constructor
    · intro v₁ v₂ heq
      have h0 : Ψ (v₁ - v₂) = 0 := by rw [map_sub, heq, sub_self]
      funext q
      have hq := hindep Finset.univ (fun r => σ r.out (v₁ r - v₂ r).1)
        (fun r _ a => by
          have hmem : r.out⁻¹ * a.1 * r.out ∈ A := by
            simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 r.out⁻¹
          have h1 : σ a.1 (σ r.out (v₁ r - v₂ r).1) =
              σ r.out (σ (r.out⁻¹ * a.1 * r.out) (v₁ r - v₂ r).1) := by
            rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
            congr 1; group
          rw [h1, (v₁ r - v₂ r).2 ⟨r.out⁻¹ * a.1 * r.out, hmem⟩, map_smul]; rfl)
        h0 q (Finset.mem_univ q)
      have hdiff : (v₁ q - v₂ q).1 = 0 := by
        have := congr_arg (σ q.out⁻¹) hq
        simpa [← Module.End.mul_apply, ← map_mul] using this
      exact sub_eq_zero.mp (Subtype.ext hdiff)
    · intro w
      have hw : w ∈ sumE.toSubmodule := hsumE_top ▸ Submodule.mem_top
      change w ∈ ⨆ q : G ⧸ T, Wlam.map (σ q.out) at hw
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hw
      obtain ⟨f, hf, rfl⟩ := hw
      refine ⟨fun q => ⟨σ q.out⁻¹ (f q), ?_⟩, ?_⟩
      · obtain ⟨u, hu, huq⟩ := hf q
        have : σ q.out⁻¹ (f q) = u := by
          rw [← huq, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        rwa [this]
      · change ∑ q : G ⧸ T, σ q.out (σ q.out⁻¹ (f q)) = f.sum fun _ x => x
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  let Φ : IndSpace T η0 →ₗ[ℂ] (Fin d → ℂ) := Ψ.comp (indSpaceEquiv T η0).toLinearMap
  have hΦ_bij : Function.Bijective Φ := hΨ_bij.comp (indSpaceEquiv T η0).bijective
  have hΦ_int : ∀ g : G, Φ.comp (indRep T η0 g) = (σ g).comp Φ := by
    intro g
    apply LinearMap.ext; intro f
    change ∑ q : G ⧸ T, σ q.out (f.1 (q.out⁻¹ * g)).1 =
      σ g (∑ q : G ⧸ T, σ q.out (f.1 q.out⁻¹).1)
    rw [map_sum]
    let eQ : G ⧸ T ≃ G ⧸ T :=
      { toFun := fun q => g • q
        invFun := fun q => g⁻¹ • q
        left_inv := fun q => by simp [smul_smul]
        right_inv := fun q => by simp [smul_smul] }
    rw [← Equiv.sum_comp eQ]
    refine Finset.sum_congr rfl fun r _ => ?_
    set q : G ⧸ T := g • r
    have ht_mem : q.out⁻¹ * g * r.out ∈ T := by
      have hr : (QuotientGroup.mk r.out : G ⧸ T) = r := QuotientGroup.out_eq' r
      have hq : (QuotientGroup.mk q.out : G ⧸ T) = g • r := QuotientGroup.out_eq' q
      have heq : (QuotientGroup.mk (g * r.out) : G ⧸ T) = QuotientGroup.mk q.out := by
        change g • (QuotientGroup.mk r.out : G ⧸ T) = QuotientGroup.mk q.out
        rw [hr, hq]
      have h1 := QuotientGroup.eq.mp heq.symm
      simpa [mul_assoc] using h1
    have hsplit : q.out⁻¹ * g = (q.out⁻¹ * g * r.out) * r.out⁻¹ := by group
    change σ q.out (f.1 (q.out⁻¹ * g)).1 = σ g (σ r.out (f.1 r.out⁻¹).1)
    rw [hsplit]
    have hf_eq := f.2 ⟨q.out⁻¹ * g * r.out, ht_mem⟩ r.out⁻¹
    rw [hf_eq]
    change σ q.out (σ (q.out⁻¹ * g * r.out) (f.1 r.out⁻¹).1) = σ g (σ r.out (f.1 r.out⁻¹).1)
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 1; group
  let eΦ : IndSpace T η0 ≃ₗ[ℂ] (Fin d → ℂ) := LinearEquiv.ofBijective Φ hΦ_bij
  have hη0_irr : η0.IsIrreducible := by
    have hInd_irr : IsSimpleOrder (Subrepresentation (indRep T η0)) := by
      let eSub : Subrepresentation (indRep T η0) ≃o Subrepresentation σ :=
        { toFun := fun S =>
            { toSubmodule := S.toSubmodule.map eΦ.toLinearMap
              apply_mem_toSubmodule := by
                rintro g _ ⟨f, hf, rfl⟩
                refine ⟨indRep T η0 g f, S.apply_mem_toSubmodule g hf, ?_⟩
                exact LinearMap.congr_fun (hΦ_int g) f }
          invFun := fun S =>
            { toSubmodule := S.toSubmodule.map eΦ.symm.toLinearMap
              apply_mem_toSubmodule := by
                rintro g _ ⟨w, hw, rfl⟩
                refine ⟨σ g w, S.apply_mem_toSubmodule g hw, ?_⟩
                apply eΦ.injective
                change eΦ (eΦ.symm (σ g w)) = eΦ (indRep T η0 g (eΦ.symm w))
                rw [eΦ.apply_symm_apply]
                have h1 := LinearMap.congr_fun (hΦ_int g) (eΦ.symm w)
                change eΦ (indRep T η0 g (eΦ.symm w)) = σ g (eΦ (eΦ.symm w)) at h1
                rw [eΦ.apply_symm_apply] at h1
                exact h1.symm }
          left_inv := fun S => by
            apply Subrepresentation.toSubmodule_injective
            ext f; simp only [Submodule.mem_map]
            constructor
            · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
              have heq : u = f := by simpa using h
              rwa [← heq]
            · intro hf
              exact ⟨eΦ f, ⟨f, hf, rfl⟩, eΦ.symm_apply_apply f⟩
          right_inv := fun S => by
            apply Subrepresentation.toSubmodule_injective
            ext w; simp only [Submodule.mem_map]
            constructor
            · rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
              have heq : u = w := by simpa using h
              rwa [← heq]
            · intro hw
              exact ⟨eΦ.symm w, ⟨w, hw, rfl⟩, eΦ.apply_symm_apply w⟩
          map_rel_iff' := by
            intro S₁ S₂
            change S₁.toSubmodule.map eΦ.toLinearMap ≤ S₂.toSubmodule.map eΦ.toLinearMap ↔
              S₁.toSubmodule ≤ S₂.toSubmodule
            constructor
            · intro h f hf
              obtain ⟨u, hu, heq⟩ := h ⟨f, hf, rfl⟩
              have : u = f := eΦ.injective heq
              rwa [← this]
            · rintro h _ ⟨f, hf, rfl⟩
              exact ⟨f, h hf, rfl⟩ }
      exact eSub.isSimpleOrder_iff.mpr hσ
    have hbot_ne : (⊥ : Subrepresentation η0) ≠ ⊤ := by
      intro h0
      have : (⟨u₀.1, hu₀_mem⟩ : Wlam) ∈ (⊥ : Subrepresentation η0).toSubmodule := by
        rw [h0]; trivial
      exact hu₀_ne (Subtype.ext (congr_arg (Subtype.val : Wlam → Fin d → ℂ)
        ((Submodule.mem_bot ℂ).mp this)))
    refine @IsSimpleOrder.mk (Subrepresentation η0) _ _ ⟨⟨⊥, ⊤, hbot_ne⟩⟩ fun S => ?_
    by_cases hbot : S = ⊥
    · exact Or.inl hbot
    · right
      let SInd : Subrepresentation (indRep T η0) :=
        { toSubmodule :=
            { carrier := {f : IndSpace T η0 | ∀ x : G, f.1 x ∈ S.toSubmodule}
              add_mem' := fun ha hb x => S.toSubmodule.add_mem (ha x) (hb x)
              zero_mem' := fun _ => S.toSubmodule.zero_mem
              smul_mem' := fun c _ ha x => S.toSubmodule.smul_mem c (ha x) }
          apply_mem_toSubmodule := fun g f hf x => hf (x * g) }
      have hSInd_ne : SInd ≠ ⊥ := by
        intro h0
        have hSnt : Nontrivial S.toSubmodule := by
          rw [Submodule.nontrivial_iff_ne_bot]
          intro hb; exact hbot (Subrepresentation.toSubmodule_injective hb)
        obtain ⟨s, hs0⟩ := exists_ne (0 : S.toSubmodule)
        let f : IndSpace T η0 := (indSpaceEquiv T η0).symm (Pi.single (M := fun _ : G ⧸ T => Wlam) q1 s.1)
        have hf_mem : f ∈ SInd := by
          intro x
          change ((indSpaceEquiv T η0).symm (Pi.single (M := fun _ : G ⧸ T => Wlam) q1 s.1)).1 x ∈ S.toSubmodule
          dsimp only [indSpaceEquiv, LinearEquiv.coe_symm_mk]
          by_cases hq1 : (QuotientGroup.mk (x⁻¹) : G ⧸ T) = q1
          · rw [show Pi.single (M := fun _ : G ⧸ T => Wlam) q1 s.1 (QuotientGroup.mk (x⁻¹)) = s.1 by
              rw [hq1, Pi.single_eq_same]]
            exact S.apply_mem_toSubmodule _ s.2
          · rw [Pi.single_eq_of_ne hq1, map_zero]
            exact S.toSubmodule.zero_mem
        have hf0 : f = 0 := by
          have : f ∈ (⊥ : Subrepresentation (indRep T η0)).toSubmodule := by
            rw [← h0]; exact hf_mem
          exact (Submodule.mem_bot ℂ).mp this
        have h1 := congr_fun (congr_arg (indSpaceEquiv T η0) hf0) q1
        rw [(indSpaceEquiv T η0).apply_symm_apply] at h1
        simp only [map_zero, Pi.zero_apply, Pi.single_eq_same] at h1
        exact hs0 (Subtype.ext h1)
      have hSInd_top : SInd = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top SInd).resolve_left hSInd_ne
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = ⊤
      rw [eq_top_iff]
      intro w _
      let f : IndSpace T η0 := (indSpaceEquiv T η0).symm (Pi.single (M := fun _ : G ⧸ T => Wlam) q1 w)
      have hf_in : f ∈ SInd := by rw [hSInd_top]; trivial
      have hw1 := hf_in q1.out⁻¹
      have heval : f.1 q1.out⁻¹ = w := by
        change (indSpaceEquiv T η0) f q1 = w
        rw [show (indSpaceEquiv T η0) f = Pi.single (M := fun _ : G ⧸ T => Wlam) q1 w from
          (indSpaceEquiv T η0).apply_symm_apply _]
        exact Pi.single_eq_same (M := fun _ : G ⧸ T => Wlam) q1 w
      rwa [heval] at hw1
  let d₀ := Module.finrank ℂ Wlam
  let eW : Wlam ≃ₗ[ℂ] (Fin d₀ → ℂ) := (Module.finBasis ℂ Wlam).equivFun
  let η : Representation ℂ T (Fin d₀ → ℂ) :=
    { toFun := fun t => eW.toLinearMap.comp ((η0 t).comp eW.symm.toLinearMap)
      map_one' := by ext v; simp
      map_mul' := fun t₁ t₂ => by ext v; simp [map_mul] }
  let eqvη : Representation.Equiv η0 η :=
    { toLinearEquiv := eW, isIntertwining' := fun t => by ext v; simp [η] }
  have hη_irr : η.IsIrreducible := isIrreducible_of_equiv eqvη hη0_irr
  have hdim : d = T.index * d₀ := by
    have h1 := eΦ.finrank_eq
    rw [finrank_indSpace T η0, Module.finrank_fin_fun] at h1
    exact h1.symm
  have hscalar : ∀ (a : A) (ha : a.1 ∈ T), η ⟨a.1, ha⟩ = (lam a : ℂ) • LinearMap.id := by
    intro a ha
    apply LinearMap.ext; intro v; funext i
    change eW (η0 ⟨a.1, ha⟩ (eW.symm v)) i = ((lam a : ℂ) • v) i
    have hact : η0 ⟨a.1, ha⟩ (eW.symm v) = (lam a : ℂ) • eW.symm v := by
      apply Subtype.ext; exact (eW.symm v).2 a
    rw [hact, map_smul, eW.apply_symm_apply]
  have hmul_char : ∀ (t : T) (a : A) (ha : a.1 ∈ T),
      η.character (t * ⟨a.1, ha⟩) = (lam a : ℂ) * η.character t := by
    intro t a ha
    change LinearMap.trace ℂ _ (η (t * ⟨a.1, ha⟩)) = (lam a : ℂ) * LinearMap.trace ℂ _ (η t)
    rw [map_mul, hscalar a ha, show η t * ((lam a : ℂ) • LinearMap.id) = (lam a : ℂ) • η t by
      apply LinearMap.ext; intro v; simp [Module.End.mul_apply]]
    rw [map_smul, smul_eq_mul]
  have hsupp : ∀ g : G, σ.character g ≠ 0 →
      ∃ (q : G ⧸ T) (h : q.out⁻¹ * g * q.out ∈ T), η.character ⟨q.out⁻¹ * g * q.out, h⟩ ≠ 0 := by
    intro g hg
    let eΨ : (G ⧸ T → Wlam) ≃ₗ[ℂ] (Fin d → ℂ) := LinearEquiv.ofBijective Ψ hΨ_bij
    let Tmap : (G ⧸ T → Wlam) →ₗ[ℂ] (G ⧸ T → Wlam) :=
      eΨ.symm.toLinearMap.comp ((σ g).comp eΨ.toLinearMap)
    have htr : σ.character g = LinearMap.trace ℂ (G ⧸ T → Wlam) Tmap := by
      change LinearMap.trace ℂ _ (σ g) = LinearMap.trace ℂ _ Tmap
      exact (LinearMap.trace_conj' (σ g) eΨ.symm).symm
    let bW := Module.finBasis ℂ Wlam
    let bAll := Pi.basis (fun _ : G ⧸ T => bW)
    have hdiag : ∀ (q : G ⧸ T) (i : Fin d₀),
        (Tmap (bAll ⟨q, i⟩)) q =
          if h : q.out⁻¹ * g * q.out ∈ T then η0 ⟨q.out⁻¹ * g * q.out, h⟩ (bW i) else 0 := by
      intro q i
      rw [Pi.basis_apply]
      set q' : G ⧸ T := g • q
      have ht_mem : q'.out⁻¹ * g * q.out ∈ T := by
        have hq : (QuotientGroup.mk q.out : G ⧸ T) = q := QuotientGroup.out_eq' q
        have hq' : (QuotientGroup.mk q'.out : G ⧸ T) = g • q := QuotientGroup.out_eq' q'
        have heq : (QuotientGroup.mk (g * q.out) : G ⧸ T) = QuotientGroup.mk q'.out := by
          change g • (QuotientGroup.mk q.out : G ⧸ T) = QuotientGroup.mk q'.out
          rw [hq, hq']
        simpa [mul_assoc] using QuotientGroup.eq.mp heq.symm
      let w' : Wlam := η0 ⟨q'.out⁻¹ * g * q.out, ht_mem⟩ (bW i)
      have hTsingle : Tmap (Pi.single (M := fun _ : G ⧸ T => Wlam) q (bW i)) =
          Pi.single (M := fun _ : G ⧸ T => Wlam) q' w' := by
        apply eΨ.injective
        change eΨ (eΨ.symm (σ g (eΨ (Pi.single (M := fun _ : G ⧸ T => Wlam) q (bW i))))) =
          eΨ (Pi.single (M := fun _ : G ⧸ T => Wlam) q' w')
        rw [eΨ.apply_symm_apply]
        have hL : eΨ (Pi.single (M := fun _ : G ⧸ T => Wlam) q (bW i)) = σ q.out (bW i).1 := by
          change ∑ r : G ⧸ T, σ r.out (Pi.single (M := fun _ : G ⧸ T => Wlam) q (bW i) r).1 = _
          rw [Finset.sum_eq_single q]
          · simp
          · intro r _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ q) h
        have hR : eΨ (Pi.single (M := fun _ : G ⧸ T => Wlam) q' w') = σ q'.out w'.1 := by
          change ∑ r : G ⧸ T, σ r.out (Pi.single (M := fun _ : G ⧸ T => Wlam) q' w' r).1 = _
          rw [Finset.sum_eq_single q']
          · simp
          · intro r _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ q') h
        rw [hL, hR]
        change σ g (σ q.out (bW i).1) = σ q'.out (σ (q'.out⁻¹ * g * q.out) (bW i).1)
        rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
        congr 1; group
      rw [hTsingle]
      have hiff : q' = q ↔ q.out⁻¹ * g * q.out ∈ T := by
        change g • q = q ↔ _
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        change (QuotientGroup.mk (g * q.out) : G ⧸ T) = QuotientGroup.mk q.out ↔ _
        rw [QuotientGroup.eq]
        constructor
        · intro h; have := Subgroup.inv_mem T h
          have heq : ((g * q.out)⁻¹ * q.out)⁻¹ = q.out⁻¹ * g * q.out := by group
          rwa [heq] at this
        · intro h; have := Subgroup.inv_mem T h
          have heq : (q.out⁻¹ * g * q.out)⁻¹ = (g * q.out)⁻¹ * q.out := by group
          rwa [heq] at this
      split_ifs with hmem
      · have hqeq : q' = q := hiff.mpr hmem
        rw [hqeq, Pi.single_eq_same]
        simp only [w']
        congr 2; apply Subtype.ext; change q'.out⁻¹ * g * q.out = q.out⁻¹ * g * q.out; rw [hqeq]
      · have hqne : q ≠ q' := fun h => hmem (hiff.mp h.symm)
        exact Pi.single_eq_of_ne (M := fun _ : G ⧸ T => Wlam) hqne w'
    by_contra hall
    push Not at hall
    apply hg
    rw [htr, LinearMap.trace_eq_matrix_trace ℂ bAll Tmap, Matrix.trace, Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hmem : q.out⁻¹ * g * q.out ∈ T
    · have h0 := hall q hmem
      rw [← congr_fun (Representation.char_iso eqvη) ⟨q.out⁻¹ * g * q.out, hmem⟩] at h0
      rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ bW (η0 ⟨q.out⁻¹ * g * q.out, hmem⟩),
        Matrix.trace] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
      have hrepr : bAll.repr (Tmap (bAll ⟨q, i⟩)) ⟨q, i⟩ = bW.repr ((Tmap (bAll ⟨q, i⟩)) q) i := rfl
      simp [hrepr, hdiag q i, hmem]
    · refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
      have hrepr : bAll.repr (Tmap (bAll ⟨q, i⟩)) ⟨q, i⟩ = bW.repr ((Tmap (bAll ⟨q, i⟩)) q) i := rfl
      simp [hrepr, hdiag q i, hmem]
  exact ⟨lam, d₀, η, hAT, hη_irr, hdim, hscalar, hmul_char, hsupp⟩

/-! ### Unitary Averaging & Character Orthogonality -/

/-- Unitary averaging gives `ρ.character g⁻¹ = star (ρ.character g)` and `‖ρ.character g‖ ≤ d`. -/
theorem char_inv_eq_conj_and_norm_le {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) (g : G) :
    ρ.character g⁻¹ = starRingEnd ℂ (ρ.character g) ∧ ‖ρ.character g‖ ≤ (d : ℝ) := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    have htr0 : ∀ h : G, ρ.character h = 0 := fun h => by
      rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 0)) (ρ h)]
      simp [Matrix.trace]
    simp [htr0]
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
  let B : (Fin d → ℂ) → (Fin d → ℂ) → ℂ := fun u v =>
    ∑ x : G, ∑ i : Fin d, starRingEnd ℂ (ρ x u i) * ρ x v i
  have hB_inv : ∀ (h : G) (u v : Fin d → ℂ), B (ρ h u) (ρ h v) = B u v := by
    intro h u v
    change ∑ x : G, ∑ i : Fin d, starRingEnd ℂ (ρ x (ρ h u) i) * ρ x (ρ h v) i = _
    have hmul : ∀ x : G, ρ x (ρ h u) = ρ (x * h) u := fun x => by rw [map_mul, Module.End.mul_apply]
    have hmul' : ∀ x : G, ρ x (ρ h v) = ρ (x * h) v := fun x => by rw [map_mul, Module.End.mul_apply]
    simp_rw [hmul, hmul']
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl)
  have hB_conj : ∀ u v, starRingEnd ℂ (B u v) = B v u := by
    intro u v
    simp only [B, map_sum, map_mul, starRingEnd_self_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hB_add_right : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂ := by
    intro u v₁ v₂
    simp only [B, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hB_smul_right : ∀ c u v, B u (c • v) = c * B u v := by
    intro c u v
    simp only [B, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring
  have hB_smul_left : ∀ c u v, B (c • u) v = starRingEnd ℂ c * B u v := by
    intro c u v
    rw [← hB_conj, hB_smul_right, map_mul, hB_conj]
  have hB_add_left : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v := by
    intro u₁ u₂ v
    rw [← hB_conj, hB_add_right, map_add, hB_conj, hB_conj]
  have hB_self_re : ∀ u, (B u u).re = ∑ x : G, ∑ i : Fin d, ‖ρ x u i‖ ^ 2 := by
    intro u
    simp only [B, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    have hmul := Complex.mul_conj (ρ x u i)
    rw [mul_comm] at hmul
    rw [hmul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hB_self_im : ∀ u, (B u u).im = 0 := by
    intro u
    simp only [B, Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun i _ => ?_
    have hmul := Complex.mul_conj (ρ x u i)
    rw [mul_comm] at hmul
    rw [hmul, Complex.ofReal_im]
  have hB_pos : ∀ u, u ≠ 0 → 0 < (B u u).re := by
    intro u hu
    rw [hB_self_re]
    have h1 : 0 < ∑ i : Fin d, ‖ρ 1 u i‖ ^ 2 := by
      have hex : ∃ i : Fin d, u i ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ _, ?_⟩
      simp [hi₀]
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun x : G => ∑ i : Fin d, ‖ρ x u i‖ ^ 2)
      (fun x _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ 1))
  have hB_cs : ∀ u v, ‖B u v‖ ^ 2 ≤ (B u u).re * (B v v).re := by
    intro u v
    by_cases hu : u = 0
    · subst hu; simp [B]
    · have hupos : 0 < (B u u).re := hB_pos u hu
      have hBuu_ne : B u u ≠ 0 := fun h => hupos.ne' (by rw [h]; simp)
      let t : ℂ := B u v / B u u
      have h0 : 0 ≤ (B (v - t • u) (v - t • u)).re := by
        rw [hB_self_re]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : B (v - t • u) (v - t • u) = B v v - (starRingEnd ℂ (B u v) * B u v) / B u u := by
        have hsub : v - t • u = v + (-t) • u := by rw [neg_smul, sub_eq_add_neg]
        rw [hsub, hB_add_left, hB_add_right, hB_add_right, hB_smul_left, hB_smul_right,
          hB_smul_left, hB_smul_right, map_neg]
        rw [show B v u = starRingEnd ℂ (B u v) from (hB_conj u v).symm]
        have ht_conj : starRingEnd ℂ t = starRingEnd ℂ (B u v) / B u u := by
          simp only [t, map_div₀]
          congr 1
          exact Complex.ext (by simp) (by simp [hB_self_im u])
        simp only [t]
        rw [ht_conj]
        field_simp [hBuu_ne]
        ring
      rw [hexp] at h0
      have hre : (B v v - (starRingEnd ℂ (B u v) * B u v) / B u u).re =
          (B v v).re - ‖B u v‖ ^ 2 / (B u u).re := by
        have hnum : starRingEnd ℂ (B u v) * B u v = ((‖B u v‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hden : B u u = (((B u u).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hB_self_im u])
        rw [hnum, hden, ← Complex.ofReal_div, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
      rw [hre] at h0
      have hle : ‖B u v‖ ^ 2 / (B u u).re ≤ (B v v).re := sub_nonneg.mp h0
      rwa [div_le_iff₀ hupos, mul_comm] at hle
  have hex_onb : ∀ (k : ℕ) (hk : k ≤ d),
      ∃ f : Fin k → (Fin d → ℂ),
        (∀ i j : Fin k, B (f i) (f j) = if i = j then 1 else 0) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨f, hf⟩ := ih (by omega)
      let L : (Fin d → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
        { toFun := fun v (i : Fin k) => B (f i) v
          map_add' := fun v₁ v₂ => by funext i; exact hB_add_right _ _ _
          map_smul' := fun c v => by funext i; exact hB_smul_right _ _ _ }
      have horth_pos : 0 < Module.finrank ℂ (LinearMap.ker L) := by
        have hrk := LinearMap.finrank_range_add_finrank_ker L
        have hle : Module.finrank ℂ (LinearMap.range L) ≤ k := by
          calc Module.finrank ℂ (LinearMap.range L)
              ≤ Module.finrank ℂ (Fin k → ℂ) := Submodule.finrank_le _
            _ = k := Module.finrank_fin_fun ℂ
        rw [Module.finrank_fin_fun] at hrk
        omega
      have : Nontrivial (LinearMap.ker L) := (Module.finrank_pos_iff (R := ℂ)).mp horth_pos
      obtain ⟨⟨w, hw⟩, hw0⟩ := exists_ne (0 : LinearMap.ker L)
      have hw_ne : w ≠ 0 := fun h => hw0 (Subtype.ext h)
      have hw_pos : 0 < (B w w).re := hB_pos w hw_ne
      let r : ℝ := Real.sqrt (B w w).re
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
      let w' : Fin d → ℂ := ((r⁻¹ : ℝ) : ℂ) • w
      have hBw' : B w' w' = 1 := by
        rw [hB_smul_left, hB_smul_right, Complex.conj_ofReal]
        have hden : B w w = (((B w w).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hB_self_im w])
        rw [hden, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have hr2 : r⁻¹ * (r⁻¹ * (B w w).re) = 1 := by
          have : r * r = (B w w).re := Real.mul_self_sqrt (le_of_lt hw_pos)
          field_simp [hr_pos.ne']
          linarith
        rw [hr2]; simp
      let f' : Fin (k + 1) → (Fin d → ℂ) := Fin.snoc f w'
      refine ⟨f', fun i j => ?_⟩
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => simpa [f'] using hBw'
        | cast j' =>
          have hne : (Fin.last k : Fin (k + 1)) ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
          simp only [f', Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
          rw [← hB_conj, hB_smul_right]
          have h0 : B (f j') w = 0 := congr_fun (LinearMap.mem_ker.mp hw) j'
          rw [h0, mul_zero, map_zero]
      | cast i' =>
        cases j using Fin.lastCases with
        | last =>
          have hne : i'.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last i').ne
          simp only [f', Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
          rw [hB_smul_right]
          have h0 : B (f i') w = 0 := congr_fun (LinearMap.mem_ker.mp hw) i'
          rw [h0, mul_zero]
        | cast j' =>
          simp only [f', Fin.snoc_castSucc, Fin.castSucc_inj]
          exact hf i' j'
  obtain ⟨f, hf⟩ := hex_onb d le_rfl
  have hf_lin : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : B (f i) (∑ j : Fin d, c j • f j) = 0 := by rw [hc]; simp [B]
    have hsum : ∀ s : Finset (Fin d), B (f i) (∑ j ∈ s, c j • f j) = ∑ j ∈ s, c j * B (f i) (f j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [B]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hB_add_right, hB_smul_right, ih]
    rw [hsum Finset.univ] at h0
    simp_rw [hf] at h0
    simpa using h0
  let b : Module.Basis (Fin d) ℂ (Fin d → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hf_lin (by simp)
  have hb_repr : ∀ (v : Fin d → ℂ) (i : Fin d), b.repr v i = B (f i) v := by
    intro v i
    have hv := b.sum_repr v
    have h1 : B (f i) v = B (f i) (∑ j : Fin d, b.repr v j • f j) := by
      conv_lhs => rw [← hv]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [b]
    have hsum : ∀ s : Finset (Fin d), B (f i) (∑ j ∈ s, b.repr v j • f j) =
        ∑ j ∈ s, b.repr v j * B (f i) (f j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [B]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hB_add_right, hB_smul_right, ih]
    rw [h1, hsum Finset.univ]
    simp_rw [hf]
    simp
  have htr : ∀ h : G, ρ.character h = ∑ i : Fin d, B (f i) (ρ h (f i)) := by
    intro h
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b (ρ h), Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hb_repr, b, coe_basisOfLinearIndependentOfCardEqFinrank]
  constructor
  · rw [htr g⁻¹, htr g, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB_conj, ← hB_inv g⁻¹ (ρ g (f i)) (f i)]
    simp [← Module.End.mul_apply, ← map_mul]
  · rw [htr g]
    calc ‖∑ i : Fin d, B (f i) (ρ g (f i))‖
        ≤ ∑ i : Fin d, ‖B (f i) (ρ g (f i))‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hcs := hB_cs (f i) (ρ g (f i))
        have h1 : B (ρ g (f i)) (ρ g (f i)) = 1 := by rw [hB_inv g, hf i i]; simp
        have h2 : B (f i) (f i) = 1 := by rw [hf i i]; simp
        rw [h1, h2] at hcs
        simp only [Complex.one_re, mul_one] at hcs
        nlinarith [norm_nonneg (B (f i) (ρ g (f i)))]
      _ = (d : ℝ) := by simp

theorem char_inv_eq_conj {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) (g : G) :
    ρ.character g⁻¹ = starRingEnd ℂ (ρ.character g) :=
  (char_inv_eq_conj_and_norm_le ρ g).1

theorem char_norm_le_deg {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) (g : G) :
    ‖ρ.character g‖ ≤ (d : ℝ) :=
  (char_inv_eq_conj_and_norm_le ρ g).2

/-- Character orthogonality norm-squared identity: for any irreducible `ρ` of finite `G`,
`∑ g : G, ‖ρ.character g‖ ^ 2 = Nat.card G`. -/
theorem char_orthogonality_norm_sq {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) (hirr : ρ.IsIrreducible) :
    ∑ g : G, ‖ρ.character g‖ ^ 2 = (Nat.card G : ℝ) := by
  have horth := Representation.char_orthonormal (ρ := ρ) (σ := ρ)
  have hne : Nonempty (Representation.Equiv ρ ρ) := ⟨Representation.Equiv.refl ρ⟩
  simp only [hne, ↓reduceIte] at horth
  have hcard_ne : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hsumC : ∑ g : G, ρ.character g * ρ.character g⁻¹ = (Nat.card G : ℂ) := by
    have := congr_arg (fun z : ℂ => (Nat.card G : ℂ) * z) horth
    simpa [mul_inv_cancel_left₀ hcard_ne] using this
  have hterm : ∀ g : G, ρ.character g * ρ.character g⁻¹ = ((‖ρ.character g‖ ^ 2 : ℝ) : ℂ) := by
    intro g
    rw [char_inv_eq_conj ρ g, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm] at hsumC
  rw [← Complex.ofReal_sum] at hsumC
  exact Complex.ofReal_injective (by simpa using hsumC)

/-! ### Central Character (Schur's Lemma) & Proof of Section 6 `D_0(4) = 1` (`C22`) -/

theorem exists_central_scalar {G : Type*} [Group G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) (hirr : ρ.IsIrreducible) (z : Subgroup.center G) :
    ∃ c : ℂ, ρ z.1 = c • LinearMap.id := by
  have hbij := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)
  let f : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := ρ z.1
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro v
        change ρ z.1 (ρ g v) = ρ g (ρ z.1 v)
        rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, z.2.comm g] }
  obtain ⟨c, hc⟩ := hbij.2 f
  refine ⟨c, ?_⟩
  apply LinearMap.ext; intro v
  exact congr_arg (fun φ : Representation.IntertwiningMap ρ ρ => φ v) hc.symm

/-- By Schur's lemma over `ℂ`, every central element `z ∈ Z(G)` acts by a scalar on an
irreducible complex representation `ρ`. -/
noncomputable def centralChar {G : Type*} [Group G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) (hirr : ρ.IsIrreducible) :
    Subgroup.center G →* ℂˣ :=
  let cfun : Subgroup.center G → ℂ := fun z => Classical.choose (exists_central_scalar ρ hirr z)
  have hcfun : ∀ z : Subgroup.center G, ρ z.1 = cfun z • LinearMap.id :=
    fun z => Classical.choose_spec (exists_central_scalar ρ hirr z)
  have hd : 0 < d := isIrrChar_deg_pos hirr
  have hscalar_inj : ∀ a b : ℂ, (a • LinearMap.id : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) =
      b • LinearMap.id → a = b := by
    intro a b h
    have hv := congr_fun (LinearMap.congr_fun h (fun _ => 1)) ⟨0, hd⟩
    simpa using hv
  have hmul : ∀ z₁ z₂ : Subgroup.center G, cfun (z₁ * z₂) = cfun z₁ * cfun z₂ := by
    intro z₁ z₂
    apply hscalar_inj
    rw [← hcfun (z₁ * z₂), Subgroup.coe_mul, map_mul, hcfun z₁, hcfun z₂]
    apply LinearMap.ext; intro v; funext i
    change cfun z₁ * (cfun z₂ * v i) = (cfun z₁ * cfun z₂) * v i
    ring
  have hone : cfun 1 = 1 := by
    apply hscalar_inj
    rw [← hcfun 1, Subgroup.coe_one, map_one, one_smul]; rfl
  { toFun := fun z =>
      { val := cfun z
        inv := cfun z⁻¹
        val_inv := by rw [← hmul z z⁻¹, mul_inv_cancel, hone]
        inv_val := by rw [← hmul z⁻¹ z, inv_mul_cancel, hone] }
    map_one' := Units.ext hone
    map_mul' := fun z₁ z₂ => Units.ext (hmul z₁ z₂) }

theorem centralChar_spec {G : Type*} [Group G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) (hirr : ρ.IsIrreducible) (z : Subgroup.center G) :
    ρ z.1 = (centralChar ρ hirr z : ℂ) • LinearMap.id :=
  Classical.choose_spec (exists_central_scalar ρ hirr z)

theorem char_mul_central {G : Type*} [Group G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) (hirr : ρ.IsIrreducible)
    (g : G) (z : Subgroup.center G) :
    ρ.character (g * z.1) = (centralChar ρ hirr z : ℂ) * ρ.character g := by
  change LinearMap.trace ℂ _ (ρ (g * z.1)) = _
  rw [map_mul, centralChar_spec ρ hirr z,
    show ρ g * ((centralChar ρ hirr z : ℂ) • LinearMap.id) = (centralChar ρ hirr z : ℂ) • ρ g by
      apply LinearMap.ext; intro v; simp [Module.End.mul_apply]]
  rw [map_smul, smul_eq_mul]
  rfl

theorem centralChar_norm_one {G : Type*} [Group G] [Finite G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) (hirr : ρ.IsIrreducible) (z : Subgroup.center G) :
    ‖(centralChar ρ hirr z : ℂ)‖ = 1 := by
  let _ : Fintype (Subgroup.center G) := Fintype.ofFinite _
  have hpow : (centralChar ρ hirr z : ℂ) ^ (Nat.card (Subgroup.center G)) = 1 := by
    have h1 : centralChar ρ hirr (z ^ Nat.card (Subgroup.center G)) = 1 := by
      rw [Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
    rw [map_pow] at h1
    exact (Units.val_pow_eq_pow_val _ _).symm.trans (congr_arg Units.val h1)
  have hnorm : ‖(centralChar ρ hirr z : ℂ)‖ ^ (Nat.card (Subgroup.center G)) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Nat.card (Subgroup.center G) := Nat.card_pos
  have hnonneg : 0 ≤ ‖(centralChar ρ hirr z : ℂ)‖ := norm_nonneg _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖(centralChar ρ hirr z : ℂ)‖ ^ Nat.card (Subgroup.center G) < 1 ^ Nat.card (Subgroup.center G) :=
      pow_lt_pow_left₀ hlt hnonneg hpos.ne'
    rw [one_pow] at this
    linarith
  · have : 1 ^ Nat.card (Subgroup.center G) < ‖(centralChar ρ hirr z : ℂ)‖ ^ Nat.card (Subgroup.center G) :=
      pow_lt_pow_left₀ hgt zero_le_one hpos.ne'
    rw [one_pow] at this
    linarith

/-- Proof of Section 6 (`D_0(4) = 1`): if `Q ◁ G` is a finite `p`-group with `|G : Q| ≤ 4`
such that every `θ ∈ Irr(Q)` has `⋃_{g ∈ G} supp(θ^g) = Q`, then `Q` is abelian. -/
theorem sec_6_D0_le_4_proved (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G]
    (Q : Subgroup G) [Q.Normal] (hQ : IsPGroup p Q) (hidx : Q.index ≤ 4)
    (hcov : ∀ θ : Q → ℂ, IsIrrChar θ → ∀ x : Q, ∃ g : G,
      θ ⟨g * (x : G) * g⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⟩ ≠ 0) :
    IsMulCommutative Q := by
  classical
  by_contra hnonab
  let K : Subgroup Q := Subgroup.lowerCentralSeries (⊤ : Subgroup Q) 2
  have hK_norm : K.Normal := inferInstance
  have hQnil : Group.IsNilpotent Q := hQ.isNilpotent
  have hQ'_ne : commutator Q ≠ ⊥ := by
    intro h0
    apply hnonab
    constructor; constructor
    intro a b
    have hmem : a * b * a⁻¹ * b⁻¹ ∈ commutator Q :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h0, Subgroup.mem_bot] at hmem
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [hmem]
      _ = b * a := one_mul _
  have hK_lt : K < commutator Q := by
    have hle' : K ≤ commutator Q := by
      have h1 : Subgroup.lowerCentralSeries (⊤ : Subgroup Q) 1 = commutator Q := rfl
      rw [← h1]
      exact Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup Q) (by omega)
    refine lt_of_le_of_ne hle' ?_
    intro heq
    have hconst : ∀ n : ℕ, Subgroup.lowerCentralSeries (⊤ : Subgroup Q) (n + 1) = commutator Q := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        change ⁅Subgroup.lowerCentralSeries (⊤ : Subgroup Q) (n + 1), ⊤⁆ = commutator Q
        rw [ih]
        exact heq
    obtain ⟨m, hm⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries (⊤ : Subgroup Q)).mp inferInstance
    have hbot := hconst m
    have hm1 : Subgroup.lowerCentralSeries (⊤ : Subgroup Q) (m + 1) = ⊥ :=
      eq_bot_iff.mpr ((Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup Q) (Nat.le_succ m)).trans (le_of_eq hm))
    rw [hm1] at hbot
    exact hQ'_ne hbot.symm
  let Qbar := Q ⧸ K
  have hQbar_nonab : ¬ IsMulCommutative Qbar := by
    intro hcomm
    apply hK_lt.ne
    apply le_antisymm (le_of_lt hK_lt)
    change ⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ ≤ K
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk (a * b * a⁻¹ * b⁻¹) : Qbar) = 1
    have hc := hcomm.is_comm.comm (QuotientGroup.mk a : Qbar) (QuotientGroup.mk b : Qbar)
    have h1 : (QuotientGroup.mk a : Qbar) * QuotientGroup.mk b * (QuotientGroup.mk a)⁻¹ *
        (QuotientGroup.mk b)⁻¹ = 1 := by
      rw [hc]; group
    simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using h1
  have hQbar_p : IsPGroup p Qbar := hQ.to_quotient K
  have hQbar_class2 : commutator Qbar ≤ Subgroup.center Qbar := by
    change ⁅(⊤ : Subgroup Qbar), (⊤ : Subgroup Qbar)⁆ ≤ Subgroup.center Qbar
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_center_iff]
    intro c
    induction a using QuotientGroup.induction_on with
    | H x =>
      induction b using QuotientGroup.induction_on with
      | H y =>
        induction c using QuotientGroup.induction_on with
        | H z =>
          have hmem : ⁅⁅x, y⁆, z⁆ ∈ K := by
            have hxy : ⁅x, y⁆ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup Q) 1 :=
              Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
            exact Subgroup.commutator_mem_commutator hxy (Subgroup.mem_top z)
          have h1 : (QuotientGroup.mk ⁅⁅x, y⁆, z⁆ : Qbar) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr hmem
          have h2 : ⁅⁅(QuotientGroup.mk x : Qbar), (QuotientGroup.mk y : Qbar)⁆, (QuotientGroup.mk z : Qbar)⁆ = 1 := by
            simpa [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv] using h1
          rw [commutatorElement_def] at h2
          set c : Qbar := ⁅(QuotientGroup.mk x : Qbar), (QuotientGroup.mk y : Qbar)⁆
          set z' : Qbar := (QuotientGroup.mk z : Qbar)
          calc z' * c = (c * z' * c⁻¹ * z'⁻¹)⁻¹ * (c * z') := by group
            _ = 1⁻¹ * (c * z') := by rw [h2]
            _ = c * z' := by simp
  obtain ⟨d, ρ, hirr, hd2⟩ := exists_nonlinear_isIrr_of_not_comm hQbar_nonab
  let lam := centralChar ρ hirr
  let Z₀ : Subgroup Qbar :=
    { carrier := {x : Qbar | ∀ y : Qbar, lam ⟨⁅x, y⁆, hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))⟩ = 1}
      mul_mem' := fun {x₁ x₂} hx₁ hx₂ y => by
        have hc1 : ⁅x₁, y⁆ ∈ Subgroup.center Qbar :=
          hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top x₁) (Subgroup.mem_top y))
        have hc2 : ⁅x₂, y⁆ ∈ Subgroup.center Qbar :=
          hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top x₂) (Subgroup.mem_top y))
        have hcomm : ⁅x₁ * x₂, y⁆ = ⁅x₁, y⁆ * ⁅x₂, y⁆ := by
          have hxy : x₂ * y = ⁅x₂, y⁆ * y * x₂ := by rw [commutatorElement_def]; group
          have hcent : x₁ * ⁅x₂, y⁆ = ⁅x₂, y⁆ * x₁ := (hc2.comm x₁).symm
          calc ⁅x₁ * x₂, y⁆
              = x₁ * (x₂ * y) * x₂⁻¹ * x₁⁻¹ * y⁻¹ := by rw [commutatorElement_def]; group
            _ = x₁ * (⁅x₂, y⁆ * y * x₂) * x₂⁻¹ * x₁⁻¹ * y⁻¹ := by rw [hxy]
            _ = (x₁ * ⁅x₂, y⁆) * y * x₁⁻¹ * y⁻¹ := by group
            _ = (⁅x₂, y⁆ * x₁) * y * x₁⁻¹ * y⁻¹ := by rw [hcent]
            _ = ⁅x₂, y⁆ * ⁅x₁, y⁆ := by rw [commutatorElement_def]; group
            _ = ⁅x₁, y⁆ * ⁅x₂, y⁆ := (hc1.comm _).symm
        have heq : (⟨⁅x₁ * x₂, y⁆, hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top (x₁ * x₂)) (Subgroup.mem_top y))⟩ : Subgroup.center Qbar) =
            ⟨⁅x₁, y⁆, hc1⟩ * ⟨⁅x₂, y⁆, hc2⟩ := Subtype.ext hcomm
        rw [heq, map_mul, hx₁ y, hx₂ y, one_mul]
      one_mem' := fun y => by
        have h1 : (⟨⁅(1 : Qbar), y⁆, hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top 1) (Subgroup.mem_top y))⟩ : Subgroup.center Qbar) = 1 := by
          apply Subtype.ext; simp
        rw [h1, map_one]
      inv_mem' := fun {x} hx y => by
        have hc : ⁅x, y⁆ ∈ Subgroup.center Qbar :=
          hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
        have hcomm : ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
          have hxy : x * y = ⁅x, y⁆ * y * x := by rw [commutatorElement_def]; group
          apply mul_right_cancel (b := ⁅x, y⁆)
          rw [inv_mul_cancel]
          have hcx := (hc.comm (x⁻¹ * y * x * y⁻¹)).symm
          have hcx2 := (hc.comm x⁻¹).symm
          calc ⁅x⁻¹, y⁆ * ⁅x, y⁆
              = x⁻¹ * y * x * y⁻¹ * ⁅x, y⁆ := by rw [commutatorElement_def]; group
            _ = ⁅x, y⁆ * (x⁻¹ * y * x * y⁻¹) := hcx
            _ = (⁅x, y⁆ * x⁻¹) * y * x * y⁻¹ := by group
            _ = (x⁻¹ * ⁅x, y⁆) * y * x * y⁻¹ := by rw [← hcx2]
            _ = x⁻¹ * (⁅x, y⁆ * y * x) * y⁻¹ := by group
            _ = x⁻¹ * (x * y) * y⁻¹ := by rw [← hxy]
            _ = 1 := by group
        have heq : (⟨⁅x⁻¹, y⁆, hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top x⁻¹) (Subgroup.mem_top y))⟩ : Subgroup.center Qbar) =
            (⟨⁅x, y⁆, hc⟩ : Subgroup.center Qbar)⁻¹ := Subtype.ext hcomm
        rw [heq, map_inv, hx y, inv_one] }
  have hρ_zero : ∀ x : Qbar, x ∉ Z₀ → ρ.character x = 0 := by
    intro x hx
    have hex : ∃ y : Qbar, lam ⟨⁅x, y⁆, hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))⟩ ≠ 1 := by
      by_contra hall; push Not at hall; exact hx hall
    obtain ⟨y, hy⟩ := hex
    let z : Subgroup.center Qbar := ⟨⁅x, y⁆, hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))⟩
    have hconj : y * x * y⁻¹ = x * z.1⁻¹ := by
      have hc : z.1⁻¹ * x = x * z.1⁻¹ := ((Subgroup.inv_mem _ z.2).comm x).eq
      rw [← hc]
      change y * x * y⁻¹ = ⁅x, y⁆⁻¹ * x
      rw [commutatorElement_def]; group
    have h1 : ρ.character x = (lam z⁻¹ : ℂ) * ρ.character x := by
      calc ρ.character x = ρ.character (y * x * y⁻¹) := (ρ.char_conj x y).symm
        _ = ρ.character (x * z⁻¹.1) := by rw [hconj]; rfl
        _ = (lam z⁻¹ : ℂ) * ρ.character x := char_mul_central ρ hirr x z⁻¹
    have hlam_ne : (lam z⁻¹ : ℂ) ≠ 1 := by
      intro h
      apply hy
      have h2 : lam z⁻¹ = 1 := Units.ext h
      rw [map_inv, inv_eq_one] at h2
      exact h2
    have hsub : ((lam z⁻¹ : ℂ) - 1) * ρ.character x = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlam_ne)
  have hZ₀_norm : Z₀.Normal := by
    constructor
    intro x hx g y
    have hcomm_eq : ⁅g * x * g⁻¹, y⁆ = ⁅x, g⁻¹ * y * g⁆ := by
      have hc : ⁅x, g⁻¹ * y * g⁆ ∈ Subgroup.center Qbar :=
        hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      have h1 : g * ⁅x, g⁻¹ * y * g⁆ * g⁻¹ = ⁅g * x * g⁻¹, y⁆ := by
        rw [commutatorElement_def, commutatorElement_def]; group
      rw [← h1, ← (hc.comm g).eq, mul_inv_cancel_right]
    have heq : (⟨⁅g * x * g⁻¹, y⁆, hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))⟩ : Subgroup.center Qbar) =
        ⟨⁅x, g⁻¹ * y * g⁆, hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))⟩ :=
      Subtype.ext hcomm_eq
    rw [heq]
    exact hx (g⁻¹ * y * g)
  have hZ₀_ne_top : Z₀ ≠ ⊤ := by
    intro htop
    have hcomm_ρ : ∀ a b : Qbar, ρ (a * b) = ρ (b * a) := by
      intro a b
      have hc : ⁅a, b⁆ ∈ Subgroup.center Qbar :=
        hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
      have hab : a * b = b * a * ⁅a, b⁆ := by
        have h1 : a * b = ⁅a, b⁆ * (b * a) := by rw [commutatorElement_def]; group
        rw [h1, hc.comm (b * a)]
      have hlam1 : lam ⟨⁅a, b⁆, hc⟩ = 1 := (htop ▸ Subgroup.mem_top a : a ∈ Z₀) b
      rw [hab, map_mul, centralChar_spec ρ hirr ⟨⁅a, b⁆, hc⟩, hlam1]
      simp [← Module.End.one_eq_id]
    have hbij := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)
    have hscal : ∀ g : Qbar, ∃ c : ℂ, ρ g = c • LinearMap.id := by
      intro g
      let f : Representation.IntertwiningMap ρ ρ :=
        { toLinearMap := ρ g
          isIntertwining' := fun h => by
            apply LinearMap.ext; intro v; change ρ g (ρ h v) = ρ h (ρ g v)
            rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, hcomm_ρ g h] }
      obtain ⟨c, hc⟩ := hbij.2 f
      exact ⟨c, by apply LinearMap.ext; intro v; exact congr_arg (fun φ : Representation.IntertwiningMap ρ ρ => φ v) hc.symm⟩
    let e0 : Fin d → ℂ := Pi.single ⟨0, by omega⟩ 1
    let S : Subrepresentation ρ :=
      { toSubmodule := Submodule.span ℂ {e0}
        apply_mem_toSubmodule := fun g v hv => by
          obtain ⟨c, hc⟩ := hscal g
          rw [hc]
          exact Submodule.smul_mem _ c hv }
    have hSne : S ≠ ⊥ := by
      intro h0
      have : e0 ∈ (⊥ : Subrepresentation ρ).toSubmodule := by
        rw [← h0]
        exact Submodule.subset_span (Set.mem_singleton e0)
      have h1 := congr_fun ((Submodule.mem_bot ℂ).mp this) ⟨0, by omega⟩
      simp [e0] at h1
    have hStop : S.toSubmodule = ⊤ :=
      congr_arg Subrepresentation.toSubmodule ((IsSimpleOrder.eq_bot_or_eq_top S).resolve_left hSne)
    have hd1 : d ≤ 1 := by
      calc d = Module.finrank ℂ (Fin d → ℂ) := by simp
        _ = Module.finrank ℂ S.toSubmodule := by rw [hStop, finrank_top]
        _ ≤ ({e0} : Finset (Fin d → ℂ)).card := by
          simpa using finrank_span_le_card ({e0} : Set (Fin d → ℂ))
        _ = 1 := Finset.card_singleton e0
    omega
  have hZ₀_idx_ge4 : 4 ≤ Z₀.index := by
    have hQquot_p : IsPGroup p (Qbar ⧸ Z₀) := hQbar_p.to_quotient Z₀
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hQquot_p
    have hcard_idx : Z₀.index = p ^ m := hm
    have hm_ne0 : m ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hcard_idx
      exact hZ₀_ne_top (Subgroup.index_eq_one.mp hcard_idx)
    have hm_ne1 : m ≠ 1 := by
      intro h1
      rw [h1, pow_one] at hcard_idx
      have hcyc : IsCyclic (Qbar ⧸ Z₀) := isCyclic_of_prime_card (by simpa [h1] using hm)
      obtain ⟨q₀, hq₀⟩ := hcyc.exists_generator
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z₀ q₀
      have hg_mem : g ∈ Z₀ := by
        intro y
        obtain ⟨k, hk⟩ := hq₀ (QuotientGroup.mk y : Qbar ⧸ Z₀)
        have hzk : (g ^ k)⁻¹ * y ∈ Z₀ := by
          rw [← QuotientGroup.eq]
          simpa [QuotientGroup.mk_zpow] using hk
        set z := (g ^ k)⁻¹ * y
        have hy_eq : y = g ^ k * z := by show y = g ^ k * ((g ^ k)⁻¹ * y); group
        rw [hy_eq]
        have hcomm_split : ⁅g, g ^ k * z⁆ = ⁅g, z⁆ := by
          have hc : ⁅g, z⁆ ∈ Subgroup.center Qbar :=
            hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top z))
          have hgz : g * z = ⁅g, z⁆ * z * g := by rw [commutatorElement_def]; group
          have hggk : g * g ^ k = g ^ k * g := (Commute.self_zpow g k).eq
          calc ⁅g, g ^ k * z⁆
              = (g * g ^ k) * z * g⁻¹ * z⁻¹ * (g ^ k)⁻¹ := by rw [commutatorElement_def]; group
            _ = g ^ k * (g * z) * g⁻¹ * z⁻¹ * (g ^ k)⁻¹ := by rw [hggk]; group
            _ = g ^ k * (⁅g, z⁆ * z * g) * g⁻¹ * z⁻¹ * (g ^ k)⁻¹ := by rw [hgz]
            _ = g ^ k * ⁅g, z⁆ * (g ^ k)⁻¹ := by group
            _ = ⁅g, z⁆ := by rw [← (hc.comm (g ^ k)).eq, mul_inv_cancel_right]
        have hinv : ⁅g, z⁆ = ⁅z, g⁆⁻¹ := by rw [commutatorElement_def, commutatorElement_def]; group
        have hcz : ⁅z, g⁆ ∈ Subgroup.center Qbar :=
          hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top z) (Subgroup.mem_top g))
        have heq : (⟨⁅g, g ^ k * z⁆, hQbar_class2 (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top (g ^ k * z)))⟩ : Subgroup.center Qbar) =
            (⟨⁅z, g⁆, hcz⟩ : Subgroup.center Qbar)⁻¹ := Subtype.ext (hcomm_split.trans hinv)
        rw [heq, map_inv, hzk g, inv_one]
      have hq1 : (QuotientGroup.mk g : Qbar ⧸ Z₀) = 1 := (QuotientGroup.eq_one_iff g).mpr hg_mem
      have htriv : ∀ q : Qbar ⧸ Z₀, q = 1 := fun q => by
        obtain ⟨k, rfl⟩ := hq₀ q; simp [hq1]
      have hcard1 : Nat.card (Qbar ⧸ Z₀) = 1 :=
        Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => (htriv a).trans (htriv b).symm⟩, ⟨1⟩⟩
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      rw [hm, h1, pow_one] at hcard1
      omega
    have hm2 : 2 ≤ m := by omega
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
      _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm2
      _ = Z₀.index := hcard_idx.symm
  let H : Subgroup Q := Z₀.comap (QuotientGroup.mk' K)
  have hH_idx : 4 ≤ H.index := by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective K)]
    exact hZ₀_idx_ge4
  let θ : Q → ℂ := ρ.character ∘ (QuotientGroup.mk' K)
  have hθ_irr : IsIrrChar θ := isIrrChar_comp_surjective (QuotientGroup.mk' K)
    (QuotientGroup.mk'_surjective K) ⟨d, ρ, hirr, rfl⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  let _ : Fintype (G ⧸ Q) := Fintype.ofFinite (G ⧸ Q)
  let Hconj : (G ⧸ Q) → Finset Q := fun q =>
    Finset.univ.filter fun x : Q =>
      (⟨q.out * x.1 * q.out⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 q.out⟩ : Q) ∈ H
  have hHconj_card : ∀ q : G ⧸ Q, (Hconj q).card = Nat.card H := by
    intro q
    have hbij : (Hconj q).card = (Finset.univ : Finset H).card := by
      refine Finset.card_bij
        (fun x hx => ⟨⟨q.out * x.1 * q.out⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 q.out⟩,
          (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ heq => by
          have h1 : q.out * x₁.1 * q.out⁻¹ = q.out * x₂.1 * q.out⁻¹ :=
            congr_arg (fun z : H => z.1.1) heq
          exact Subtype.ext (mul_left_cancel (mul_right_cancel h1)))
        (fun y _ => by
          let x : Q := ⟨q.out⁻¹ * y.1.1 * q.out, by simpa using Subgroup.Normal.conj_mem inferInstance y.1.1 y.1.2 q.out⁻¹⟩
          have hx_eq : (⟨q.out * x.1 * q.out⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 q.out⟩ : Q) = y.1 := by
            apply Subtype.ext; change q.out * (q.out⁻¹ * y.1.1 * q.out) * q.out⁻¹ = y.1.1; group
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_eq ▸ y.2⟩, Subtype.ext hx_eq⟩)
    rw [hbij, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have h1_mem : ∀ q : G ⧸ Q, (1 : Q) ∈ Hconj q := by
    intro q
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have heq : (⟨q.out * (1 : Q).1 * q.out⁻¹, by simp⟩ : Q) = 1 := by apply Subtype.ext; simp
    rw [heq]; exact Subgroup.one_mem H
  have hQ_cov : (Finset.univ : Finset Q) = Finset.univ.biUnion Hconj := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff, true_and]
    obtain ⟨g, hg⟩ := hcov θ hθ_irr x
    let q : G ⧸ Q := QuotientGroup.mk g
    have hq_mem : q.out⁻¹ * g ∈ Q := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
    have hq_mem2 : g * q.out⁻¹ ∈ Q := by
      have h1 : g * (q.out⁻¹ * g) * g⁻¹ ∈ Q := Subgroup.Normal.conj_mem inferInstance _ hq_mem g
      have h2 : g * (q.out⁻¹ * g) * g⁻¹ = g * q.out⁻¹ := by group
      rwa [h2] at h1
    let k' : Q := ⟨g * q.out⁻¹, hq_mem2⟩
    have hconj2 : (⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⟩ : Q) =
        k' * ⟨q.out * x.1 * q.out⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 q.out⟩ * k'⁻¹ := by
      apply Subtype.ext
      change g * x.1 * g⁻¹ = (g * q.out⁻¹) * (q.out * x.1 * q.out⁻¹) * (g * q.out⁻¹)⁻¹
      group
    rw [hconj2, isIrrChar_char_conj hθ_irr] at hg
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    by_contra hnot
    exact hg (hρ_zero _ hnot)
  have hQ_sub : (Finset.univ.erase (1 : Q)) ⊆ Finset.univ.biUnion (fun q : G ⧸ Q => (Hconj q).erase 1) := by
    intro x hx
    have hmem : x ∈ Finset.univ.biUnion Hconj := hQ_cov ▸ Finset.mem_univ x
    rw [Finset.mem_biUnion] at hmem ⊢
    obtain ⟨q, hq, hxq⟩ := hmem
    exact ⟨q, hq, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hxq⟩⟩
  have hcard_le : (Finset.univ.erase (1 : Q)).card ≤
      ∑ q : G ⧸ Q, ((Hconj q).erase 1).card :=
    (Finset.card_le_card hQ_sub).trans Finset.card_biUnion_le
  have h1_lt : 1 ≤ Nat.card H := Nat.card_pos
  have hterm : ∀ q : G ⧸ Q, ((Hconj q).erase 1).card = Nat.card H - 1 := fun q => by
    rw [Finset.card_erase_of_mem (h1_mem q), hHconj_card q]
  simp_rw [hterm] at hcard_le
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Finset.card_erase_of_mem (Finset.mem_univ (1 : Q)), Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hcard_le
  have hmul_H : Nat.card H * H.index = Nat.card Q := Subgroup.card_mul_index H
  have h4H : 4 * Nat.card H ≤ Nat.card Q := by
    calc 4 * Nat.card H ≤ H.index * Nat.card H := Nat.mul_le_mul_right _ hH_idx
      _ = Nat.card Q := by rw [mul_comm, hmul_H]
  have hcard_le' : Nat.card Q - 1 ≤ Q.index * (Nat.card H - 1) := hcard_le
  have h4_le : Q.index * (Nat.card H - 1) ≤ 4 * (Nat.card H - 1) :=
    Nat.mul_le_mul_right _ hidx
  omega

end MoretoZeros.Proofs
