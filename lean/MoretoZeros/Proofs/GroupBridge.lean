module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Defs.CharacterZeros
public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.ConjAct

@[expose] public section

/-!
# Finite Group Theory Bridge (Fitting Subgroup, Derived Length, Normal Core, Class Splitting)

Reusable finite-group infrastructure for Track A and Track B proofs:
- Fitting's theorem (`fittingSubgroup_isNilpotent`, `le_fittingSubgroup`, `fittingSubgroup_eq_of_max`).
- `maxNormalPSubgroup_isPGroup` (`O_p(G)`) and `maxNormalP'Subgroup_coprime` (`O_{p'}(G)`).
- Upper Fitting series quotient shift (`upperFittingSeries_one`, `upperFittingSeries_quotient_two`).
- Derived length calculus (`derivedLength_le_iff`, subgroup, quotient, extension, product, log bound).
- Normal core index bound (`index_normalCore_le_factorial`).
- Conjugacy-class splitting & pigeonhole centralizer bound.
-/

namespace MoretoZeros.Proofs

open MoretoZeros

private lemma normal_map_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (N : Subgroup G) [N.Normal] :
    (N.map f).Normal where
  conj_mem y hy h := by
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨g, rfl⟩ := hf h
    refine ⟨g * x * g⁻¹, Subgroup.Normal.conj_mem inferInstance x hx g, ?_⟩
    simp

private lemma normal_map_subtype_of_characteristic {G : Type*} [Group G]
    (M : Subgroup G) [hM : M.Normal] (K : Subgroup M) [hK : K.Characteristic] :
    (K.map M.subtype).Normal where
  conj_mem y hy g := by
    obtain ⟨x, hx, rfl⟩ := hy
    let e : MulAut M :=
      { toFun := fun m => ⟨g * m.1 * g⁻¹, hM.conj_mem m.1 m.2 g⟩
        invFun := fun m => ⟨g⁻¹ * m.1 * g, by simpa using hM.conj_mem m.1 m.2 g⁻¹⟩
        left_inv := fun m => by apply Subtype.ext; dsimp; group
        right_inv := fun m => by apply Subtype.ext; dsimp; group
        map_mul' := fun a b => by
          apply Subtype.ext
          change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹)
          group }
    have hex : e x ∈ K := by
      have hfix := hK.fixed e.symm
      rw [← hfix]
      show e.symm (e x) ∈ K
      simpa using hx
    exact ⟨e x, hex, rfl⟩

/-! ### Cardinality of Products of Subgroups -/

/-- For subgroups `H, K ≤ G` with `K` normal, `|H ⊔ K| * |H ⊓ K| = |H| * |K|`. -/
theorem card_sup_mul_card_inf {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) [K.Normal] :
    Nat.card (H ⊔ K : Subgroup G) * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
  have h1 : Nat.card (H ⊔ K : Subgroup G) =
      Nat.card ((H ⊔ K : Subgroup G) ⧸ K.subgroupOf (H ⊔ K)) *
        Nat.card (K.subgroupOf (H ⊔ K)) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup (K.subgroupOf (H ⊔ K))
  have h2 : Nat.card H =
      Nat.card (H ⧸ (H ⊓ K).subgroupOf H) * Nat.card ((H ⊓ K).subgroupOf H) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup ((H ⊓ K).subgroupOf H)
  have hK : Nat.card (K.subgroupOf (H ⊔ K)) = Nat.card K :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, Subgroup.mem_sup_right x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hinf : Nat.card ((H ⊓ K).subgroupOf H) = Nat.card (H ⊓ K : Subgroup G) :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hquot : Nat.card (H ⧸ (H ⊓ K).subgroupOf H) =
      Nat.card ((H ⊔ K : Subgroup G) ⧸ K.subgroupOf (H ⊔ K)) := by
    have hinf_eq : (H ⊓ K).subgroupOf H = K.subgroupOf H := by
      ext x; simp [Subgroup.mem_subgroupOf]
    rw [hinf_eq]
    exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient H K).toEquiv
  rw [h1, hK, ← hquot, mul_right_comm, ← hinf, ← h2]

theorem card_sup_dvd_mul {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) [K.Normal] :
    Nat.card (H ⊔ K : Subgroup G) ∣ Nat.card H * Nat.card K :=
  ⟨Nat.card (H ⊓ K : Subgroup G), (card_sup_mul_card_inf H K).symm⟩

/-! ### Finite Lattice `sSup` Closure -/

/-- If a predicate `P` on `Subgroup G` (finite `G`) holds for `⊥` and is closed under binary `⊔`,
then it holds for `sSup S` for any `S ⊆ {H | P H}`. -/
theorem prop_sSup_of_bot_sup {G : Type*} [Group G] [Finite G]
    (P : Subgroup G → Prop) (hbot : P ⊥) (hsup : ∀ H K, P H → P K → P (H ⊔ K))
    (S : Set (Subgroup G)) (hS : ∀ H ∈ S, P H) : P (sSup S) := by
  classical
  let F : Finset (Subgroup G) := (Set.toFinite S).toFinset
  have hEq : sSup S = F.sup id := by
    apply le_antisymm
    · refine sSup_le fun H hH => ?_
      exact Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr hH)
    · refine Finset.sup_le fun H hH => ?_
      exact le_sSup ((Set.Finite.mem_toFinset _).mp hH)
  rw [hEq]
  have hF : ∀ H ∈ F, P H := fun H hH => hS H ((Set.Finite.mem_toFinset _).mp hH)
  clear hEq
  revert hF
  induction F using Finset.induction_on with
  | empty => intro _; simpa using hbot
  | insert a s ha ih =>
    intro hF
    rw [Finset.sup_insert]
    exact hsup a (s.sup id) (hF a (Finset.mem_insert_self a s))
      (ih fun H hH => hF H (Finset.mem_insert_of_mem hH))

/-! ### `O_p(G)`, `O_{p'}(G)`, and Fitting's Theorem -/

theorem isPGroup_sup_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (M N : Subgroup G) [N.Normal] (hM : IsPGroup p M) (hN : IsPGroup p N) :
    IsPGroup p (M ⊔ N : Subgroup G) := by
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hM
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hN
  have hdvd : Nat.card (M ⊔ N : Subgroup G) ∣ p ^ (a + b) := by
    rw [pow_add, ← ha, ← hb]
    exact card_sup_dvd_mul M N
  exact IsPGroup.of_card_dvd_pow hdvd

theorem maxNormalPSubgroup_isPGroup {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] :
    IsPGroup p (maxNormalPSubgroup G p) := by
  have h := prop_sSup_of_bot_sup
    (fun H : Subgroup G => H.Normal ∧ IsPGroup p H)
    ⟨Subgroup.normal_bot, IsPGroup.of_card (n := 0) (by simp)⟩
    (fun H K ⟨hHn, hHp⟩ ⟨hKn, hKp⟩ => by
      have : H.Normal := hHn
      have : K.Normal := hKn
      exact ⟨inferInstance, isPGroup_sup_of_normal H K hHp hKp⟩)
    {N : Subgroup G | N.Normal ∧ IsPGroup p N} (fun _ h => h)
  exact h.2

theorem le_maxNormalPSubgroup {G : Type*} [Group G] {p : ℕ}
    (N : Subgroup G) [N.Normal] (hN : IsPGroup p N) :
    N ≤ maxNormalPSubgroup G p :=
  le_sSup ⟨inferInstance, hN⟩

theorem maxNormalP'Subgroup_coprime {G : Type*} [Group G] [Finite G] (p : ℕ) :
    Nat.Coprime (Nat.card (maxNormalP'Subgroup G p)) p := by
  have h := prop_sSup_of_bot_sup
    (fun H : Subgroup G => H.Normal ∧ Nat.Coprime (Nat.card H) p)
    ⟨Subgroup.normal_bot, by simp⟩
    (fun H K ⟨hHn, hHc⟩ ⟨hKn, hKc⟩ => by
      have : H.Normal := hHn
      have : K.Normal := hKn
      exact ⟨inferInstance, Nat.Coprime.coprime_dvd_left (card_sup_dvd_mul H K) (hHc.mul_left hKc)⟩)
    {N : Subgroup G | N.Normal ∧ Nat.Coprime (Nat.card N) p} (fun _ h => h)
  exact h.2

theorem le_maxNormalP'Subgroup {G : Type*} [Group G] {p : ℕ}
    (N : Subgroup G) [N.Normal] (hN : Nat.Coprime (Nat.card N) p) :
    N ≤ maxNormalP'Subgroup G p :=
  le_sSup ⟨inferInstance, hN⟩

/-- Fitting's Theorem: the product of two normal nilpotent subgroups of a finite group is nilpotent. -/
theorem isNilpotent_sup_of_normal {G : Type*} [Group G] [Finite G]
    (M N : Subgroup G) [M.Normal] [N.Normal]
    [Group.IsNilpotent M] [Group.IsNilpotent N] :
    Group.IsNilpotent (M ⊔ N : Subgroup G) := by
  rw [(Group.isNilpotent_of_finite_tfae (G := (M ⊔ N : Subgroup G))).out 1 4 rfl rfl]
  intro p hp P
  obtain ⟨PM⟩ := (inferInstance : Nonempty (Sylow p M))
  obtain ⟨PN⟩ := (inferInstance : Nonempty (Sylow p N))
  let Mp : Subgroup G := (PM : Subgroup M).map M.subtype
  let Np : Subgroup G := (PN : Subgroup N).map N.subtype
  have hMp_norm : Mp.Normal := by
    have : (PM : Subgroup M).Characteristic := PM.characteristic_of_normal inferInstance
    exact normal_map_subtype_of_characteristic M (PM : Subgroup M)
  have hNp_norm : Np.Normal := by
    have : (PN : Subgroup N).Characteristic := PN.characteristic_of_normal inferInstance
    exact normal_map_subtype_of_characteristic N (PN : Subgroup N)
  have hMp_p : IsPGroup p Mp := PM.isPGroup'.map M.subtype
  have hNp_p : IsPGroup p Np := PN.isPGroup'.map N.subtype
  have hS_p : IsPGroup p (Mp ⊔ Np : Subgroup G) := isPGroup_sup_of_normal Mp Np hMp_p hNp_p
  have hS_le : Mp ⊔ Np ≤ M ⊔ N :=
    sup_le ((Subgroup.map_subtype_le _).trans le_sup_left)
      ((Subgroup.map_subtype_le _).trans le_sup_right)
  let S : Subgroup (M ⊔ N : Subgroup G) := (Mp ⊔ Np).subgroupOf (M ⊔ N)
  have hS_norm : S.Normal := inferInstance
  have hS_p' : IsPGroup p S := by
    have hcard : Nat.card S = Nat.card (Mp ⊔ Np : Subgroup G) :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hS_le x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hS_p
    exact IsPGroup.of_card (hcard.trans hk)
  have hcop : Nat.Coprime S.index p := by
    have hidxM : Nat.Coprime (PM : Subgroup M).index p :=
      ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr (Sylow.not_dvd_index PM)).symm
    have hidxN : Nat.Coprime (PN : Subgroup N).index p :=
      ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr (Sylow.not_dvd_index PN)).symm
    let q : (M ⊔ N : Subgroup G) →* (M ⊔ N : Subgroup G) ⧸ S := QuotientGroup.mk' S
    let M_in : Subgroup (M ⊔ N : Subgroup G) := M.subgroupOf (M ⊔ N)
    let N_in : Subgroup (M ⊔ N : Subgroup G) := N.subgroupOf (M ⊔ N)
    have hM_in_norm : M_in.Normal := inferInstance
    have hN_in_norm : N_in.Normal := inferInstance
    let M_bar := M_in.map q
    let N_bar := N_in.map q
    have hN_bar_norm : N_bar.Normal := normal_map_of_surjective q (QuotientGroup.mk'_surjective S) N_in
    have htop : M_bar ⊔ N_bar = ⊤ := by
      rw [← Subgroup.map_sup]
      have hMN : M_in ⊔ N_in = ⊤ := by
        have hle_map : M ⊔ N ≤ (M_in ⊔ N_in).map (M ⊔ N).subtype :=
          sup_le
            (fun m hm => ⟨⟨m, Subgroup.mem_sup_left hm⟩, Subgroup.mem_sup_left hm, rfl⟩)
            (fun n hn => ⟨⟨n, Subgroup.mem_sup_right hn⟩, Subgroup.mem_sup_right hn, rfl⟩)
        rw [eq_top_iff]
        rintro ⟨x, hx⟩ _
        obtain ⟨⟨y, hy⟩, hyin, hyx⟩ := hle_map hx
        have heq : (⟨y, hy⟩ : (M ⊔ N : Subgroup G)) = ⟨x, hx⟩ := Subtype.ext hyx
        rwa [← heq]
      rw [hMN]
      exact Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective S)
    have hM_dvd : Nat.card M_bar ∣ (PM : Subgroup M).index := by
      let fM : M →* M_bar :=
        (q.comp (Subgroup.inclusion (le_sup_left : M ≤ M ⊔ N))).codRestrict M_bar
          (fun m => ⟨⟨m.1, Subgroup.mem_sup_left m.2⟩, m.2, rfl⟩)
      have hfM_surj : Function.Surjective fM := by
        rintro ⟨y, ⟨⟨x, hx⟩, hxM, rfl⟩⟩
        exact ⟨⟨x, hxM⟩, rfl⟩
      have hPM_le : (PM : Subgroup M) ≤ fM.ker := by
        intro m hm
        rw [MonoidHom.mem_ker]
        apply Subtype.ext
        exact (QuotientGroup.eq_one_iff (N := S) ⟨m.1, Subgroup.mem_sup_left m.2⟩).mpr
          (Subgroup.mem_sup_left ⟨m, hm, rfl⟩)
      have hcard_eq : Nat.card M_bar = fM.ker.index := by
        have e := QuotientGroup.quotientKerEquivOfSurjective fM hfM_surj
        rw [← Nat.card_congr e.toEquiv]
        rfl
      rw [hcard_eq]
      exact Subgroup.index_dvd_of_le hPM_le
    have hN_dvd : Nat.card N_bar ∣ (PN : Subgroup N).index := by
      let fN : N →* N_bar :=
        (q.comp (Subgroup.inclusion (le_sup_right : N ≤ M ⊔ N))).codRestrict N_bar
          (fun n => ⟨⟨n.1, Subgroup.mem_sup_right n.2⟩, n.2, rfl⟩)
      have hfN_surj : Function.Surjective fN := by
        rintro ⟨y, ⟨⟨x, hx⟩, hxN, rfl⟩⟩
        exact ⟨⟨x, hxN⟩, rfl⟩
      have hPN_le : (PN : Subgroup N) ≤ fN.ker := by
        intro n hn
        rw [MonoidHom.mem_ker]
        apply Subtype.ext
        exact (QuotientGroup.eq_one_iff (N := S) ⟨n.1, Subgroup.mem_sup_right n.2⟩).mpr
          (Subgroup.mem_sup_right ⟨n, hn, rfl⟩)
      have hcard_eq : Nat.card N_bar = fN.ker.index := by
        have e := QuotientGroup.quotientKerEquivOfSurjective fN hfN_surj
        rw [← Nat.card_congr e.toEquiv]
        rfl
      rw [hcard_eq]
      exact Subgroup.index_dvd_of_le hPN_le
    have hQ_dvd : S.index ∣ (PM : Subgroup M).index * (PN : Subgroup N).index := by
      have h1 : S.index = Nat.card (M_bar ⊔ N_bar : Subgroup ((M ⊔ N : Subgroup G) ⧸ S)) := by
        rw [htop, Subgroup.card_top]
        rfl
      rw [h1]
      exact (card_sup_dvd_mul M_bar N_bar).trans (mul_dvd_mul hM_dvd hN_dvd)
    exact Nat.Coprime.coprime_dvd_left hQ_dvd (hidxM.mul_left hidxN)
  obtain ⟨Q, hSQ⟩ := hS_p'.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (M ⊔ N : Subgroup G) Q P
  have hSP : S ≤ (g • Q : Sylow p (M ⊔ N : Subgroup G)) := by
    intro x hx
    have hgx : g⁻¹ * x * g ∈ S := by
      simpa using hS_norm.conj_mem x hx g⁻¹
    have hQmem : g⁻¹ * x * g ∈ (Q : Subgroup (M ⊔ N : Subgroup G)) := hSQ hgx
    rw [Sylow.coe_subgroup_smul]
    exact ⟨g⁻¹ * x * g, hQmem, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩
  have hcard_ge : Nat.card (g • Q : Sylow p (M ⊔ N : Subgroup G)) ≤ Nat.card S := by
    have hdvd1 : Nat.card (g • Q : Sylow p (M ⊔ N : Subgroup G)) ∣ Nat.card S * S.index := by
      rw [Subgroup.card_mul_index]
      exact Subgroup.card_subgroup_dvd_card _
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (g • Q : Sylow p (M ⊔ N : Subgroup G)).isPGroup'
    have hcop_pow : Nat.Coprime (Nat.card (g • Q : Sylow p (M ⊔ N : Subgroup G))) S.index := by
      rw [hm]
      exact hcop.symm.pow_left m
    have hdvd2 : Nat.card (g • Q : Sylow p (M ⊔ N : Subgroup G)) ∣ Nat.card S :=
      hcop_pow.dvd_of_dvd_mul_right hdvd1
    exact Nat.le_of_dvd Nat.card_pos hdvd2
  have heq : S = (g • Q : Sylow p (M ⊔ N : Subgroup G)) := Subgroup.eq_of_le_of_card_ge hSP hcard_ge
  rw [← heq]
  exact hS_norm

/-- Fitting's theorem: for every finite group `G`, `fittingSubgroup G` is nilpotent. -/
instance fittingSubgroup_isNilpotent {G : Type*} [Group G] [Finite G] :
    Group.IsNilpotent (fittingSubgroup G) := by
  have h := prop_sSup_of_bot_sup
    (fun H : Subgroup G => H.Normal ∧ Group.IsNilpotent H)
    ⟨Subgroup.normal_bot, inferInstance⟩
    (fun H K ⟨hHn, hHnil⟩ ⟨hKn, hKnil⟩ => by
      have : H.Normal := hHn
      have : K.Normal := hKn
      have : Group.IsNilpotent H := hHnil
      have : Group.IsNilpotent K := hKnil
      exact ⟨inferInstance, isNilpotent_sup_of_normal H K⟩)
    {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N} (fun _ h => h)
  exact h.2

theorem le_fittingSubgroup {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [Group.IsNilpotent N] :
    N ≤ fittingSubgroup G :=
  le_sSup ⟨inferInstance, inferInstance⟩

/-- Characterization of `F(G)`: if `N ◁ G` is nilpotent and every normal nilpotent subgroup
of `G` is contained in `N`, then `fittingSubgroup G = N`. -/
theorem fittingSubgroup_eq_of_max {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [Group.IsNilpotent N] (hmax : ∀ K : Subgroup G, K.Normal → Group.IsNilpotent K → K ≤ N) :
    fittingSubgroup G = N :=
  le_antisymm (sSup_le fun K ⟨hKn, hKnil⟩ => hmax K hKn hKnil) (le_fittingSubgroup N)

/-! ### Upper Fitting Series Identities -/

private lemma fittingSubgroup_map_le {A B : Type*} [Group A] [Group B] (f : A ≃* B) :
    (fittingSubgroup A).map f.toMonoidHom ≤ fittingSubgroup B := by
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le fun N ⟨hNn, hNnil⟩ => ?_
  have : N.Normal := hNn
  have : Group.IsNilpotent N := hNnil
  have hmap_norm : (N.map f.toMonoidHom).Normal :=
    normal_map_of_surjective f.toMonoidHom f.surjective N
  have hmap_nil : Group.IsNilpotent (N.map f.toMonoidHom) :=
    Group.nilpotent_of_mulEquiv (MulEquiv.subgroupMap f N)
  exact Subgroup.map_le_iff_le_comap.mp (le_fittingSubgroup (N.map f.toMonoidHom))

theorem fittingSubgroup_map_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (fittingSubgroup G).map e.toMonoidHom = fittingSubgroup H := by
  apply le_antisymm (fittingSubgroup_map_le e)
  have h2 := fittingSubgroup_map_le e.symm
  intro y hy
  have hmem : e.symm y ∈ fittingSubgroup G := h2 ⟨y, hy, rfl⟩
  exact ⟨e.symm y, hmem, e.apply_symm_apply y⟩

theorem upperFittingSeries_zero (G : Type*) [Group G] :
    upperFittingSeries G 0 = ⊥ := rfl

theorem upperFittingSeries_one (G : Type*) [Group G] :
    upperFittingSeries G 1 = fittingSubgroup G := by
  change (fittingSubgroup (G ⧸ (⊥ : Subgroup G))).comap (QuotientGroup.mk' ⊥) = fittingSubgroup G
  let e : G ≃* G ⧸ (⊥ : Subgroup G) := QuotientGroup.quotientBot.symm
  have he : e.toMonoidHom = QuotientGroup.mk' (⊥ : Subgroup G) := by
    ext x; rfl
  rw [← fittingSubgroup_map_mulEquiv e, ← he]
  ext x
  simp [Subgroup.mem_comap, Subgroup.mem_map]

theorem upperFittingSeries_succ_eq (G : Type*) [Group G] (k : ℕ) :
    upperFittingSeries G (k + 1) =
      (fittingSubgroup (G ⧸ upperFittingSeries G k)).comap
        (QuotientGroup.mk' (upperFittingSeries G k)) := rfl

theorem upperFittingSeries_mono (G : Type*) [Group G] (k : ℕ) :
    upperFittingSeries G k ≤ upperFittingSeries G (k + 1) := by
  intro x hx
  rw [upperFittingSeries_succ_eq, Subgroup.mem_comap]
  have h1 : QuotientGroup.mk' (upperFittingSeries G k) x = 1 :=
    (QuotientGroup.eq_one_iff x).mpr hx
  rw [h1]
  exact Subgroup.one_mem _

theorem upperFittingSeries_quotient_two (G : Type*) [Group G] (k : ℕ) :
    (upperFittingSeries (G ⧸ upperFittingSeries G k) 2).comap
      (QuotientGroup.mk' (upperFittingSeries G k)) =
      upperFittingSeries G (k + 2) := by
  set N := upperFittingSeries G k
  set M := upperFittingSeries G (k + 1)
  have hNM : N ≤ M := upperFittingSeries_mono G k
  have hM_def : M = (fittingSubgroup (G ⧸ N)).comap (QuotientGroup.mk' N) := rfl
  let Fbar : Subgroup (G ⧸ N) := fittingSubgroup (G ⧸ N)
  have hFbar_eq : Fbar = M.map (QuotientGroup.mk' N) := by
    rw [hM_def, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)]
  have h1 : upperFittingSeries (G ⧸ N) 1 = Fbar := upperFittingSeries_one (G ⧸ N)
  change ((fittingSubgroup ((G ⧸ N) ⧸ upperFittingSeries (G ⧸ N) 1)).comap
      (QuotientGroup.mk' (upperFittingSeries (G ⧸ N) 1))).comap (QuotientGroup.mk' N) =
    (fittingSubgroup (G ⧸ M)).comap (QuotientGroup.mk' M)
  let e1 : ((G ⧸ N) ⧸ upperFittingSeries (G ⧸ N) 1) ≃* ((G ⧸ N) ⧸ M.map (QuotientGroup.mk' N)) :=
    QuotientGroup.quotientMulEquivOfEq (h1.trans hFbar_eq)
  let e2 : ((G ⧸ N) ⧸ M.map (QuotientGroup.mk' N)) ≃* (G ⧸ M) :=
    QuotientGroup.quotientQuotientEquivQuotient N M hNM
  let e : ((G ⧸ N) ⧸ upperFittingSeries (G ⧸ N) 1) ≃* (G ⧸ M) := e1.trans e2
  have hcomp : ∀ x : G,
      e (QuotientGroup.mk' (upperFittingSeries (G ⧸ N) 1) (QuotientGroup.mk' N x)) =
        QuotientGroup.mk' M x := fun _ => rfl
  have hfit := fittingSubgroup_map_mulEquiv e
  ext x
  simp only [Subgroup.mem_comap]
  rw [← hcomp x, ← hfit, Subgroup.mem_map]
  constructor
  · intro hx; exact ⟨_, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have := e.injective hyx
    rwa [← this]

theorem upperFittingSeries_quotient_index_one (G : Type*) [Group G] (k : ℕ) :
    (fittingSubgroup (G ⧸ upperFittingSeries G k)).index =
      (upperFittingSeries G (k + 1)).index := by
  rw [upperFittingSeries_succ_eq]
  exact (Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)).symm

theorem upperFittingSeries_quotient_index_two (G : Type*) [Group G] (k : ℕ) :
    (upperFittingSeries (G ⧸ upperFittingSeries G k) 2).index =
      (upperFittingSeries G (k + 2)).index := by
  rw [← upperFittingSeries_quotient_two G k]
  exact (Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)).symm

/-! ### Derived Length Calculus -/

theorem derivedSeries_eq_bot_of_le {G : Type*} [Group G] {m n : ℕ}
    (hm : derivedSeries G m = ⊥) (hmn : m ≤ n) : derivedSeries G n = ⊥ :=
  eq_bot_iff.mpr ((derivedSeries_antitone (G := G) hmn).trans (le_of_eq hm))

theorem derivedLength_le_iff {G : Type*} [Group G] [hS : Group.IsSolvable G] {d : ℕ} :
    derivedLength G ≤ d ↔ derivedSeries G d = ⊥ := by
  have hne : {k : ℕ | derivedSeries G k = ⊥}.Nonempty := hS.solvable
  constructor
  · intro h
    exact derivedSeries_eq_bot_of_le (Nat.sInf_mem hne) h
  · intro h
    exact Nat.sInf_le h

theorem derivedSeries_eq_bot_of_derivedLength_le {G : Type*} [Group G] [Group.IsSolvable G] {d : ℕ}
    (h : derivedLength G ≤ d) : derivedSeries G d = ⊥ :=
  derivedLength_le_iff.mp h

theorem derivedLength_le_one_of_comm {G : Type*} [Group G] [hC : IsMulCommutative G] :
    derivedLength G ≤ 1 := by
  have : Group.IsSolvable G := Group.isSolvable_of_comm hC.is_comm.comm
  rw [derivedLength_le_iff]
  rw [derivedSeries_succ, derivedSeries_zero, eq_bot_iff]
  rw [Subgroup.commutator_le]
  intro a _ b _
  rw [commutatorElement_def, hC.is_comm.comm a b, mul_inv_cancel_right, mul_inv_cancel]
  exact Subgroup.one_mem _

theorem derivedLength_le_of_injective {G H : Type*} [Group G] [Group H] [Group.IsSolvable H]
    (f : G →* H) (hf : Function.Injective f) :
    derivedLength G ≤ derivedLength H := by
  have : Group.IsSolvable G := Group.isSolvable_of_isSolvable_injective hf
  rw [derivedLength_le_iff]
  have hH : derivedSeries H (derivedLength H) = ⊥ :=
    derivedSeries_eq_bot_of_derivedLength_le le_rfl
  rw [eq_bot_iff]
  intro x hx
  have hfx : f x ∈ derivedSeries H (derivedLength H) :=
    map_derivedSeries_le_derivedSeries f (derivedLength H) ⟨x, hx, rfl⟩
  rw [hH, Subgroup.mem_bot] at hfx
  exact hf (hfx.trans (map_one f).symm)

theorem derivedLength_le_of_surjective {G H : Type*} [Group G] [Group H] [Group.IsSolvable G]
    (f : G →* H) (hf : Function.Surjective f) :
    derivedLength H ≤ derivedLength G := by
  have : Group.IsSolvable H := Group.isSolvable_of_surjective hf
  rw [derivedLength_le_iff]
  rw [← map_derivedSeries_eq hf (derivedLength G),
    derivedSeries_eq_bot_of_derivedLength_le (G := G) le_rfl, Subgroup.map_bot]

theorem derivedLength_extension_le {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [Group.IsSolvable N] [Group.IsSolvable (G ⧸ N)] :
    derivedLength G ≤ derivedLength N + derivedLength (G ⧸ N) := by
  have : Group.IsSolvable G := Group.isSolvable_of_subgroup_quotient N
  rw [derivedLength_le_iff]
  set k := derivedLength (G ⧸ N)
  set m := derivedLength N
  have hk : derivedSeries G k ≤ N := by
    have hmap : (derivedSeries G k).map (QuotientGroup.mk' N) = ⊥ := by
      rw [map_derivedSeries_eq (QuotientGroup.mk'_surjective N) k]
      exact derivedSeries_eq_bot_of_derivedLength_le le_rfl
    intro x hx
    have hfx : QuotientGroup.mk' N x = 1 := by
      have : QuotientGroup.mk' N x ∈ (⊥ : Subgroup (G ⧸ N)) := hmap ▸ ⟨x, hx, rfl⟩
      exact this
    exact (QuotientGroup.eq_one_iff x).mp hfx
  have hstep : ∀ j : ℕ, derivedSeries G (k + j) ≤ (derivedSeries N j).map N.subtype := by
    intro j
    induction j with
    | zero =>
      intro x hx
      exact ⟨⟨x, hk hx⟩, Subgroup.mem_top _, rfl⟩
    | succ j ih =>
      rw [show k + (j + 1) = (k + j) + 1 by omega, derivedSeries_succ, derivedSeries_succ,
        Subgroup.map_commutator]
      exact Subgroup.commutator_mono ih ih
  have hbot := hstep m
  rw [derivedSeries_eq_bot_of_derivedLength_le (G := N) le_rfl, Subgroup.map_bot] at hbot
  rw [add_comm]
  exact eq_bot_iff.mpr hbot

theorem derivedSeries_pi_eq_bot {ι : Type*} (H : ι → Type*) [∀ i, Group (H i)]
    (d : ℕ) (hd : ∀ i, derivedSeries (H i) d = ⊥) :
    derivedSeries (∀ i, H i) d = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  funext i
  have hproj : (Pi.evalMonoidHom H i) x ∈ derivedSeries (H i) d :=
    map_derivedSeries_le_derivedSeries (Pi.evalMonoidHom H i) d ⟨x, hx, rfl⟩
  rw [hd i, Subgroup.mem_bot] at hproj
  exact hproj

/-- For a finite solvable group `G`, `dl(G) ≤ log₂ |G|`. -/
theorem derivedLength_le_log2_card {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] :
    derivedLength G ≤ Nat.log 2 (Nat.card G) := by
  have hpow : ∀ k : ℕ, k ≤ derivedLength G → 2 ^ k * Nat.card (derivedSeries G k) ≤ Nat.card G := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ derivedLength G := Nat.le_of_succ_le hk
      have hne : derivedSeries G (k + 1) ≠ derivedSeries G k := by
        intro heq
        have hbot_k : derivedSeries G k = ⊥ := by
          have hconst : ∀ j : ℕ, derivedSeries G (k + j) = derivedSeries G k := by
            intro j
            induction j with
            | zero => simp
            | succ j ihj =>
              rw [show k + (j + 1) = (k + j) + 1 by omega, derivedSeries_succ, ihj,
                ← derivedSeries_succ, heq]
          have hdl := derivedSeries_eq_bot_of_derivedLength_le (G := G) (d := k + derivedLength G)
            (Nat.le_add_left _ _)
          rw [hconst] at hdl
          exact hdl
        have hle : derivedLength G ≤ k := derivedLength_le_iff.mpr hbot_k
        omega
      have hle_step : derivedSeries G (k + 1) ≤ derivedSeries G k :=
        derivedSeries_antitone (G := G) (Nat.le_succ k)
      have hlt : derivedSeries G (k + 1) < derivedSeries G k :=
        lt_of_le_of_ne hle_step hne
      have hdvd : Nat.card (derivedSeries G (k + 1)) ∣ Nat.card (derivedSeries G k) :=
        Subgroup.card_dvd_of_le hle_step
      have hlt_card : Nat.card (derivedSeries G (k + 1)) < Nat.card (derivedSeries G k) := by
        classical
        let _ : Fintype G := Fintype.ofFinite G
        have hss : (derivedSeries G (k + 1) : Set G) ⊂ (derivedSeries G k : Set G) := hlt
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Set.card_lt_card hss
      obtain ⟨q, hq⟩ := hdvd
      have hq2 : 2 ≤ q := by
        by_contra h
        have hq_le : q ≤ 1 := by omega
        have hpos : 0 < Nat.card (derivedSeries G (k + 1)) := Nat.card_pos
        nlinarith
      calc 2 ^ (k + 1) * Nat.card (derivedSeries G (k + 1))
          = 2 ^ k * (2 * Nat.card (derivedSeries G (k + 1))) := by ring
        _ ≤ 2 ^ k * (q * Nat.card (derivedSeries G (k + 1))) := by gcongr
        _ = 2 ^ k * Nat.card (derivedSeries G k) := by rw [hq, mul_comm q]
        _ ≤ Nat.card G := ih hk'
  have h1 := hpow (derivedLength G) le_rfl
  have hpos : 1 ≤ Nat.card (derivedSeries G (derivedLength G)) := Nat.card_pos
  have h2 : 2 ^ derivedLength G ≤ Nat.card G := by nlinarith
  exact Nat.le_log_of_pow_le (by norm_num) h2

/-! ### Normal Core Index Bound -/

/-- For any subgroup `H ≤ G` of a finite group `G`, `|G : Core_G(H)| ≤ |G : H|!`. -/
theorem index_normalCore_le_factorial {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    H.normalCore.index ≤ (H.index).factorial := by
  classical
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  have hker : φ.ker = H.normalCore := by
    ext g
    simp only [MonoidHom.mem_ker]
    change φ g = 1 ↔ ∀ x : G, x * g * x⁻¹ ∈ H
    constructor
    · intro hg x
      have h1 := Equiv.Perm.ext_iff.mp hg ((x⁻¹ : G) : G ⧸ H)
      change ((g * x⁻¹ : G) : G ⧸ H) = ((x⁻¹ : G) : G ⧸ H) at h1
      rw [QuotientGroup.eq] at h1
      have h2 : (g * x⁻¹)⁻¹ * x⁻¹ ∈ H := h1
      have h3 : ((g * x⁻¹)⁻¹ * x⁻¹)⁻¹ ∈ H := Subgroup.inv_mem _ h2
      have h4 : ((g * x⁻¹)⁻¹ * x⁻¹)⁻¹ = x * g * x⁻¹ := by group
      rwa [h4] at h3
    · intro hg
      ext q
      induction q using QuotientGroup.induction_on with
      | H x =>
        change ((g * x : G) : G ⧸ H) = ((x : G) : G ⧸ H)
        rw [QuotientGroup.eq]
        have h1 := hg x⁻¹
        have h2 : (x⁻¹ * g * (x⁻¹)⁻¹)⁻¹ ∈ H := Subgroup.inv_mem _ h1
        have h3 : (x⁻¹ * g * (x⁻¹)⁻¹)⁻¹ = (g * x)⁻¹ * x := by group
        rwa [h3] at h2
  have hcard_eq : H.normalCore.index = Nat.card (G ⧸ φ.ker) := by
    rw [hker]; rfl
  rw [hcard_eq]
  have hinj := QuotientGroup.kerLift_injective φ
  have hle := Nat.card_le_card_of_injective _ hinj
  have hperm : Nat.card (Equiv.Perm (G ⧸ H)) = (H.index).factorial := by
    let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
    rfl
  exact hle.trans (le_of_eq hperm)

/-! ### Conjugacy-Class Splitting & Pigeonhole Centralizer Bound -/

/-- Each `H`-conjugacy class contained in a normal subgroup `P ◁ H` splits into at most
`|H : P|` conjugacy classes of `P`. -/
theorem card_conjClasses_preimage_le_index {H : Type*} [Group H] [Finite H]
    (P : Subgroup H) [P.Normal] (c : ConjClasses H) :
    Nat.card {d : ConjClasses P // ConjClasses.map P.subtype d = c} ≤ P.index := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype P := Fintype.ofFinite P
  by_cases hne : Nonempty {d : ConjClasses P // ConjClasses.map P.subtype d = c}
  · obtain ⟨⟨d₀, hd₀⟩⟩ := hne
    obtain ⟨x₀, rfl⟩ := ConjClasses.mk_surjective d₀
    let f : H ⧸ P → {d : ConjClasses P // ConjClasses.map P.subtype d = c} := fun q =>
      ⟨ConjClasses.mk ⟨q.out * x₀.1 * q.out⁻¹, Subgroup.Normal.conj_mem inferInstance x₀.1 x₀.2 q.out⟩,
       by
        rw [← hd₀]
        change ConjClasses.mk (q.out * x₀.1 * q.out⁻¹) = ConjClasses.mk (x₀ : H)
        exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨q.out⁻¹, by group⟩)⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨d, hd⟩
      obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective d
      have hconj : IsConj (x₀ : H) (y : H) := by
        rw [← ConjClasses.mk_eq_mk_iff_isConj]
        calc ConjClasses.mk (x₀ : H) = ConjClasses.map P.subtype (ConjClasses.mk x₀) := rfl
          _ = c := hd₀
          _ = ConjClasses.map P.subtype (ConjClasses.mk y) := hd.symm
          _ = ConjClasses.mk (y : H) := rfl
      obtain ⟨h, hh⟩ := isConj_iff.mp hconj
      let q : H ⧸ P := (h : H ⧸ P)
      refine ⟨q, Subtype.ext ?_⟩
      change ConjClasses.mk _ = ConjClasses.mk y
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      have hqp : h * q.out⁻¹ ∈ P := by
        have h1 : (q.out : H ⧸ P) = (h : H ⧸ P) := QuotientGroup.out_eq' q
        have h2 : q.out⁻¹ * h ∈ P := QuotientGroup.eq.mp h1
        have h3 : h * (q.out⁻¹ * h) * h⁻¹ ∈ P := Subgroup.Normal.conj_mem inferInstance _ h2 h
        simpa [mul_assoc] using h3
      refine ⟨⟨h * q.out⁻¹, hqp⟩, ?_⟩
      apply Subtype.ext
      change (h * q.out⁻¹) * (q.out * x₀.1 * q.out⁻¹) * (h * q.out⁻¹)⁻¹ = y.1
      rw [mul_inv_rev, inv_inv]
      calc (h * q.out⁻¹) * (q.out * x₀.1 * q.out⁻¹) * (q.out * h⁻¹)
          = h * x₀.1 * h⁻¹ := by group
        _ = y.1 := hh
    exact Nat.card_le_card_of_surjective f hsurj
  · have : IsEmpty {d : ConjClasses P // ConjClasses.map P.subtype d = c} :=
      not_nonempty_iff.mp hne
    simp

/-- Pigeonhole on conjugacy classes of a finite group `P`: if a subset `S : Finset P` is covered
by at most `K` conjugacy classes of `P` and `2 * S.card > Nat.card P`, then `1 ≤ K` and there
exists `x ∈ S` with `Nat.card (Subgroup.centralizer ({x} : Set P)) < 2 * K`. -/
theorem exists_small_centralizer_of_class_cover {P : Type*} [Group P] [Finite P]
    (S : Finset P) (C : Finset (ConjClasses P))
    (hcov : ∀ x ∈ S, ConjClasses.mk x ∈ C)
    (hbig : Nat.card P < 2 * S.card) :
    1 ≤ C.card ∧
    ∃ x ∈ S, Nat.card (Subgroup.centralizer ({x} : Set P)) < 2 * C.card := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h; rw [h] at hbig; simp at hbig
  obtain ⟨x₀, hx₀⟩ := hSne
  have hCpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨ConjClasses.mk x₀, hcov x₀ hx₀⟩
  refine ⟨hCpos, ?_⟩
  have hsum : S.card = ∑ c ∈ C, (S.filter fun x => ConjClasses.mk x = c).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hx => ⟨ConjClasses.mk x, hcov x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    · intro c₁ _ c₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
  have hex_c : ∃ c ∈ C, Nat.card P < 2 * C.card * (S.filter fun x => ConjClasses.mk x = c).card := by
    by_contra hall
    push Not at hall
    have hsum_le : ∑ c ∈ C, 2 * C.card * (S.filter fun x => ConjClasses.mk x = c).card ≤
        ∑ _c ∈ C, Nat.card P := Finset.sum_le_sum hall
    rw [← Finset.mul_sum, ← hsum, Finset.sum_const, smul_eq_mul] at hsum_le
    have hlt : C.card * Nat.card P < C.card * (2 * S.card) :=
      Nat.mul_lt_mul_of_pos_left hbig (by omega)
    nlinarith
  obtain ⟨c, _, hc⟩ := hex_c
  have hfib_ne : (S.filter fun x => ConjClasses.mk x = c).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h; rw [h] at hc; simp at hc
  obtain ⟨x, hx⟩ := hfib_ne
  simp only [Finset.mem_filter] at hx
  refine ⟨x, hx.1, ?_⟩
  have hfib_le_orbit : (S.filter fun y => ConjClasses.mk y = c).card ≤
      (Subgroup.centralizer ({x} : Set P)).index := by
    let f : P ⧸ Subgroup.centralizer ({x} : Set P) → P :=
      Quotient.lift (fun g : P => g * x * g⁻¹) (by
        intro a b hab
        have hmem : a⁻¹ * b ∈ Subgroup.centralizer ({x} : Set P) := QuotientGroup.leftRel_apply.mp hab
        rw [Subgroup.mem_centralizer_iff] at hmem
        have hcomm := hmem x (Set.mem_singleton x)
        calc a * x * a⁻¹ = a * (x * (a⁻¹ * b) * (a⁻¹ * b)⁻¹) * a⁻¹ := by
              rw [mul_inv_cancel_right]
          _ = a * (a⁻¹ * b * x * (a⁻¹ * b)⁻¹) * a⁻¹ := by rw [hcomm]
          _ = b * x * b⁻¹ := by group)
    have hsub : (S.filter fun y => ConjClasses.mk y = c) ⊆ Finset.univ.image f := by
      intro y hy
      simp only [Finset.mem_filter] at hy
      have hconj : IsConj x y :=
        ConjClasses.mk_eq_mk_iff_isConj.mp (hx.2.trans hy.2.symm)
      obtain ⟨g, hg⟩ := isConj_iff.mp hconj
      exact Finset.mem_image.mpr ⟨(g : P ⧸ Subgroup.centralizer ({x} : Set P)), Finset.mem_univ _, hg⟩
    calc (S.filter fun y => ConjClasses.mk y = c).card
        ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (P ⧸ Subgroup.centralizer ({x} : Set P))).card := Finset.card_image_le
      _ = (Subgroup.centralizer ({x} : Set P)).index := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
  have hmul : Nat.card (Subgroup.centralizer ({x} : Set P)) *
      (S.filter fun y => ConjClasses.mk y = c).card ≤ Nat.card P := by
    calc Nat.card (Subgroup.centralizer ({x} : Set P)) *
          (S.filter fun y => ConjClasses.mk y = c).card
        ≤ Nat.card (Subgroup.centralizer ({x} : Set P)) *
          (Subgroup.centralizer ({x} : Set P)).index :=
          Nat.mul_le_mul_left _ hfib_le_orbit
      _ = Nat.card P := Subgroup.card_mul_index _
  have hfib_pos : 0 < (S.filter fun y => ConjClasses.mk y = c).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr hx⟩
  nlinarith

end MoretoZeros.Proofs
