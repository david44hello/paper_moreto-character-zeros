module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Defs.CharacterZeros
public import MoretoZeros.Defs.ExternalInputs
public import MoretoZeros.Proofs.GroupBridge
public import MoretoZeros.Proofs.CharacterCore
public import MoretoZeros.Proofs.CharacterBridge
public import MoretoZeros.Proofs.CoprimeNC
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# Part I Descent Proofs (Lemmas 3.3–3.6, Prop. 3.7, Thms. 1.1 & 1.3(a), Rem. 1.4)

Proves the remaining 10 Track A claims matching `MoretoZeros.Paper`:
- `lem_3_3_metabelian_supp_proved` (`C14`)
- `lem_3_3_metabelian_cent_proved` (`C15`)
- `lem_3_4_bdl_metabelian_proved` (`C16`)
- `lem_3_4_bdl_general_proved` (`C17`)
- `lem_3_5_prime_bound_proved` (`C18`)
- `lem_3_6_abelian_collapse_proved` (`C19`)
- `prop_3_7_descent_proved` (`C20`)
- `thm_1_1_part1_proved` (`C01`)
- `thm_1_3a_normal_abelian_index_proved` (`C06`)
- `rem_1_4_conj_6_1_equiv_proved` (`C24`)
-/

namespace MoretoZeros.Proofs

open MoretoZeros
open scoped commutatorElement DirectSum

private local instance finiteConjClasses {G : Type*} [Group G] [Finite G] :
    Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective

private lemma subgroup_index_pos {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    0 < H.index := by
  rw [Subgroup.index_eq_card]; exact Nat.card_pos

private lemma rep_char_one {G : Type*} [Group G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) : ρ.character 1 = (d : ℂ) := by
  simp [Representation.character]

private lemma isIrreducible_of_comp_surjective {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ H V} (f : G →* H)
    (hf : Function.Surjective f) :
    Representation.IsIrreducible (ρ.comp f) ↔ ρ.IsIrreducible := by
  let e : Subrepresentation (ρ.comp f) ≃o Subrepresentation ρ :=
    { toFun := fun S =>
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun h v hv => by
            obtain ⟨g, rfl⟩ := hf h; exact S.apply_mem_toSubmodule g hv }
      invFun := fun S =>
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun g v hv => S.apply_mem_toSubmodule (f g) hv }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff

private def linearRep {G : Type*} [Group G] (lam : G →* ℂˣ) :
    Representation ℂ G (Fin 1 → ℂ) where
  toFun g := (lam g : ℂ) • LinearMap.id
  map_one' := by ext v i; simp
  map_mul' g h := by
    apply LinearMap.ext; intro v; funext i
    change (lam (g * h) : ℂ) * v i = (lam g : ℂ) * ((lam h : ℂ) * v i)
    rw [map_mul, Units.val_mul, mul_assoc]

private lemma isIrreducible_linearRep {G : Type*} [Group G] (lam : G →* ℂˣ) :
    (linearRep lam).IsIrreducible := by
  let ρ := linearRep lam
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

private lemma exists_le_coatom_of_finite {G : Type*} [Group G] [Finite G]
    (T : Subgroup G) (hT : T ≠ ⊤) : ∃ L : Subgroup G, IsCoatom L ∧ T ≤ L := by
  let S : Set (Subgroup G) := {K : Subgroup G | T ≤ K ∧ K ≠ ⊤}
  have hS_fin : S.Finite := Set.toFinite S
  have hS_ne : S.Nonempty := ⟨T, le_rfl, hT⟩
  obtain ⟨L, ⟨hTL, hLne⟩, hLmax⟩ := hS_fin.exists_maximal hS_ne
  refine ⟨L, ⟨hLne, fun K hLK => ?_⟩, hTL⟩
  by_contra hKne
  have hKmem : K ∈ S := ⟨hTL.trans hLK.le, hKne⟩
  exact hLK.not_ge (hLmax hKmem hLK.le)

private lemma isCoatom_normal_and_prime_index {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {L : Subgroup G} (hL : IsCoatom L) :
    L.Normal ∧ L.index.Prime := by
  have hLnorm : L.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 3 rfl rfl).mp inferInstance L hL
  have : L.Normal := hLnorm
  refine ⟨hLnorm, ?_⟩
  have hQ_gt1 : 1 < Nat.card (G ⧸ L) := by
    have hne : Nontrivial (G ⧸ L) := by
      have : ∃ g : G, g ∉ L := by
        by_contra hall; push Not at hall
        exact hL.1 (eq_top_iff.mpr fun g _ => hall g)
      obtain ⟨g, hg⟩ := this
      exact ⟨⟨QuotientGroup.mk' L g, 1, fun h => hg ((QuotientGroup.eq_one_iff g).mp h)⟩⟩
    exact Finite.one_lt_card
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hQ_gt1)
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' q hq_dvd
  let Kbar : Subgroup (G ⧸ L) := Subgroup.zpowers x
  let K : Subgroup G := Kbar.comap (QuotientGroup.mk' L)
  have hLK : L < K := by
    refine lt_of_le_of_ne (fun g hg => ?_) (fun hEq => ?_)
    · change QuotientGroup.mk' L g ∈ Kbar
      have hg1 : QuotientGroup.mk' L g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
      rw [hg1]; exact Kbar.one_mem
    · obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective L x
      have hgK : g ∈ K := by change QuotientGroup.mk' L g ∈ Kbar; rw [hg]; exact Subgroup.mem_zpowers x
      rw [← hEq] at hgK
      have hx1 : x = 1 := hg ▸ (QuotientGroup.eq_one_iff g).mpr hgK
      rw [hx1, orderOf_one] at hx_ord
      exact hq_prime.ne_one hx_ord.symm
  have hKtop : K = ⊤ := hL.2 K hLK
  have hKbar_top : Kbar = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective L y
    have hgK : g ∈ K := hKtop.symm ▸ trivial
    exact hgK
  have hcard : Nat.card (G ⧸ L) = q := by
    have h1 : Nat.card Kbar = Nat.card (G ⧸ L) := by rw [hKbar_top, Subgroup.card_top]
    rw [← h1, Nat.card_zpowers, hx_ord]
  rw [Subgroup.index_eq_card, hcard]
  exact hq_prime

private lemma isNilpotent_of_isMulCommutative {G : Type*} [Group G] [h : IsMulCommutative G] :
    Group.IsNilpotent G := by
  let : CommGroup G := { ‹Group G› with mul_comm := h.is_comm.comm }
  infer_instance

private lemma isNilpotent_of_mulEquiv {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    [Group.IsNilpotent G] (e : G ≃* H) : Group.IsNilpotent H := by
  rw [(Group.isNilpotent_of_finite_tfae (G := H)).out 1 4 rfl rfl]
  intro p _ P
  let Q : Sylow p G :=
    { toSubgroup := P.toSubgroup.comap e.toMonoidHom
      isPGroup' := P.isPGroup'.of_injective
        { toFun := fun x => ⟨e x.1, x.2⟩
          map_one' := Subtype.ext (map_one e)
          map_mul' := fun _ _ => Subtype.ext (map_mul e _ _) }
        (fun _ _ h => Subtype.ext (e.injective (congr_arg Subtype.val h)))
      is_maximal' := fun {R} hR hle => by
        have hmap_p : IsPGroup p (R.map e.toMonoidHom) := hR.map e.toMonoidHom
        have hPle : P.toSubgroup ≤ R.map e.toMonoidHom := fun y hy =>
          ⟨e.symm y, hle (by change e (e.symm y) ∈ P.toSubgroup; simpa using hy), e.apply_symm_apply y⟩
        have hEq := P.is_maximal' hmap_p hPle
        exact le_antisymm (fun x hx => hEq ▸ ⟨x, hx, rfl⟩) hle }
  have hQ_norm : Q.toSubgroup.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := G)).out 1 4 rfl rfl).mp inferInstance p inferInstance Q
  refine ⟨fun y hy h => ?_⟩
  have h1 := hQ_norm.conj_mem (e.symm y) (by change e (e.symm y) ∈ P.toSubgroup; simpa using hy) (e.symm h)
  change e (e.symm h * e.symm y * (e.symm h)⁻¹) ∈ P.toSubgroup at h1
  simpa [map_mul, map_inv] using h1

private lemma mem_sup_of_normal_right {G : Type*} [Group G] (H K : Subgroup G) [K.Normal] {x : G}
    (hx : x ∈ H ⊔ K) : ∃ a ∈ H, ∃ b ∈ K, a * b = x := by
  let M : Subgroup G :=
    { carrier := {y | ∃ a ∈ H, ∃ b ∈ K, a * b = y}
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, H.mul_mem ha₁ ha₂, (a₂⁻¹ * b₁ * a₂) * b₂,
          K.mul_mem (by simpa using Subgroup.Normal.conj_mem inferInstance b₁ hb₁ a₂⁻¹) hb₂, by group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, H.inv_mem ha, a * b⁻¹ * a⁻¹,
          Subgroup.Normal.conj_mem inferInstance b⁻¹ (K.inv_mem hb) a, by group⟩ }
  have hle : H ⊔ K ≤ M :=
    sup_le (fun a ha => ⟨a, ha, 1, K.one_mem, mul_one a⟩)
      (fun b hb => ⟨1, H.one_mem, b, hb, one_mul b⟩)
  exact hle hx

private lemma prod_primeFactors_pow_factorization {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization n]
  exact Nat.prod_factorization_pow_eq_self hn

private lemma subgroupOf_map_subtype_eq {G : Type*} [Group G] (H : Subgroup G) (K : Subgroup H) :
    (K.map H.subtype).subgroupOf H = K := by
  ext x; simp [Subgroup.mem_subgroupOf, Subgroup.mem_map]

/-! ### Section 1: Lemma 3.3 (Metabelian Support-Density & Centralizer Bounds) -/

/-- Lemma 3.3(1) (Metabelian support-density bound):
for any finite metabelian group `P` (`P'' = 1`) and any irreducible complex
representation `ρ` of degree `d`, `|supp(ρ.character)| / |P| ≤ d^{-2/3}`. -/
theorem lem_3_3_metabelian_supp_proved (P : Type) [Group P] [Finite P]
    (hmeta : derivedSeries P 2 = ⊥)
    (d : ℕ) (ρ : Representation ℂ P (Fin d → ℂ)) (hirr : ρ.IsIrreducible) :
    (Nat.card (charSupp ρ.character) : ℝ) / (Nat.card P : ℝ) ≤
      (d : ℝ) ^ (-(2 / 3 : ℝ)) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have hd_pos : 0 < d := isIrrChar_deg_pos hirr
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hP_pos : (0 : ℝ) < (Nat.card P : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  -- A = commutator P is normal and abelian since derivedSeries P 2 = ⊥
  let A : Subgroup P := commutator P
  have : A.Normal := inferInstance
  have hAcomm : IsMulCommutative A := by
    refine ⟨⟨fun x y => ?_⟩⟩
    apply Subtype.ext
    have hcomm : ⁅x.1, y.1⁆ ∈ derivedSeries P 2 := by
      rw [derivedSeries_succ, derivedSeries_one]
      exact Subgroup.commutator_mem_commutator x.2 y.2
    rw [hmeta, Subgroup.mem_bot] at hcomm
    have h1 : x.1 * y.1 * x.1⁻¹ * y.1⁻¹ = 1 := hcomm
    calc x.1 * y.1 = (x.1 * y.1 * x.1⁻¹ * y.1⁻¹) * y.1 * x.1 := by group
      _ = y.1 * x.1 := by rw [h1]; group
  -- Apply clifford_abelian_eigenspace to A ◁ P and ρ
  obtain ⟨lam, d₀, η, hAT, hη_irr, hd_eq, hη_A, hη_mul, hsupp⟩ :=
    clifford_abelian_eigenspace A ρ hirr
  let T : Subgroup P := inertiaSubgroup A lam
  have hd₀_pos : 0 < d₀ := isIrrChar_deg_pos hη_irr
  -- T is normal in P because A = commutator P ≤ T!
  have hTnorm : T.Normal := ⟨fun t ht g => by
    have hcomm : g * t * g⁻¹ * t⁻¹ ∈ A := Subgroup.commutator_mem_commutator
      (Subgroup.mem_top g) (Subgroup.mem_top t)
    have h1 : g * t * g⁻¹ = (g * t * g⁻¹ * t⁻¹) * t := by group
    rw [h1]
    exact T.mul_mem (hAT hcomm) ht⟩
  set r : ℕ := T.index
  have hr_pos : 0 < r := subgroup_index_pos T
  have hP_card : Nat.card P = r * Nat.card T := by
    rw [mul_comm]; exact (Subgroup.card_mul_index T).symm
  -- Bound 1: charSupp ρ.character ⊆ (T : Set P), so |supp ρ| ≤ |T| = |P| / r!
  have hsupp_sub_T : ∀ g : P, ρ.character g ≠ 0 → g ∈ T := by
    intro g hg
    obtain ⟨q, hmem, _⟩ := hsupp g hg
    have h1 := hTnorm.conj_mem _ hmem q.out
    simpa [mul_assoc] using h1
  have hcard_le_T : Nat.card (charSupp ρ.character) ≤ Nat.card T := by
    let f : charSupp ρ.character → T := fun ⟨g, hg⟩ => ⟨g, hsupp_sub_T g hg⟩
    exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congr_arg (Subtype.val : T → P) h))
  -- Bound 2: On T, every t with η.character t ≠ 0 satisfies ‖η.character t‖ = d₀!
  -- Proof: factor η through Tbar = T ⧸ K where K = ker(lam) ≤ A ≤ T (normal in T!)
  let K : Subgroup T :=
    { carrier := {t : T | ∃ ha : t.1 ∈ A, lam ⟨t.1, ha⟩ = 1}
      mul_mem' := fun {x y} ⟨hxA, hx1⟩ ⟨hyA, hy1⟩ =>
        ⟨A.mul_mem hxA hyA, by
          change lam (⟨x.1, hxA⟩ * ⟨y.1, hyA⟩) = 1
          rw [map_mul, hx1, hy1, mul_one]⟩
      one_mem' := ⟨A.one_mem, map_one lam⟩
      inv_mem' := fun {x} ⟨hxA, hx1⟩ =>
        ⟨A.inv_mem hxA, by
          change lam (⟨x.1, hxA⟩⁻¹) = 1
          rw [map_inv, hx1, inv_one]⟩ }
  have hKnorm : K.Normal := ⟨fun x ⟨hxA, hx1⟩ t => by
    refine ⟨Subgroup.Normal.conj_mem inferInstance x.1 hxA t.1, ?_⟩
    -- t ∈ T = inertiaSubgroup A lam preserves lam under conjugation!
    have ht_in : ∀ a : A, lam ⟨t.1 * a.1 * t.1⁻¹,
        Subgroup.Normal.conj_mem inferInstance a.1 a.2 t.1⟩ = lam a := fun a => by
      have h1 := t.2 ⟨t.1 * a.1 * t.1⁻¹, Subgroup.Normal.conj_mem inferInstance a.1 a.2 t.1⟩
      have heq : (⟨t.1⁻¹ * (t.1 * a.1 * t.1⁻¹) * t.1, by
          simpa using Subgroup.Normal.conj_mem inferInstance _
            (Subgroup.Normal.conj_mem inferInstance a.1 a.2 t.1) t.1⁻¹⟩ : A) = a := by
        ext; group
      rw [heq] at h1
      exact h1.symm
    have hconj := ht_in ⟨x.1, hxA⟩
    simpa [hx1] using hconj⟩
  let ηbar : Representation ℂ (T ⧸ K) (Fin d₀ → ℂ) :=
    QuotientGroup.lift K η (fun x ⟨hxA, hx1⟩ => by
      have h1 := hη_A ⟨x.1, hxA⟩ x.2
      rw [hx1, Units.val_one, one_smul] at h1
      simpa [Module.End.one_eq_id] using h1)
  have hηbar_irr : ηbar.IsIrreducible :=
    (isIrreducible_of_comp_surjective (ρ := ηbar) (QuotientGroup.mk' K)
      (QuotientGroup.mk'_surjective K)).mp hη_irr
  -- For every t ∈ T with η.character t ≠ 0, mk' K t ∈ center (T ⧸ K), hence ‖η.character t‖ = d₀!
  have hη_norm_eq : ∀ t : T, η.character t ≠ 0 → ‖η.character t‖ = (d₀ : ℝ) := by
    intro t ht
    have ht_cent : QuotientGroup.mk' K t ∈ Subgroup.center (T ⧸ K) := by
      rw [Subgroup.mem_center_iff]
      intro q
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective K q
      -- Show u * t * u⁻¹ * t⁻¹ ∈ K (i.e. lam (t⁻¹ * u * t * u⁻¹) = 1)
      have ha_mem : t.1⁻¹ * u.1 * t.1 * u.1⁻¹ ∈ A := by
        have h1 : ⁅t.1⁻¹, u.1⁆ ∈ A := Subgroup.commutator_mem_commutator
          (Subgroup.mem_top _) (Subgroup.mem_top _)
        simpa [commutatorElement_def] using h1
      let a : A := ⟨t.1⁻¹ * u.1 * t.1 * u.1⁻¹, ha_mem⟩
      have hconj_eq : u * t * u⁻¹ = t * ⟨a.1, hAT a.2⟩ := by
        ext; change u.1 * t.1 * u.1⁻¹ = t.1 * (t.1⁻¹ * u.1 * t.1 * u.1⁻¹); group
      have hchar_eq : η.character (u * t * u⁻¹) = η.character t :=
        η.char_conj t u
      rw [hconj_eq, hη_mul t a (hAT a.2)] at hchar_eq
      have hlam1 : (lam a : ℂ) = 1 := mul_right_cancel₀ ht (hchar_eq.trans (one_mul _).symm)
      have hlam1' : lam a = 1 := Units.ext hlam1
      have hcomm_K : t⁻¹ * u * t * u⁻¹ ∈ K := ⟨ha_mem, hlam1'⟩
      have hq1 : QuotientGroup.mk' K (t⁻¹ * u * t * u⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hcomm_K
      simp only [map_mul, map_inv] at hq1
      calc QuotientGroup.mk' K u * QuotientGroup.mk' K t
          = QuotientGroup.mk' K t * ((QuotientGroup.mk' K t)⁻¹ * QuotientGroup.mk' K u *
              QuotientGroup.mk' K t * (QuotientGroup.mk' K u)⁻¹) * QuotientGroup.mk' K u := by group
        _ = QuotientGroup.mk' K t * QuotientGroup.mk' K u := by rw [hq1]; group
    have hmul := char_mul_central ηbar hηbar_irr 1 ⟨QuotientGroup.mk' K t, ht_cent⟩
    rw [one_mul] at hmul
    have hη_eq : η.character t = ηbar.character (QuotientGroup.mk' K t) := rfl
    rw [hη_eq, hmul, rep_char_one, norm_mul,
      centralChar_norm_one ηbar hηbar_irr, one_mul, Complex.norm_natCast]
  -- By orthogonality on T: |T| = |charSupp η| * d₀ ^ 2!
  let : Fintype T := Fintype.ofFinite T
  have horth := char_orthogonality_norm_sq η hη_irr
  have hsum_supp : ∑ t : T, ‖η.character t‖ ^ 2 =
      (Nat.card (charSupp η.character) : ℝ) * (d₀ : ℝ) ^ 2 := by
    have h1 : ∑ t : T, ‖η.character t‖ ^ 2 =
        ∑ t ∈ Finset.univ.filter (fun t : T => η.character t ≠ 0), ((d₀ : ℝ) ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : T => η.character t ≠ 0)]
      have hzero : ∑ t ∈ Finset.univ.filter (fun t : T => ¬ η.character t ≠ 0),
          ‖η.character t‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have h0 : η.character t = 0 := not_not.mp (Finset.mem_filter.mp ht).2
        simp [h0]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hη_norm_eq t (Finset.mem_filter.mp ht).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Nat.card_eq_fintype_card]
    convert congr_arg Nat.cast (Fintype.card_subtype (fun t : T => η.character t ≠ 0)).symm using 2
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
  have hsupp_eta_card : (Nat.card (charSupp η.character) : ℝ) * (d₀ : ℝ) ^ 2 = (Nat.card T : ℝ) :=
    hsum_supp.symm.trans horth
  -- Bound 2: |charSupp ρ| ≤ r * |charSupp η| (via hsupp: each g ∈ charSupp ρ is q.out * t * q.out⁻¹ for t ∈ charSupp η)
  have hcard_le_r_eta : Nat.card (charSupp ρ.character) ≤ r * Nat.card (charSupp η.character) := by
    let f : (P ⧸ T) × charSupp η.character → P := fun ⟨q, t⟩ => q.out * t.1.1 * q.out⁻¹
    -- Every g ∈ charSupp ρ is in the image of f
    have hsurj : ∀ g : charSupp ρ.character, ∃ x : (P ⧸ T) × charSupp η.character, f x = g.1 := by
      intro ⟨g, hg⟩
      obtain ⟨q, hmem, hne⟩ := hsupp g hg
      refine ⟨⟨q, ⟨⟨q.out⁻¹ * g * q.out, hmem⟩, hne⟩⟩, ?_⟩
      change q.out * (q.out⁻¹ * g * q.out) * q.out⁻¹ = g
      group
    choose inv_f hinv_f using hsurj
    have hinj : Function.Injective inv_f := fun g₁ g₂ h => by
      apply Subtype.ext
      rw [← hinv_f g₁, ← hinv_f g₂, h]
    have hle := Nat.card_le_card_of_injective inv_f hinj
    simpa [Nat.card_prod, Subgroup.index_eq_card, r] using hle
  -- Now combine Bound 1 (α ≤ 1/r) and Bound 2 (α ≤ 1/d₀^2) to get α^3 ≤ 1/d^2 ⇒ α ≤ d^(-2/3)!
  set α : ℝ := (Nat.card (charSupp ρ.character) : ℝ) / (Nat.card P : ℝ)
  have hα_nonneg : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hP_pos.le
  have hr_real_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hd₀_real_pos : (0 : ℝ) < (d₀ : ℝ) := Nat.cast_pos.mpr hd₀_pos
  have hP_real : (Nat.card P : ℝ) = (r : ℝ) * (Nat.card T : ℝ) := by exact_mod_cast hP_card
  have hα_le_r : α ≤ 1 / (r : ℝ) := by
    rw [div_le_div_iff₀ hP_pos hr_real_pos, one_mul, hP_real, mul_comm (r : ℝ)]
    have h1 : (Nat.card (charSupp ρ.character) : ℝ) ≤ (Nat.card T : ℝ) := by exact_mod_cast hcard_le_T
    nlinarith
  have hα_le_d0 : α ≤ 1 / (d₀ : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hP_pos (pow_pos hd₀_real_pos 2), one_mul, hP_real, ← hsupp_eta_card]
    have h1 : (Nat.card (charSupp ρ.character) : ℝ) ≤ (r : ℝ) * (Nat.card (charSupp η.character) : ℝ) := by
      exact_mod_cast hcard_le_r_eta
    nlinarith
  have hα_cube : α ^ 3 ≤ ((d : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 := by
    have hd_real : (d : ℝ) = (r : ℝ) * (d₀ : ℝ) := by exact_mod_cast hd_eq
    have hrhs : ((d : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 = 1 / ((r : ℝ) ^ 2 * (d₀ : ℝ) ^ 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_real_pos.le]
      have hexp : -(2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = (-2 : ℤ) := by norm_num
      rw [hexp, Real.rpow_intCast, zpow_neg, zpow_two, hd_real]; ring
    rw [hrhs]
    have h1 : α ^ 2 ≤ (1 / (r : ℝ)) ^ 2 := sq_le_sq' (by linarith) hα_le_r
    have h2 : α ^ 3 = α ^ 2 * α := by ring
    rw [h2]
    calc α ^ 2 * α ≤ (1 / (r : ℝ)) ^ 2 * (1 / (d₀ : ℝ) ^ 2) :=
          mul_le_mul h1 hα_le_d0 hα_nonneg (sq_nonneg _)
      _ = 1 / ((r : ℝ) ^ 2 * (d₀ : ℝ) ^ 2) := by ring
  -- Take cube roots (since both sides are ≥ 0)
  by_contra hlt
  push Not at hlt
  have hcube_lt : ((d : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 < α ^ 3 :=
    pow_lt_pow_left₀ hlt (Real.rpow_nonneg hd_real_pos.le _) (by norm_num)
  linarith

/-- Lemma 3.3(2) (Metabelian centralizer-to-degree bound):
for any finite metabelian group `P` and any `x ∈ P`, `b(P) ≤ |P : P'| ≤ |C_P(x)|`. -/
theorem lem_3_3_metabelian_cent_proved (P : Type) [Group P] [Finite P]
    (hmeta : derivedSeries P 2 = ⊥) (x : P) :
    maxCharDeg P ≤ (commutator P).index ∧
    (commutator P).index ≤ Nat.card (Subgroup.centralizer ({x} : Set P)) := by
  have hcomm : IsMulCommutative (commutator P) := by
    refine ⟨⟨fun a b => ?_⟩⟩
    apply Subtype.ext
    have h1 : ⁅a.1, b.1⁆ ∈ derivedSeries P 2 := by
      rw [derivedSeries_succ, derivedSeries_one]
      exact Subgroup.commutator_mem_commutator a.2 b.2
    rw [hmeta, Subgroup.mem_bot] at h1
    have h2 : a.1 * b.1 * a.1⁻¹ * b.1⁻¹ = 1 := h1
    calc a.1 * b.1 = (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) * b.1 * a.1 := by group
      _ = b.1 * a.1 := by rw [h2]; group
  refine ⟨maxCharDeg_le_index_of_comm (commutator P), ?_⟩
  -- For any g ∈ P, g * x * g⁻¹ = x * (x⁻¹ * g * x * g⁻¹), so the coset map
  -- P ⧸ C_P(x) → commutator P, g C_P(x) ↦ x⁻¹ * (g * x * g⁻¹) is injective!
  set C := Subgroup.centralizer ({x} : Set P)
  have hwell : ∀ g₁ g₂ : P, g₁⁻¹ * g₂ ∈ C →
      x⁻¹ * (g₁ * x * g₁⁻¹) = x⁻¹ * (g₂ * x * g₂⁻¹) := by
    intro g₁ g₂ hmem
    have hc : x * (g₁⁻¹ * g₂) = (g₁⁻¹ * g₂) * x :=
      Subgroup.mem_centralizer_iff.mp hmem x rfl
    have hconj : g₁ * x * g₁⁻¹ = g₂ * x * g₂⁻¹ := by
      calc g₁ * x * g₁⁻¹ = g₁ * ((g₁⁻¹ * g₂) * x * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ := by
            rw [← hc]; group
        _ = g₂ * x * g₂⁻¹ := by group
    rw [hconj]
  let f : (P ⧸ C) → commutator P := fun q =>
    Quotient.liftOn' q (fun g => ⟨x⁻¹ * (g * x * g⁻¹), by
      have h1 : ⁅x⁻¹, g⁆ ∈ commutator P := Subgroup.commutator_mem_commutator
        (Subgroup.mem_top _) (Subgroup.mem_top _)
      have heq : ⁅x⁻¹, g⁆ = x⁻¹ * (g * x * g⁻¹) := by
        simp only [commutatorElement_def, inv_inv]; group
      rwa [← heq]⟩) fun g₁ g₂ hrel => by
        apply Subtype.ext
        exact hwell g₁ g₂ (QuotientGroup.leftRel_apply.mp hrel)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
    have hval : x⁻¹ * (g₁ * x * g₁⁻¹) = x⁻¹ * (g₂ * x * g₂⁻¹) := congr_arg Subtype.val hq
    have hconj : g₁ * x * g₁⁻¹ = g₂ * x * g₂⁻¹ := mul_left_cancel hval
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    calc x * (g₁⁻¹ * g₂) = g₁⁻¹ * (g₁ * x * g₁⁻¹) * g₂ := by group
      _ = g₁⁻¹ * (g₂ * x * g₂⁻¹) * g₂ := by rw [hconj]
      _ = (g₁⁻¹ * g₂) * x := by group
  have hle : C.index ≤ Nat.card (commutator P) := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_le_card_of_injective f hf_inj
  -- |P| = |C| * |P : C| ≤ |C| * |P'|, and |P| = |P'| * |P : P'| ⇒ |P : P'| ≤ |C|!
  have h1 : Nat.card (commutator P) * (commutator P).index = Nat.card P :=
    Subgroup.card_mul_index (commutator P)
  have h2 : Nat.card C * C.index = Nat.card P := Subgroup.card_mul_index C
  have hpos : 0 < Nat.card (commutator P) := Nat.card_pos
  nlinarith

/-! ### Section 2: Lemma 3.4 (Bounded-Derived-Length Character-Degree Bounds) -/

/-- Lemma 3.4(1) (Metabelian character-degree bound):
if `P ◁ H` is a normal metabelian subgroup with `|H : P| ≤ B` and `m(H) ≤ m`, then
`b(P) ≤ max((2 B)^{3/2}, 2 B m)`. -/
theorem lem_3_4_bdl_metabelian_proved (H : Type) [Group H] [Finite H]
    (P : Subgroup H) [P.Normal] (hmeta : derivedSeries P 2 = ⊥)
    (B m : ℕ) (hB : P.index ≤ B) (hm : maxCharZeros H ≤ m) :
    (maxCharDeg P : ℝ) ≤
      max ((2 * (B : ℝ)) ^ (3 / 2 : ℝ)) (2 * (B : ℝ) * (m : ℝ)) := by
  classical
  have hB_pos : 0 < B := lt_of_lt_of_le (subgroup_index_pos P) hB
  have hB_real_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  -- Pick ρ realizing maxCharDeg P
  obtain ⟨ρ, hirr⟩ := exists_isIrr_of_maxCharDeg (G := P)
  let d := maxCharDeg P
  -- Assume for contradiction that d > (2B)^(3/2) AND d > 2 B m!
  by_contra hnot
  rw [not_le, max_lt_iff] at hnot
  obtain ⟨hd_gt_B, hd_gt_Bm⟩ := hnot
  have hd_pos : 0 < d := isIrrChar_deg_pos hirr
  have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hP_pos : (0 : ℝ) < (Nat.card P : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  -- Step 1: From lem_3_3_metabelian_supp, |supp ρ| / |P| ≤ d^(-2/3) < 1 / (2 * B)
  have hsupp_bound := lem_3_3_metabelian_supp_proved P hmeta d ρ hirr
  have hd_pow_lt : (d : ℝ) ^ (-(2 / 3 : ℝ)) < 1 / (2 * (B : ℝ)) := by
    have h2B_pos : (0 : ℝ) < 2 * (B : ℝ) := by linarith
    have h1 : (2 * (B : ℝ)) ^ (3 / 2 : ℝ) < (d : ℝ) := hd_gt_B
    have h2 : ((2 * (B : ℝ)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) < (d : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg h2B_pos.le _) h1 (by norm_num)
    rw [← Real.rpow_mul h2B_pos.le] at h2
    norm_num at h2
    rw [Real.rpow_neg hd_real_pos.le, ← one_div]
    exact one_div_lt_one_div_of_lt h2B_pos h2
  have hsupp_rho_lt : 2 * (B : ℝ) * (Nat.card (charSupp ρ.character) : ℝ) < (Nat.card P : ℝ) := by
    have h1 : (Nat.card (charSupp ρ.character) : ℝ) / (Nat.card P : ℝ) < 1 / (2 * (B : ℝ)) :=
      lt_of_le_of_lt hsupp_bound hd_pow_lt
    rw [div_lt_div_iff₀ hP_pos (by linarith : (0 : ℝ) < 2 * (B : ℝ)), one_mul] at h1
    linarith
  -- Step 2: Pick σ ∈ Irr(H) lying over ρ
  obtain ⟨dH, σ, hσ_irr, f_int, hf_ne⟩ := exists_irr_lying_over P ρ hirr
  have hcliff := clifford_supp_subset P ρ hirr σ hσ_irr f_int hf_ne
  -- Support of σ inside P has size ≤ P.index * |supp ρ| ≤ B * |supp ρ| < |P| / 2!
  let supp_σ_P : Set P := {x : P | σ.character x.1 ≠ 0}
  have hsupp_σ_card : Nat.card supp_σ_P ≤ B * Nat.card (charSupp ρ.character) := by
    let g_map : (H ⧸ P) × charSupp ρ.character → P := fun ⟨q, y⟩ =>
      ⟨q.out * y.1.1 * q.out⁻¹, Subgroup.Normal.conj_mem inferInstance y.1.1 y.1.2 q.out⟩
    have hsurj : ∀ x : supp_σ_P, ∃ z : (H ⧸ P) × charSupp ρ.character, g_map z = x.1 := by
      intro ⟨x, hx⟩
      obtain ⟨q, hne⟩ := hcliff x hx
      refine ⟨⟨q, ⟨⟨q.out⁻¹ * x.1 * q.out, by simpa using Subgroup.Normal.conj_mem inferInstance x.1 x.2 q.out⁻¹⟩, hne⟩⟩, ?_⟩
      ext; change q.out * (q.out⁻¹ * x.1 * q.out) * q.out⁻¹ = x.1; group
    choose inv_g hinv_g using hsurj
    have hinj : Function.Injective inv_g := fun x₁ x₂ h => by
      apply Subtype.ext; rw [← hinv_g x₁, ← hinv_g x₂, h]
    have hle := Nat.card_le_card_of_injective inv_g hinj
    rw [Nat.card_prod, ← Subgroup.index_eq_card] at hle
    exact le_trans hle (Nat.mul_le_mul_right _ hB)
  -- Therefore the zero set Z_P = {x : P | σ.character x.1 = 0} has 2 * |Z_P| > |P|!
  let Z_P : Set P := {x : P | σ.character x.1 = 0}
  have hZ_sum : Nat.card supp_σ_P + Nat.card Z_P = Nat.card P := by
    have : Fintype P := Fintype.ofFinite P
    simp only [Nat.card_eq_fintype_card, supp_σ_P, Z_P]
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun x : P => σ.character x.1 ≠ 0)
    simpa [not_not] using this
  have hZ_gt_half : (Nat.card P : ℝ) < 2 * (Nat.card Z_P : ℝ) := by
    have h1 : (Nat.card supp_σ_P : ℝ) ≤ (B : ℝ) * (Nat.card (charSupp ρ.character) : ℝ) := by
      exact_mod_cast hsupp_σ_card
    have h2 : (Nat.card supp_σ_P : ℝ) + (Nat.card Z_P : ℝ) = (Nat.card P : ℝ) := by
      exact_mod_cast hZ_sum
    linarith
  -- Step 3: Z_P is covered by ≤ B * m conjugacy classes of P!
  -- Specifically, let K_H be the set of zero H-conjugacy classes of σ (card ≤ m)
  let zeroH : Set (ConjClasses H) := {c | ∀ g : H, ConjClasses.mk g = c → σ.character g = 0}
  have hzeroH_card : Nat.card zeroH ≤ m := by
    have h1 : Nat.card zeroH = charZeroClassCount σ.character := rfl
    rw [h1]
    exact le_trans (le_maxCharZeros_of_isIrrChar ⟨dH, σ, hσ_irr, rfl⟩) hm
  let classesP : Set (ConjClasses P) :=
    {c : ConjClasses P | ∃ x : P, ConjClasses.mk x = c ∧ x ∈ Z_P}
  have hclassesP_card : Nat.card classesP ≤ B * m := by
    -- Map each c ∈ classesP to the H-class of a representative, lying in zeroH!
    let π_cl : ConjClasses P → ConjClasses H := ConjClasses.map P.subtype
    have hmaps : ∀ c ∈ classesP, π_cl c ∈ zeroH := by
      rintro c ⟨x, rfl, hxZ⟩ g hg
      change ConjClasses.mk g = ConjClasses.mk x.1 at hg
      rw [ConjClasses.mk_eq_mk_iff_isConj] at hg
      obtain ⟨h, hh⟩ := isConj_iff.mp hg
      have hchar := σ.char_conj g h
      rw [hh] at hchar
      exact hchar.symm.trans hxZ
    -- Each fiber of π_cl over a single H-class has cardinality ≤ P.index ≤ B!
    let : Fintype (ConjClasses P) := Fintype.ofFinite _
    let : Fintype (ConjClasses H) := Fintype.ofFinite _
    let S_H : Finset (ConjClasses H) := Finset.univ.filter (fun c => c ∈ zeroH)
    let S_P : Finset (ConjClasses P) := Finset.univ.filter (fun c => c ∈ classesP)
    have hcard_SP : Nat.card classesP = S_P.card := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype _
    have hcard_SH : Nat.card zeroH = S_H.card := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype _
    rw [hcard_SP]
    have hsub : S_P ⊆ S_H.biUnion (fun cH => Finset.univ.filter (fun cP : ConjClasses P => π_cl cP = cH)) := by
      intro cP hcP
      rw [Finset.mem_biUnion]
      have hcP' : cP ∈ classesP := (Finset.mem_filter.mp hcP).2
      exact ⟨π_cl cP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmaps cP hcP'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc S_P.card ≤ (S_H.biUnion (fun cH => Finset.univ.filter (fun cP : ConjClasses P => π_cl cP = cH))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ cH ∈ S_H, (Finset.univ.filter (fun cP : ConjClasses P => π_cl cP = cH)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _cH ∈ S_H, B := by
          refine Finset.sum_le_sum fun cH _ => ?_
          have hpre := card_conjClasses_preimage_le_index P cH
          have hcard_fib : (Finset.univ.filter (fun cP : ConjClasses P => π_cl cP = cH)).card =
              Nat.card {cP : ConjClasses P // ConjClasses.map P.subtype cP = cH} := by
            rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
          rw [hcard_fib]
          exact le_trans hpre hB
      _ = S_H.card * B := by simp
      _ = B * Nat.card zeroH := by rw [hcard_SH, mul_comm]
      _ ≤ B * m := Nat.mul_le_mul_left B hzeroH_card
  -- Step 4: By pigeonhole (exists_small_centralizer_of_class_cover), ∃ x : P with |C_P(x)| < 2 B m!
  let : Fintype P := Fintype.ofFinite P
  let : Fintype (ConjClasses P) := Fintype.ofFinite _
  let Z_fin : Finset P := Finset.univ.filter (fun x : P => x ∈ Z_P)
  let C_fin : Finset (ConjClasses P) := Finset.univ.filter (fun c : ConjClasses P => c ∈ classesP)
  have hZ_fin_card : Z_fin.card = Nat.card Z_P := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
  have hC_fin_card : C_fin.card = Nat.card classesP := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
  have hZ_big : Nat.card P < 2 * Z_fin.card := by
    have h1 : (Nat.card P : ℝ) < (2 * Z_fin.card : ℕ) := by
      push_cast; rw [hZ_fin_card]; exact hZ_gt_half
    exact_mod_cast h1
  have hcover : ∀ x ∈ Z_fin, ConjClasses.mk x ∈ C_fin := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, rfl, (Finset.mem_filter.mp hx).2⟩⟩
  obtain ⟨_, x, _, hx_cent⟩ := exists_small_centralizer_of_class_cover Z_fin C_fin hcover hZ_big
  have hcent_lt : (Nat.card (Subgroup.centralizer ({x} : Set P)) : ℝ) < 2 * (B : ℝ) * (m : ℝ) := by
    have hlt_nat : Nat.card (Subgroup.centralizer ({x} : Set P)) < 2 * (B * m) :=
      lt_of_lt_of_le hx_cent (Nat.mul_le_mul_left 2 (hC_fin_card ▸ hclassesP_card))
    have hlt_real : (Nat.card (Subgroup.centralizer ({x} : Set P)) : ℝ) < (2 * (B * m) : ℕ) := by
      exact_mod_cast hlt_nat
    push_cast at hlt_real
    linarith
  -- Step 5: Contradiction with lem_3_3_metabelian_cent!
  have h33 := lem_3_3_metabelian_cent_proved P hmeta x
  have hd_le_cent : (d : ℝ) ≤ (Nat.card (Subgroup.centralizer ({x} : Set P)) : ℝ) := by
    exact_mod_cast le_trans h33.1 h33.2
  linarith

/-- Helper: integer upper bound for Lemma 3.4(1) (`(2B)^2 + 2Bm + 1` dominates `max((2B)^{3/2}, 2Bm)`). -/
private lemma lem_3_4_bdl_metabelian_nat (H : Type) [Group H] [Finite H]
    (P : Subgroup H) [P.Normal] (hmeta : derivedSeries P 2 = ⊥)
    (B m : ℕ) (hB : P.index ≤ B) (hm : maxCharZeros H ≤ m) :
    maxCharDeg P ≤ (2 * B) ^ 2 + 2 * B * m := by
  have hreal := lem_3_4_bdl_metabelian_proved H P hmeta B m hB hm
  have hB_ge1 : 1 ≤ B := le_trans (subgroup_index_pos P) hB
  have h2B_ge1 : (1 : ℝ) ≤ 2 * (B : ℝ) := by
    have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge1
    linarith
  have hpow : (2 * (B : ℝ)) ^ (3 / 2 : ℝ) ≤ (2 * (B : ℝ)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h2B_ge1 (by norm_num)
  have hle : (maxCharDeg P : ℝ) ≤ ((2 * B) ^ 2 + 2 * B * m : ℕ) := by
    push_cast
    have hmax : max ((2 * (B : ℝ)) ^ (3 / 2 : ℝ)) (2 * (B : ℝ) * (m : ℝ)) ≤
        (2 * (B : ℝ)) ^ 2 + 2 * (B : ℝ) * (m : ℝ) := by
      refine max_le ?_ ?_
      · linarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (B : ℝ) by linarith) (Nat.cast_nonneg m)]
      · linarith [sq_nonneg (2 * (B : ℝ))]
    exact hreal.trans hmax
  exact_mod_cast hle

/-- Helper: if `N ◁ H` and `N ≤ P ◁ H`, then `P ⧸ N` (as a subgroup of `H ⧸ N`) is isomorphic
to `P ⧸ (N.subgroupOf P)` and has index `P.index` in `H ⧸ N`. -/
private lemma maxCharDeg_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    maxCharDeg G = maxCharDeg H := by
  unfold maxCharDeg
  congr 1
  ext d
  constructor
  · rintro ⟨ρ, hirr⟩
    exact ⟨ρ.comp e.symm.toMonoidHom,
      (isIrreducible_of_comp_surjective e.symm.toMonoidHom e.symm.surjective).mpr hirr⟩
  · rintro ⟨ρ, hirr⟩
    exact ⟨ρ.comp e.toMonoidHom,
      (isIrreducible_of_comp_surjective e.toMonoidHom e.surjective).mpr hirr⟩

/-- Lemma 3.4(2) (General bounded-derived-length character-degree bound):
given `(P3)` Isaacs--Passman, for every `d ≥ 1` there exists `F_d : ℕ → ℕ → ℕ` such that
any normal `p`-subgroup `P ◁ H` with `dl(P) ≤ d`, `|H : P| ≤ B`, and `m(H) ≤ m` satisfies
`b(P) ≤ F_d(B, m)`. -/
theorem lem_3_4_bdl_general_proved (hP3 : IsaacsPassmanProp) (d : ℕ) (hd : 1 ≤ d) :
    ∃ F : ℕ → ℕ → ℕ, ∀ (p : ℕ) [Fact p.Prime] (H : Type) [Group H] [Finite H]
      (P : Subgroup H) [P.Normal],
      IsPGroup p P → derivedLength P ≤ d →
      ∀ B m : ℕ, P.index ≤ B → maxCharZeros H ≤ m →
        maxCharDeg P ≤ F B m := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · -- Base case d + 1 = 1: P is abelian, so maxCharDeg P = 1!
      subst hd0
      refine ⟨fun _ _ => 1, ?_⟩
      intro p _ H _ _ P _ hP hdl B m _ _
      have : Group.IsNilpotent P := hP.isNilpotent
      have : Group.IsSolvable P := inferInstance
      have hcomm_bot : derivedSeries P 1 = ⊥ := derivedSeries_eq_bot_of_derivedLength_le hdl
      have : IsMulCommutative P := ⟨⟨fun x y => by
        have h1 : ⁅x, y⁆ ∈ derivedSeries P 1 := by
          rw [derivedSeries_one]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
        rw [hcomm_bot, Subgroup.mem_bot] at h1
        have h2 : x * y * x⁻¹ * y⁻¹ = 1 := h1
        calc x * y = (x * y * x⁻¹ * y⁻¹) * y * x := by group
          _ = y * x := by rw [h2]; group⟩⟩
      rw [maxCharDeg_eq_one_of_comm]
    -- Inductive step: d ≥ 1, prove for d + 1 using IH for d!
    have hd1 : 1 ≤ d := by omega
    obtain ⟨Fd, hFd⟩ := ih hd1
    -- Define F_{d+1}(B, m) := let B_K := (B * (Fd B m)^4)!; B_K * ((2 * B_K)^2 + 2 * B_K * m)
    refine ⟨fun B m =>
      let B_K := (B * (Fd B m) ^ 4).factorial
      B_K * ((2 * B_K) ^ 2 + 2 * B_K * m), ?_⟩
    intro p _ H _ _ P _ hP hdl B m hB hm
    have : Group.IsNilpotent P := hP.isNilpotent
    have : Group.IsSolvable P := inferInstance
    have hP_d1 : derivedSeries P (d + 1) = ⊥ := derivedSeries_eq_bot_of_derivedLength_le hdl
    -- Let N := (derivedSeries P d).map P.subtype ≤ P: N is normal in H (characteristic in P ◁ H)
    -- and N is abelian (since derivedSeries P (d+1) = ⊥)!
    let N_P : Subgroup P := derivedSeries P d
    let N : Subgroup H := N_P.map P.subtype
    have hN_le_P : N ≤ P := Subgroup.map_subtype_le N_P
    have hN_norm : N.Normal := by
      refine ⟨fun x hx h => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hx
      let conjP : MulAut P :=
        { toFun := fun u => ⟨h * u.1 * h⁻¹, Subgroup.Normal.conj_mem inferInstance u.1 u.2 h⟩
          invFun := fun u => ⟨h⁻¹ * u.1 * h, by
            have := Subgroup.Normal.conj_mem inferInstance u.1 u.2 h⁻¹
            rwa [inv_inv] at this⟩
          left_inv := fun u => by ext; simp [mul_assoc]
          right_inv := fun u => by ext; simp [mul_assoc]
          map_mul' := fun u v => by ext; simp [mul_assoc] }
      have hmem : conjP y ∈ derivedSeries P d :=
        derivedSeries_map_le conjP.toMonoidHom d ⟨y, hy, rfl⟩
      exact ⟨conjP y, hmem, rfl⟩
    have : N.Normal := hN_norm
    -- Pass to Hbar = H ⧸ N and Pbar = P.map (mk' N) ◁ Hbar!
    let π := QuotientGroup.mk' N
    let Pbar : Subgroup (H ⧸ N) := P.map π
    have : Pbar.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective N)
    -- Pbar ≃* P ⧸ N_P!
    have hNP_eq : N.subgroupOf P = N_P := subgroupOf_map_subtype_eq P N_P
    have : N_P.Normal := derivedSeries_normal P d
    let φP : P →* Pbar :=
      { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp }
    have hφP_surj : Function.Surjective φP := by
      rintro ⟨q, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hφP_ker : φP.ker = N_P := by
      ext x
      simp only [MonoidHom.mem_ker, Subtype.ext_iff, φP, MonoidHom.coe_mk, OneHom.coe_mk,
        Subgroup.coe_one]
      rw [← hNP_eq]
      exact QuotientGroup.eq_one_iff x.1
    let eP : (P ⧸ N_P) ≃* Pbar :=
      (QuotientGroup.quotientMulEquivOfEq hφP_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φP hφP_surj)
    -- Verify hypotheses of IH on Pbar ◁ H ⧸ N:
    have hPbar_p : IsPGroup p Pbar :=
      hP.of_surjective φP hφP_surj
    have hPbar_dl : derivedLength Pbar ≤ d := by
      have : Group.IsNilpotent Pbar := hPbar_p.isNilpotent
      have : Group.IsSolvable Pbar := inferInstance
      rw [derivedLength_le_iff]
      -- derivedSeries (P ⧸ N_P) d = ⊥ since derivedSeries P d = N_P!
      have h1 : derivedSeries (P ⧸ N_P) d = ⊥ := by
        rw [← QuotientGroup.mk'_surjective N_P |> map_derivedSeries_eq (f := QuotientGroup.mk' N_P)]
        rw [Subgroup.map_eq_bot_iff]
        intro x hx
        exact (QuotientGroup.eq_one_iff x).mpr hx
      have h2 := derivedSeries_map_le eP.toMonoidHom d
      rw [h1, Subgroup.map_bot] at h2
      have h3 := map_derivedSeries_eq (f := eP.toMonoidHom) eP.surjective d
      rw [← h3, h1, Subgroup.map_bot]
    have hPbar_idx : Pbar.index ≤ B := by
      have heq : Pbar.index = P.index := by
        -- P.comap π? Wait: N ≤ P ⇒ (P.map π).comap π = P ⇒ Pbar.index = P.index!
        have hcomap : Pbar.comap π = P := by
          ext g
          simp only [Subgroup.mem_comap, Pbar, Subgroup.mem_map]
          constructor
          · rintro ⟨x, hxP, hgx⟩
            have hmem : x⁻¹ * g ∈ N := by
              rw [← QuotientGroup.eq_one_iff]
              change π (x⁻¹ * g) = 1
              rw [map_mul, map_inv, hgx, inv_mul_cancel]
            have : g = x * (x⁻¹ * g) := by group
            rw [this]
            exact P.mul_mem hxP (hN_le_P hmem)
          · intro hg; exact ⟨g, hg, rfl⟩
        rw [← hcomap]
        exact (Subgroup.index_comap_of_surjective Pbar (QuotientGroup.mk'_surjective N)).symm
      rw [heq]; exact hB
    have hm_bar : maxCharZeros (H ⧸ N) ≤ m :=
      le_trans (eq_2_1_quotient_mono_proved H N) hm
    -- Apply IH to Pbar ◁ H ⧸ N!
    have hb_Pbar : maxCharDeg Pbar ≤ Fd B m :=
      hFd p (H ⧸ N) Pbar hPbar_p hPbar_dl B m hPbar_idx hm_bar
    -- Apply (P3) Isaacs-Passman to the nilpotent group Pbar!
    obtain ⟨Abar, hAbar_comm, hAbar_idx⟩ := hP3 Pbar hPbar_p.isNilpotent
    have hAbar_idx_le : Abar.index ≤ (Fd B m) ^ 4 :=
      le_trans hAbar_idx (Nat.pow_le_pow_left hb_Pbar 4)
    -- Pull Abar back to A ≤ H (with N ≤ A ≤ P)
    let A : Subgroup H := (Abar.map Pbar.subtype).comap π
    have hA_le_P : A ≤ P := by
      intro g hg
      obtain ⟨x, hx, hxq⟩ := hg
      obtain ⟨y, hyP, hyq⟩ := x.2
      have hmem : y⁻¹ * g ∈ N := by
        rw [← QuotientGroup.eq_one_iff]
        change π (y⁻¹ * g) = 1
        have hxq' : x.1 = π g := hxq
        rw [map_mul, map_inv, hyq, hxq', inv_mul_cancel]
      have : g = y * (y⁻¹ * g) := by group
      rw [this]
      exact P.mul_mem hyP (hN_le_P hmem)
    -- Index |H : A| = |H : P| * |P : A| ≤ B * (Fd B m)^4!
    have hA_idx : A.index ≤ B * (Fd B m) ^ 4 := by
      have h1 : A.index = (Abar.map Pbar.subtype).index :=
        Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)
      have h2 : (Abar.map Pbar.subtype).index = Abar.index * Pbar.index := by
        have hle : Abar.map Pbar.subtype ≤ Pbar := Subgroup.map_subtype_le Abar
        rw [← Subgroup.relIndex_mul_index hle, Subgroup.relIndex, subgroupOf_map_subtype_eq]
      rw [h1, h2, mul_comm]
      exact Nat.mul_le_mul hPbar_idx hAbar_idx_le
    -- Take K := A.normalCore ◁ H!
    let K : Subgroup H := A.normalCore
    have : K.Normal := A.normalCore_normal
    have hK_le_A : K ≤ A := A.normalCore_le
    have hK_le_P : K ≤ P := hK_le_A.trans hA_le_P
    set B_K := (B * (Fd B m) ^ 4).factorial
    have hK_idx : K.index ≤ B_K :=
      le_trans (index_normalCore_le_factorial A) (Nat.factorial_le hA_idx)
    -- Show K is METABELIAN (derivedSeries K 2 = ⊥):
    -- K ≤ A ⇒ commutator K maps into commutator Abar = ⊥ in Pbar, so commutator K ≤ N,
    -- and N = derivedSeries P d is ABELIAN (since derivedSeries P (d+1) = ⊥)!
    have hK_meta : derivedSeries K 2 = ⊥ := by
      rw [derivedSeries_succ, derivedSeries_one, Subgroup.eq_bot_iff_forall]
      intro x hx
      -- First show every element of commutator K lies in N!
      have hcomm_in_N : ∀ u ∈ commutator K, u.1 ∈ N := by
        intro u hu
        have hle : commutator K ≤ N.subgroupOf K := by
          change ⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆ ≤ N.subgroupOf K
          rw [Subgroup.commutator_le]
          intro a _ b _
          change ⁅a.1, b.1⁆ ∈ N
          rw [← QuotientGroup.eq_one_iff]
          change π (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) = 1
          have haA : π a.1 ∈ Abar.map Pbar.subtype := hK_le_A a.2
          have hbA : π b.1 ∈ Abar.map Pbar.subtype := hK_le_A b.2
          obtain ⟨a', ha', ha'eq⟩ := haA
          obtain ⟨b', hb', hb'eq⟩ := hbA
          have hcomm_ab : a'.1 * b'.1 = b'.1 * a'.1 :=
            congr_arg (fun z : Pbar => z.1) (congr_arg Subtype.val
              (hAbar_comm.is_comm.comm ⟨a', ha'⟩ ⟨b', hb'⟩))
          simp only [map_mul, map_inv, ← ha'eq, ← hb'eq]
          change a'.1 * b'.1 * (a'.1)⁻¹ * (b'.1)⁻¹ = 1
          rw [hcomm_ab]; group
        exact hle hu
      -- Every element of N = (derivedSeries P d).map P.subtype commutes with every other element of N!
      have hN_comm : ∀ u v : H, u ∈ N → v ∈ N → u * v = v * u := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        have h1 : ⁅u, v⁆ ∈ derivedSeries P (d + 1) := by
          rw [derivedSeries_succ]
          exact Subgroup.commutator_mem_commutator hu hv
        rw [hP_d1, Subgroup.mem_bot] at h1
        have h2 : u.1 * v.1 * u.1⁻¹ * v.1⁻¹ = 1 := congr_arg Subtype.val h1
        calc u.1 * v.1 = (u.1 * v.1 * u.1⁻¹ * v.1⁻¹) * v.1 * u.1 := by group
          _ = v.1 * u.1 := by rw [h2]; group
      -- Therefore ⁅commutator K, commutator K⁆ = ⊥!
      have hle2 : ⁅commutator K, commutator K⁆ ≤ ⊥ := by
        rw [Subgroup.commutator_le]
        intro a ha b hb
        rw [Subgroup.mem_bot]
        apply Subtype.ext
        change a.1 * b.1 * a.1⁻¹ * b.1⁻¹ = 1
        rw [hN_comm a.1 b.1 (hcomm_in_N a ha) (hcomm_in_N b hb)]
        group
      exact hle2 hx
    -- Apply Lemma 3.4(1) (metabelian) to K ◁ H!
    have hb_K : maxCharDeg K ≤ (2 * B_K) ^ 2 + 2 * B_K * m :=
      lem_3_4_bdl_metabelian_nat H K hK_meta B_K m hK_idx hm
    -- Finally b(P) ≤ |P : K| * b(K) ≤ |H : K| * b(K) ≤ B_K * ((2*B_K)^2 + 2*B_K*m)!
    let K_P : Subgroup P := K.subgroupOf P
    have hKP_deg : maxCharDeg K_P = maxCharDeg K := by
      let eK : K_P ≃* K :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hK_le_P x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      exact maxCharDeg_congr eK
    have hKP_idx : K_P.index ≤ B_K := by
      have h1 : K_P.index * P.index = K.index := Subgroup.relIndex_mul_index hK_le_P
      have h2 : K_P.index ≤ K.index := by
        have := subgroup_index_pos P
        nlinarith
      exact le_trans h2 hK_idx
    have hfinal := maxCharDeg_le_index_mul_maxCharDeg K_P
    rw [hKP_deg] at hfinal
    exact le_trans hfinal (Nat.mul_le_mul hKP_idx hb_K)

/-! ### Section 3: Clifford Linear-Eigenspace Support & Lemma 3.5 (Nonabelian Prime Bound) -/

/-- Pairwise distinct linear characters of `N` have independent simultaneous eigenspaces. -/
private lemma iSupIndep_eigenspaces {N V : Type*} [Group N] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ N V) {ι : Type*} [DecidableEq ι]
    (μ : ι → (N →* ℂˣ)) (hμ_inj : Function.Injective μ) :
    iSupIndep (fun i : ι =>
      ({ carrier := {v : V | ∀ x : N, ρ x v = (μ i x : ℂ) • v}
         add_mem' := fun {u v} hu hv x => by rw [map_add, hu x, hv x, smul_add]
         zero_mem' := fun x => by simp
         smul_mem' := fun c v hv x => by rw [map_smul, hv x, smul_comm] } : Submodule ℂ V)) := by
  let E (i : ι) : Submodule ℂ V :=
    { carrier := {v : V | ∀ x : N, ρ x v = (μ i x : ℂ) • v}
      add_mem' := fun {u v} hu hv x => by rw [map_add, hu x, hv x, smul_add]
      zero_mem' := fun x => by simp
      smul_mem' := fun c v hv x => by rw [map_smul, hv x, smul_comm] }
  -- Prove by induction on Finset s: if ∑ i ∈ s, f i = 0 with f i ∈ E i, then ∀ i ∈ s, f i = 0
  have hsum_zero : ∀ (s : Finset ι) (f : ι → V), (∀ i ∈ s, f i ∈ E i) →
      (∑ i ∈ s, f i) = 0 → ∀ i ∈ s, f i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ _ _ hi; exact absurd hi (Finset.notMem_empty _)
    | insert a s ha ih =>
      intro f hf hsum
      -- Wait: for any i ∈ s, μ i ≠ μ a, so apply (ρ x - μ a x • id) to kill f a!
      have hkill : ∀ i ∈ s, f i = 0 := by
        -- Inductively kill a: wait, we need one x per i, OR just kill a using induction on s.card!
        -- Even cleaner: strong induction on s.card!
        intro i hi
        -- Wait: pick x ∈ N with μ i x ≠ μ a x; applying (ρ x - μ a x • id) sends f j ↦ (μ j x - μ a x) • f j,
        -- which kills f a and leaves a sum over s (still in E j!) with coefficient (μ i x - μ a x) ≠ 0 on f i!
        have hne_μ : μ i ≠ μ a := fun h => ha (hμ_inj h ▸ hi)
        have hex : ∃ x : N, (μ i x : ℂ) ≠ (μ a x : ℂ) := by
          by_contra hall; push Not at hall
          apply hne_μ; ext x; exact hall x
        obtain ⟨x, hx⟩ := hex
        let g : ι → V := fun j => ((μ j x : ℂ) - (μ a x : ℂ)) • f j
        have hg_mem : ∀ j ∈ s, g j ∈ E j := fun j hj => (E j).smul_mem _ (hf j (Finset.mem_insert_of_mem hj))
        have hg_sum : ∑ j ∈ s, g j = 0 := by
          have h1 : (ρ x) (∑ j ∈ insert a s, f j) - (μ a x : ℂ) • (∑ j ∈ insert a s, f j) = 0 := by
            rw [hsum, map_zero, smul_zero, sub_self]
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha] at h1
          have hfa : ρ x (f a) - (μ a x : ℂ) • f a = 0 := by
            rw [hf a (Finset.mem_insert_self a s) x, sub_self]
          rw [hfa, zero_add] at h1
          have hterm : ∀ j ∈ s, ρ x (f j) - (μ a x : ℂ) • f j = g j := fun j hj => by
            rw [hf j (Finset.mem_insert_of_mem hj) x, ← sub_smul]
          rwa [Finset.sum_congr rfl hterm] at h1
        have hgi := ih g hg_mem hg_sum i hi
        exact (smul_eq_zero.mp hgi).resolve_left (sub_ne_zero.mpr hx)
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · rw [Finset.sum_insert ha, Finset.sum_eq_zero hkill, add_zero] at hsum
        exact hsum
      · exact hkill i his
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro v hvi hvs
  have hv_sum : ∃ (s : Finset ι) (f : ι → V), i ∉ s ∧ (∀ j ∈ s, f j ∈ E j) ∧ ∑ j ∈ s, f j = v := by
    have hle : (⨆ (j) (_ : j ≠ i), E j) ≤
        { carrier := {w | ∃ (s : Finset ι) (f : ι → V), i ∉ s ∧ (∀ j ∈ s, f j ∈ E j) ∧ ∑ j ∈ s, f j = w}
          add_mem' := fun {w₁ w₂} ⟨s₁, f₁, hi₁, hf₁, hw₁⟩ ⟨s₂, f₂, hi₂, hf₂, hw₂⟩ => by
            refine ⟨s₁ ∪ s₂, fun j => (if j ∈ s₁ then f₁ j else 0) + (if j ∈ s₂ then f₂ j else 0),
              fun h => (Finset.mem_union.mp h).elim hi₁ hi₂, fun j _ => ?_, ?_⟩
            · refine (E j).add_mem ?_ ?_
              · split_ifs with h1; exact hf₁ j h1; exact (E j).zero_mem
              · split_ifs with h2; exact hf₂ j h2; exact (E j).zero_mem
            · rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
                Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, hw₁, hw₂]
          zero_mem' := ⟨∅, fun _ => 0, Finset.notMem_empty i, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
          smul_mem' := fun c w ⟨s, f, hi, hf, hw⟩ =>
            ⟨s, fun j => c • f j, hi, fun j hj => (E j).smul_mem c (hf j hj), by
              rw [← Finset.smul_sum, hw]⟩ } := by
      refine iSup₂_le fun j hji w hw => ?_
      exact ⟨{j}, fun _ => w, by simpa using hji.symm, fun k hk => by
        rw [Finset.mem_singleton.mp hk]; exact hw, by simp⟩
    exact hle hvs
  obtain ⟨s, f, his, hf, hfv⟩ := hv_sum
  let f' : ι → V := fun j => if j = i then -v else f j
  have h0 : ∑ j ∈ insert i s, f' j = 0 := by
    rw [Finset.sum_insert his]
    simp only [f', ite_true]
    have hrest : ∑ j ∈ s, (if j = i then -v else f j) = ∑ j ∈ s, f j :=
      Finset.sum_congr rfl fun j hj => by
        have hne : j ≠ i := fun h => his (h ▸ hj)
        simp [hne]
    rw [hrest, hfv, neg_add_cancel]
  have hf'_mem : ∀ j ∈ insert i s, f' j ∈ E j := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · simpa [f'] using (E j).neg_mem hvi
    · have hne : j ≠ i := fun h => his (h ▸ hjs)
      simp only [f', hne, ite_false]
      exact hf j hjs
  have hfi := hsum_zero (insert i s) f' hf'_mem h0 i (Finset.mem_insert_self i s)
  simp only [f', ite_true, neg_eq_zero] at hfi
  exact hfi

/-- General Clifford linear-eigenspace support theorem:
if `N ◁ G`, `lam : N →* ℂˣ`, `ρ : Representation ℂ G (Fin d → ℂ)` is irreducible,
and there exists a nonzero vector `u₀` with `∀ x : N, ρ x.1 u₀ = (lam x : ℂ) • u₀`, then:
(1) if `inertiaSubgroup N lam = ⊤`, then `∀ x : N, ρ x.1 = (lam x : ℂ) • LinearMap.id`;
(2) for every `g : G`, `ρ.character g ≠ 0` implies `∃ q : G ⧸ inertiaSubgroup N lam,
    q.out⁻¹ * g * q.out ∈ inertiaSubgroup N lam`. -/
theorem clifford_linear_eigenspace_supp {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (lam : N →* ℂˣ)
    {d : ℕ} (ρ : Representation ℂ G (Fin d → ℂ)) (hirr : ρ.IsIrreducible)
    (u₀ : Fin d → ℂ) (hu₀_ne : u₀ ≠ 0)
    (hu₀_eig : ∀ x : N, ρ x.1 u₀ = (lam x : ℂ) • u₀) :
    (inertiaSubgroup N lam = ⊤ → ∀ x : N, ρ x.1 = (lam x : ℂ) • LinearMap.id) ∧
    (∀ g : G, ρ.character g ≠ 0 →
      ∃ q : G ⧸ inertiaSubgroup N lam, q.out⁻¹ * g * q.out ∈ inertiaSubgroup N lam) := by
  classical
  set T := inertiaSubgroup N lam
  let V_lam : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {v | ∀ x : N, ρ x.1 v = (lam x : ℂ) • v}
      add_mem' := fun {u v} hu hv x => by rw [map_add, hu x, hv x, smul_add]
      zero_mem' := fun x => by simp
      smul_mem' := fun c v hv x => by rw [map_smul, hv x, smul_comm] }
  have hV_ne : V_lam ≠ ⊥ := fun hbot => hu₀_ne (by
    have : u₀ ∈ V_lam := hu₀_eig
    rwa [hbot, Submodule.mem_bot] at this)
  -- For any g : G, V_lam.map (ρ g) is the (g • lam)-eigenspace!
  let conjLam (g : G) : N →* ℂˣ :=
    { toFun := fun x => lam ⟨g⁻¹ * x.1 * g, by
        have := Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⁻¹
        rwa [inv_inv] at this⟩
      map_one' := by
        have h1 : (⟨g⁻¹ * (1 : N).1 * g, by
            have := Subgroup.Normal.conj_mem inferInstance (1 : N).1 (1 : N).2 g⁻¹
            rwa [inv_inv] at this⟩ : N) = 1 := by ext; simp
        change lam ⟨g⁻¹ * (1 : N).1 * g, _⟩ = 1
        rw [h1, map_one]
      map_mul' := fun x y => by
        change lam _ = lam _ * lam _
        rw [← map_mul]; congr 1; ext
        change g⁻¹ * (x.1 * y.1) * g = (g⁻¹ * x.1 * g) * (g⁻¹ * y.1 * g); group }
  have hmap_le_eig : ∀ (g : G) (v : Fin d → ℂ), v ∈ V_lam.map (ρ g) →
      ∀ x : N, ρ x.1 v = (conjLam g x : ℂ) • v := by
    rintro g _ ⟨w, hw, rfl⟩ x
    let x' : N := ⟨g⁻¹ * x.1 * g, by
      have := Subgroup.Normal.conj_mem inferInstance x.1 x.2 g⁻¹
      rwa [inv_inv] at this⟩
    calc ρ x.1 (ρ g w) = ρ g (ρ x'.1 w) := by
          simp only [← Module.End.mul_apply, ← map_mul]; congr 2; change x.1 * g = g * (g⁻¹ * x.1 * g); group
      _ = ρ g ((lam x' : ℂ) • w) := by rw [hw x']
      _ = (conjLam g x : ℂ) • ρ g w := map_smul (ρ g) _ _
  have hV_Tinv : ∀ t ∈ T, ∀ v ∈ V_lam, ρ t v ∈ V_lam := by
    intro t ht v hv x
    have h1 := hmap_le_eig t (ρ t v) ⟨v, hv, rfl⟩ x
    have h2 : conjLam t x = lam x := ht x
    rwa [h2] at h1
  -- Span of all translates is a nonzero G-subrep of irreducible ρ, hence ⊤!
  have hspan_top : (⨆ g : G, V_lam.map (ρ g)) = ⊤ := by
    let U : Subrepresentation ρ :=
      { toSubmodule := ⨆ g : G, V_lam.map (ρ g)
        apply_mem_toSubmodule := fun g v hv => by
          have hle : (⨆ x : G, V_lam.map (ρ x)) ≤ (⨆ x : G, V_lam.map (ρ x)).comap (ρ g) := by
            refine iSup_le fun x => ?_
            rintro _ ⟨w, hw, rfl⟩
            rw [Submodule.mem_comap, ← Module.End.mul_apply, ← map_mul]
            exact Submodule.mem_iSup_of_mem (g * x) ⟨w, hw, rfl⟩
          exact hle hv }
    rcases hirr.2 U with hbot | htop
    · exfalso; apply hV_ne
      rw [← le_bot_iff]
      have h1 : V_lam ≤ U.toSubmodule := le_iSup_of_le (1 : G) (fun v hv => ⟨v, hv, by simp⟩)
      rwa [congr_arg Subrepresentation.toSubmodule hbot] at h1
    · exact congr_arg Subrepresentation.toSubmodule htop
  refine ⟨?_, ?_⟩
  · -- Part 1: T = ⊤ ⇒ V_lam = ⊤ ⇒ ∀ x : N, ρ x.1 = (lam x : ℂ) • id!
    intro hT_top x
    have hV_top : V_lam = ⊤ := by
      rw [← hspan_top]
      refine le_antisymm (le_iSup_of_le (1 : G) (fun v hv => ⟨v, hv, by simp⟩)) (iSup_le fun g => ?_)
      rintro _ ⟨w, hw, rfl⟩
      exact hV_Tinv g (hT_top.symm ▸ trivial) w hw
    apply LinearMap.ext; intro v
    exact (hV_top.symm ▸ trivial : v ∈ V_lam) x
  · -- Part 2: Direct sum decomposition over G ⧸ T + zero trace if g fixes no coset!
    intro g hg_ne
    by_contra hnofix
    push Not at hnofix
    -- Define well-defined character μ : (G ⧸ T) → (N →* ℂˣ)
    let μ : (G ⧸ T) → (N →* ℂˣ) := fun q =>
      Quotient.liftOn' q conjLam fun g₁ g₂ hrel => by
        have hmem : g₁⁻¹ * g₂ ∈ T := QuotientGroup.leftRel_apply.mp hrel
        apply MonoidHom.ext; intro x
        have h1 := hmem ⟨g₁⁻¹ * x.1 * g₁, by
          have := Subgroup.Normal.conj_mem inferInstance x.1 x.2 g₁⁻¹
          rwa [inv_inv] at this⟩
        change lam ⟨g₁⁻¹ * x.1 * g₁, _⟩ = lam ⟨g₂⁻¹ * x.1 * g₂, _⟩
        rw [← h1]; congr 1; ext
        change (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * x.1 * g₁) * (g₁⁻¹ * g₂) = g₂⁻¹ * x.1 * g₂
        group
    have hμ_inj : Function.Injective μ := by
      intro q₁ q₂ hq
      obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      intro x
      have h1 := DFunLike.congr_fun hq ⟨g₁ * x.1 * g₁⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 g₁⟩
      change lam ⟨g₁⁻¹ * (g₁ * x.1 * g₁⁻¹) * g₁, _⟩ = lam ⟨g₂⁻¹ * (g₁ * x.1 * g₁⁻¹) * g₂, _⟩ at h1
      have hl : (⟨g₁⁻¹ * (g₁ * x.1 * g₁⁻¹) * g₁, by
          simpa using Subgroup.Normal.conj_mem inferInstance _
            (Subgroup.Normal.conj_mem inferInstance x.1 x.2 g₁) g₁⁻¹⟩ : N) = x := by ext; group
      have hr : (⟨g₂⁻¹ * (g₁ * x.1 * g₁⁻¹) * g₂, by
          simpa using Subgroup.Normal.conj_mem inferInstance _
            (Subgroup.Normal.conj_mem inferInstance x.1 x.2 g₁) g₂⁻¹⟩ : N) =
          ⟨(g₁⁻¹ * g₂)⁻¹ * x.1 * (g₁⁻¹ * g₂), by
            simpa using Subgroup.Normal.conj_mem inferInstance x.1 x.2 (g₁⁻¹ * g₂)⁻¹⟩ := by ext; group
      rw [hl, hr] at h1
      exact h1.symm
    -- cosetTranslate q ≤ eigenspace(μ q), so cosetTranslate is iSupIndep!
    let tr := cosetTranslate ρ T V_lam hV_Tinv
    have htr_le : ∀ q : G ⧸ T, tr q ≤
        ({ carrier := {v | ∀ x : N, ρ x.1 v = (μ q x : ℂ) • v}
           add_mem' := fun {u v} hu hv x => by rw [map_add, hu x, hv x, smul_add]
           zero_mem' := fun x => by simp
           smul_mem' := fun c v hv x => by rw [map_smul, hv x, smul_comm] } : Submodule ℂ (Fin d → ℂ)) := by
      intro q; obtain ⟨h, rfl⟩ := Quotient.exists_rep q
      exact hmap_le_eig h
    have hindep : iSupIndep tr :=
      (iSupIndep_eigenspaces (ρ.comp N.subtype) μ hμ_inj).mono htr_le
    have htr_span : (⨆ q : G ⧸ T, tr q) = ⊤ := by
      rw [eq_top_iff, ← hspan_top]
      exact iSup_le fun h => le_iSup_of_le (h : G ⧸ T) le_rfl
    have hint : DirectSum.IsInternal tr :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨hindep, htr_span⟩
    -- Conjugate ρ g along the direct-sum equivalence e : (⨁ q, tr q) ≃ₗ[ℂ] (Fin d → ℂ)
    let e : (⨁ q : G ⧸ T, tr q) ≃ₗ[ℂ] (Fin d → ℂ) := LinearEquiv.ofBijective (DirectSum.coeLinearMap tr) hint
    have : Fintype (G ⧸ T) := Fintype.ofFinite (G ⧸ T)
    -- Build a basis of ⨁ q, tr q by taking a basis on each component tr q!
    -- Even simpler: trace of T_map := e.symm ∘ ρ g ∘ e equals ∑ q, trace(π_q ∘ T_map ∘ ι_q)!
    -- And since g • q ≠ q for ALL q, π_q ∘ T_map ∘ ι_q = 0 for ALL q!
    let T_map : Module.End ℂ (⨁ q : G ⧸ T, tr q) :=
      e.symm.toLinearMap.comp ((ρ g).comp e.toLinearMap)
    have htrace_eq : ρ.character g = LinearMap.trace ℂ _ T_map :=
      (LinearMap.trace_conj' (ρ g) e.symm).symm
    -- For every q : G ⧸ T, g • q ≠ q!
    have hgq_ne : ∀ q : G ⧸ T, g • q ≠ q := fun q hq => by
      have hq_out : (q.out : G ⧸ T) = q := Quotient.out_eq' q
      rw [← hq_out] at hq
      change (QuotientGroup.mk (g * q.out) : G ⧸ T) = QuotientGroup.mk q.out at hq
      rw [QuotientGroup.eq] at hq
      have h1 := T.inv_mem hq
      have h2 : ((g * q.out)⁻¹ * q.out)⁻¹ = q.out⁻¹ * g * q.out := by group
      exact hnofix q (h2 ▸ h1)
    -- Show every diagonal block (proj q) ∘ T_map ∘ (lof q) = 0!
    have hdiag_zero : ∀ q : G ⧸ T,
        (DirectSum.component ℂ (G ⧸ T) (fun q => tr q) q).comp
          (T_map.comp (DirectSum.lof ℂ (G ⧸ T) (fun q => tr q) q)) = 0 := by
      intro q
      apply LinearMap.ext; intro v
      have hv_mem : ρ g v.1 ∈ tr (g • q) := by
        have hq_out : (q.out : G ⧸ T) = q := Quotient.out_eq' q
        have hv' : v.1 ∈ V_lam.map (ρ q.out) := by
          have htr_eq : tr q = V_lam.map (ρ q.out) := by
            conv_lhs => rw [← hq_out]
            exact cosetTranslate_mk ρ T V_lam hV_Tinv q.out
          exact htr_eq ▸ v.2
        obtain ⟨w, hw, hvw⟩ := hv'
        have hgq : ((g * q.out : G) : G ⧸ T) = g • q := by
          change g • (q.out : G ⧸ T) = g • q; rw [hq_out]
        rw [← hgq]
        change ρ g v.1 ∈ V_lam.map (ρ (g * q.out))
        refine ⟨w, hw, ?_⟩
        rw [map_mul, Module.End.mul_apply, hvw]
      have hT_lof : T_map (DirectSum.lof ℂ (G ⧸ T) (fun q => tr q) q v) =
          DirectSum.lof ℂ (G ⧸ T) (fun q => tr q) (g • q) ⟨ρ g v.1, hv_mem⟩ := by
        apply e.injective
        simp only [T_map, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        change ρ g (DirectSum.coeLinearMap tr (DirectSum.lof ℂ (G ⧸ T) (fun q => tr q) q v)) =
          DirectSum.coeLinearMap tr (DirectSum.lof ℂ (G ⧸ T) (fun q => tr q) (g • q) ⟨ρ g v.1, hv_mem⟩)
        simp
      change DirectSum.component ℂ (G ⧸ T) (fun q => tr q) q
        (T_map (DirectSum.lof ℂ (G ⧸ T) (fun q => tr q) q v)) = 0
      rw [hT_lof]
      exact DirectSum.of_eq_of_ne _ _ _ (hgq_ne q).symm
    -- Therefore trace T_map = 0 (since id = ∑ q, lof q ∘ component q)!
    have hid : (LinearMap.id : Module.End ℂ (⨁ q : G ⧸ T, tr q)) =
        ∑ q : G ⧸ T, (DirectSum.lof ℂ (G ⧸ T) (fun q => tr q) q).comp
          (DirectSum.component ℂ (G ⧸ T) (fun q => tr q) q) := by
      apply LinearMap.ext; intro x
      simp only [LinearMap.id_apply, LinearMap.sum_apply, LinearMap.comp_apply]
      exact (DirectSum.sum_univ_of x).symm
    have htr0 : LinearMap.trace ℂ _ T_map = 0 := by
      calc LinearMap.trace ℂ _ T_map = LinearMap.trace ℂ _ (T_map.comp LinearMap.id) := by simp
        _ = LinearMap.trace ℂ _ (∑ q : G ⧸ T, T_map.comp
              ((DirectSum.lof ℂ (G ⧸ T) (fun q => tr q) q).comp
                (DirectSum.component ℂ (G ⧸ T) (fun q => tr q) q))) := by
            rw [hid]
            change LinearMap.trace ℂ _ (T_map * ∑ q, _) = _
            rw [Finset.mul_sum]; rfl
        _ = ∑ q : G ⧸ T, LinearMap.trace ℂ _ (T_map.comp
              ((DirectSum.lof ℂ (G ⧸ T) (fun q => tr q) q).comp
                (DirectSum.component ℂ (G ⧸ T) (fun q => tr q) q))) := map_sum _ _ _
        _ = ∑ q : G ⧸ T, LinearMap.trace ℂ _
              ((DirectSum.component ℂ (G ⧸ T) (fun q => tr q) q).comp
                (T_map.comp (DirectSum.lof ℂ (G ⧸ T) (fun q => tr q) q))) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [← LinearMap.comp_assoc]
            exact LinearMap.trace_comp_comm'
              (DirectSum.component ℂ (G ⧸ T) (fun q => tr q) q)
              (T_map.comp (DirectSum.lof ℂ (G ⧸ T) (fun q => tr q) q))
        _ = 0 := by simp [hdiag_zero]
    exact hg_ne (htrace_eq.trans htr0)

/-- Every nonlinear irreducible complex representation `ρ` of a finite `p`-group `P`
vanishes outside some normal subgroup `L ◁ P` of index `p`. -/
theorem exists_index_p_normal_supp_le {p : ℕ} [hpFact : Fact p.Prime] :
    ∀ (n : ℕ) (P : Type) [Group P] [Finite P], Nat.card P ≤ n → IsPGroup p P →
      ∀ (d : ℕ) (ρ : Representation ℂ P (Fin d → ℂ)), ρ.IsIrreducible → 2 ≤ d →
        ∃ (L : Subgroup P), L.Normal ∧ L.index = p ∧
          ∀ g : P, ρ.character g ≠ 0 → g ∈ L := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P _ _ hcard hP d ρ hirr hd2
    have hp : p.Prime := hpFact.out
    have : Group.IsNilpotent P := hP.isNilpotent
    by_cases hker : ρ.ker ≠ ⊥
    · let K := ρ.ker
      have : K.Normal := inferInstance
      have hcard_lt : Nat.card (P ⧸ K) < Nat.card P := by
        have h1 : Nat.card K * Nat.card (P ⧸ K) = Nat.card P := by
          rw [← Subgroup.index_eq_card]; exact Subgroup.card_mul_index K
        have hK_gt1 : 1 < Nat.card K := by
          obtain ⟨⟨x, hxK⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hker
          have : Nontrivial K := ⟨⟨⟨x, hxK⟩, 1, hx1⟩⟩
          exact Finite.one_lt_card
        have hQ_pos : 0 < Nat.card (P ⧸ K) := Nat.card_pos
        nlinarith
      let ρbar : Representation ℂ (P ⧸ K) (Fin d → ℂ) :=
        QuotientGroup.lift K ρ (fun _ hx => hx)
      have hρbar_irr : ρbar.IsIrreducible :=
        (isIrreducible_of_comp_surjective (ρ := ρbar) (QuotientGroup.mk' K)
          (QuotientGroup.mk'_surjective K)).mp hirr
      obtain ⟨Lbar, hLbar_norm, hLbar_idx, hLbar_supp⟩ :=
        ih (Nat.card (P ⧸ K)) (lt_of_lt_of_le hcard_lt hcard) (P ⧸ K) le_rfl
          (hP.to_quotient K) d ρbar hρbar_irr hd2
      have : Lbar.Normal := hLbar_norm
      refine ⟨Lbar.comap (QuotientGroup.mk' K), Subgroup.Normal.comap hLbar_norm _, ?_, ?_⟩
      · rw [Subgroup.index_comap_of_surjective Lbar (QuotientGroup.mk'_surjective K)]
        exact hLbar_idx
      · intro g hg
        exact hLbar_supp (QuotientGroup.mk' K g) hg
    · push Not at hker
      have hfaith : Function.Injective ρ := (MonoidHom.ker_eq_bot_iff ρ).mp hker
      have hnonab : ¬ IsMulCommutative P := by
        intro hcomm
        have h1 : d ≤ maxCharDeg P := le_maxCharDeg_of_isIrr ρ hirr
        rw [maxCharDeg_eq_one_of_comm] at h1
        omega
      let Z := Subgroup.center P
      have hZ_ne_top : Z ≠ ⊤ := by
        intro htop; apply hnonab; refine ⟨⟨fun x y => ?_⟩⟩
        exact (Subgroup.mem_center_iff.mp (htop.symm ▸ trivial : x ∈ Z) y).symm
      have hQ_p : IsPGroup p (P ⧸ Z) := hP.to_quotient Z
      have : Group.IsNilpotent (P ⧸ Z) := hQ_p.isNilpotent
      have hQ_nt : (⊤ : Subgroup (P ⧸ Z)) ≠ ⊥ := by
        intro htop; apply hZ_ne_top; rw [eq_top_iff]; intro g _
        have h1 : QuotientGroup.mk' Z g ∈ (⊤ : Subgroup (P ⧸ Z)) := trivial
        rw [htop, Subgroup.mem_bot] at h1
        exact (QuotientGroup.eq_one_iff g).mp h1
      have hZ2_ne : Subgroup.center (P ⧸ Z) ≠ ⊥ := by
        have := Group.IsNilpotent.inf_center_ne_bot_of_normal (H := (⊤ : Subgroup (P ⧸ Z))) hQ_nt
        simpa using this
      obtain ⟨⟨zbar, hz_cent⟩, hz_ne1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hZ2_ne
      have hz_ne1' : zbar ≠ 1 := fun h => hz_ne1 (Subtype.ext h)
      let Abar : Subgroup (P ⧸ Z) := Subgroup.zpowers zbar
      have hAbar_norm : Abar.Normal := ⟨fun x hx g => by
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        have hcomm : g * zbar = zbar * g := Subgroup.mem_center_iff.mp hz_cent g
        have hk : g * zbar ^ k = zbar ^ k * g := (Commute.zpow_right hcomm k).eq
        change g * zbar ^ k * g⁻¹ ∈ Abar
        rw [hk]; group; exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩
      let A : Subgroup P := Abar.comap (QuotientGroup.mk' Z)
      have : A.Normal := Subgroup.Normal.comap hAbar_norm (QuotientGroup.mk' Z)
      obtain ⟨a, ha_mk⟩ := QuotientGroup.mk'_surjective Z zbar
      have ha_mem : a ∈ A := by
        change QuotientGroup.mk' Z a ∈ Abar
        rw [ha_mk]; exact Subgroup.mem_zpowers zbar
      have ha_not_Z : a ∉ Z := fun h => hz_ne1' (ha_mk ▸ (QuotientGroup.eq_one_iff a).mpr h)
      have hA_comm : IsMulCommutative A := by
        refine ⟨⟨fun x y => ?_⟩⟩
        apply Subtype.ext
        obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp x.2
        obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp y.2
        have hx_z : (a ^ k₁)⁻¹ * x.1 ∈ Z := by
          rw [← QuotientGroup.eq_one_iff]
          change QuotientGroup.mk' Z ((a ^ k₁)⁻¹ * x.1) = 1
          rw [map_mul, map_inv, map_zpow, ha_mk, hk₁, inv_mul_cancel]
        have hy_z : (a ^ k₂)⁻¹ * y.1 ∈ Z := by
          rw [← QuotientGroup.eq_one_iff]
          change QuotientGroup.mk' Z ((a ^ k₂)⁻¹ * y.1) = 1
          rw [map_mul, map_inv, map_zpow, ha_mk, hk₂, inv_mul_cancel]
        set z₁ := (a ^ k₁)⁻¹ * x.1
        set z₂ := (a ^ k₂)⁻¹ * y.1
        have hx_eq : x.1 = a ^ k₁ * z₁ := by change x.1 = a ^ k₁ * ((a ^ k₁)⁻¹ * x.1); group
        have hy_eq : y.1 = a ^ k₂ * z₂ := by change y.1 = a ^ k₂ * ((a ^ k₂)⁻¹ * y.1); group
        have hc1 : ∀ g : P, z₁ * g = g * z₁ := fun g => (Subgroup.mem_center_iff.mp hx_z g).symm
        have hc2 : ∀ g : P, z₂ * g = g * z₂ := fun g => (Subgroup.mem_center_iff.mp hy_z g).symm
        have hka : a ^ k₁ * a ^ k₂ = a ^ k₂ * a ^ k₁ := (Commute.zpow_zpow_self a k₁ k₂).eq
        change x.1 * y.1 = y.1 * x.1
        rw [hx_eq, hy_eq]
        calc (a ^ k₁ * z₁) * (a ^ k₂ * z₂) = a ^ k₁ * (z₁ * a ^ k₂) * z₂ := by group
          _ = (a ^ k₁ * a ^ k₂) * (z₁ * z₂) := by rw [hc1]; group
          _ = (a ^ k₂ * a ^ k₁) * (z₂ * z₁) := by rw [hka, hc1]
          _ = a ^ k₂ * (a ^ k₁ * z₂) * z₁ := by group
          _ = (a ^ k₂ * z₂) * (a ^ k₁ * z₁) := by rw [← hc2]; group
      -- Pick a 1-dim A-subrep of ρ to get a common eigenvector u₀ ≠ 0 and linear character lam : A →* ℂˣ!
      have hnt : Nontrivial (Fin d → ℂ) := nontrivial_of_isIrreducible hirr
      obtain ⟨U, hUirr⟩ := exists_irr_subrep_of_nontrivial (ρ.comp A.subtype) hnt
      have hU1 : Module.finrank ℂ U.toSubmodule = 1 :=
        Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (ρ := U.toRepresentation)
      let b := Module.finBasisOfFinrankEq ℂ U.toSubmodule hU1
      let u₀ : Fin d → ℂ := (b 0).1
      have hu₀_ne : u₀ ≠ 0 := fun h => b.ne_zero 0 (Subtype.ext h)
      have heig : ∀ x : A, ∃ c : ℂ, ρ x.1 u₀ = c • u₀ := fun x => by
        refine ⟨b.repr (U.toRepresentation x (b 0)) 0, ?_⟩
        have hsum := b.sum_repr (U.toRepresentation x (b 0))
        rw [Fin.sum_univ_one] at hsum
        exact (congr_arg Subtype.val hsum).symm
      choose c_lam hc_lam using heig
      have hc_mul : ∀ x y : A, c_lam (x * y) = c_lam x * c_lam y := fun x y => by
        have h1 : c_lam (x * y) • u₀ = (c_lam x * c_lam y) • u₀ := by
          calc c_lam (x * y) • u₀ = ρ (x * y).1 u₀ := (hc_lam (x * y)).symm
            _ = ρ x.1 (ρ y.1 u₀) := by rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply]
            _ = ρ x.1 (c_lam y • u₀) := by rw [hc_lam y]
            _ = c_lam y • (c_lam x • u₀) := by rw [map_smul, hc_lam x]
            _ = (c_lam x * c_lam y) • u₀ := by rw [smul_smul, mul_comm]
        exact smul_left_injective ℂ hu₀_ne h1
      have hc_one : c_lam 1 = 1 := by
        have h1 : c_lam 1 • u₀ = (1 : ℂ) • u₀ := by rw [← hc_lam 1]; simp
        exact smul_left_injective ℂ hu₀_ne h1
      let lam : A →* ℂˣ :=
        { toFun := fun x =>
            { val := c_lam x
              inv := c_lam x⁻¹
              val_inv := by rw [← hc_mul, mul_inv_cancel, hc_one]
              inv_val := by rw [← hc_mul, inv_mul_cancel, hc_one] }
          map_one' := by ext; exact hc_one
          map_mul' := fun x y => by ext; exact hc_mul x y }
      have ⟨hT_scalar, hsupp⟩ := clifford_linear_eigenspace_supp A lam ρ hirr u₀ hu₀_ne hc_lam
      set T := inertiaSubgroup A lam
      have hT_ne_top : T ≠ ⊤ := by
        intro hT_top
        apply ha_not_Z
        rw [Subgroup.mem_center_iff]
        intro g
        apply hfaith
        rw [map_mul, map_mul, hT_scalar hT_top ⟨a, ha_mem⟩]
        apply LinearMap.ext; intro v
        simp [Module.End.mul_apply]
      obtain ⟨L, hL_coatom, hTL⟩ := exists_le_coatom_of_finite T hT_ne_top
      obtain ⟨hL_norm, hL_prime⟩ := isCoatom_normal_and_prime_index hL_coatom
      have hL_idx : L.index = p := by
        obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p)).mp hP
        have hdvd : L.index ∣ p ^ k := hk ▸ Subgroup.index_dvd_card L
        exact (Nat.prime_dvd_prime_iff_eq hL_prime hp).mp (hL_prime.dvd_of_dvd_pow hdvd)
      refine ⟨L, hL_norm, hL_idx, fun g hg => ?_⟩
      obtain ⟨q, hmem⟩ := hsupp g hg
      have h1 : q.out⁻¹ * g * q.out ∈ L := hTL hmem
      have h2 := hL_norm.conj_mem _ h1 q.out
      simpa [mul_assoc] using h2

/-- Lemma 3.5 (Nonabelian prime bound):
if `P ◁ H` is a normal nonabelian `p`-subgroup with `|H : P| ≤ B` and `m(H) ≤ m`,
then `p ≤ max(2 B, 2 B m)`. -/
theorem lem_3_5_prime_bound_proved (p : ℕ) [hpFact : Fact p.Prime] (H : Type) [Group H] [Finite H]
    (P : Subgroup H) [P.Normal] (hP : IsPGroup p P) (hnonab : ¬ IsMulCommutative P)
    (B m : ℕ) (hB : P.index ≤ B) (hm : maxCharZeros H ≤ m) :
    p ≤ max (2 * B) (2 * B * m) := by
  classical
  have hp : p.Prime := hpFact.out
  have hB_pos : 0 < B := lt_of_lt_of_le (subgroup_index_pos P) hB
  by_contra hnot
  rw [not_le, max_lt_iff] at hnot
  obtain ⟨hp_gt_2B, hp_gt_2Bm⟩ := hnot
  -- Pick nonlinear irreducible ρ of P, and index-p normal subgroup L ◁ P containing charSupp ρ!
  obtain ⟨d, ρ, hirr, hd2⟩ := exists_nonlinear_isIrr_of_not_comm hnonab
  obtain ⟨L, hL_norm, hL_idx, hL_supp⟩ :=
    exists_index_p_normal_supp_le (Nat.card P) P le_rfl hP d ρ hirr hd2
  have : L.Normal := hL_norm
  -- Pick σ ∈ Irr(H) lying over ρ!
  obtain ⟨dH, σ, hσ_irr, f_int, hf_ne⟩ := exists_irr_lying_over P ρ hirr
  have hcliff := clifford_supp_subset P ρ hirr σ hσ_irr f_int hf_ne
  -- Define conjugate subgroups L_q := conj q.out L ≤ P for q : H ⧸ P
  let L_q (q : H ⧸ P) : Subgroup P :=
    L.map
      { toFun := fun x => ⟨q.out * x.1 * q.out⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 q.out⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by
          ext; change q.out * (x.1 * y.1) * q.out⁻¹ = (q.out * x.1 * q.out⁻¹) * (q.out * y.1 * q.out⁻¹); group }
  have hL_q_norm : ∀ q : H ⧸ P, (L_q q).Normal := fun q => by
    refine ⟨fun x hx y => ?_⟩
    obtain ⟨z, hzL, rfl⟩ := hx
    let y' : P := ⟨q.out⁻¹ * y.1 * q.out, by
      have := Subgroup.Normal.conj_mem inferInstance y.1 y.2 q.out⁻¹
      rwa [inv_inv] at this⟩
    refine ⟨y' * z * y'⁻¹, hL_norm.conj_mem z hzL y', ?_⟩
    ext; change q.out * (q.out⁻¹ * y.1 * q.out * z.1 * (q.out⁻¹ * y.1 * q.out)⁻¹) * q.out⁻¹ =
      y.1 * (q.out * z.1 * q.out⁻¹) * y.1⁻¹
    group
  have hL_q_card : ∀ q : H ⧸ P, Nat.card (L_q q) = Nat.card L := fun q => by
    let e_q : L ≃ L_q q :=
      { toFun := fun x => ⟨⟨q.out * x.1.1 * q.out⁻¹,
            Subgroup.Normal.conj_mem inferInstance x.1.1 x.1.2 q.out⟩, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨⟨q.out⁻¹ * y.1.1 * q.out, by
            simpa using Subgroup.Normal.conj_mem inferInstance y.1.1 y.1.2 q.out⁻¹⟩, by
            obtain ⟨z, hz, hyz⟩ := y.2
            have hz_eq : (⟨q.out⁻¹ * y.1.1 * q.out, by
                simpa using Subgroup.Normal.conj_mem inferInstance y.1.1 y.1.2 q.out⁻¹⟩ : P) = z := by
              ext; change q.out⁻¹ * y.1.1 * q.out = z.1
              have hyz' : q.out * z.1 * q.out⁻¹ = y.1.1 := congr_arg Subtype.val hyz
              rw [← hyz']; group
            rwa [hz_eq]⟩
        left_inv := fun x => by ext; change q.out⁻¹ * (q.out * x.1.1 * q.out⁻¹) * q.out = x.1.1; group
        right_inv := fun y => by ext; change q.out * (q.out⁻¹ * y.1.1 * q.out) * q.out⁻¹ = y.1.1; group }
    exact (Nat.card_congr e_q).symm
  -- Every x : P with σ.character x.1 ≠ 0 lies in L_q q for some q : H ⧸ P!
  have hsupp_in_union : ∀ x : P, σ.character x.1 ≠ 0 → ∃ q : H ⧸ P, x ∈ L_q q := by
    intro x hx
    obtain ⟨q, hne⟩ := hcliff x hx
    refine ⟨q, ⟨q.out⁻¹ * x.1 * q.out, by simpa using Subgroup.Normal.conj_mem inferInstance x.1 x.2 q.out⁻¹⟩,
      hL_supp _ hne, ?_⟩
    ext; change q.out * (q.out⁻¹ * x.1 * q.out) * q.out⁻¹ = x.1; group
  -- Claim: Every nontrivial coset c ∈ P ⧸ L (c ≠ 1) contains an element x ∈ P with σ.character x.1 = 0!
  have hex_zero_coset : ∀ c : P ⧸ L, c ≠ 1 → ∃ x : P, QuotientGroup.mk' L x = c ∧ σ.character x.1 = 0 := by
    intro c hc1
    obtain ⟨g0, rfl⟩ := QuotientGroup.mk'_surjective L c
    let : Fintype P := Fintype.ofFinite P
    let : Fintype (H ⧸ P) := Fintype.ofFinite (H ⧸ P)
    let coset : Finset P := Finset.univ.filter (fun x : P => QuotientGroup.mk' L x = QuotientGroup.mk' L g0)
    have hcoset_card : coset.card = Nat.card L := by
      let f : L → P := fun l => g0 * l.1
      have hf_inj : Function.Injective f := fun l₁ l₂ h => Subtype.ext (mul_left_cancel h)
      have hcard_L : Nat.card L = (Finset.univ.image f).card := by
        rw [Nat.card_eq_fintype_card, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
      rw [hcard_L]
      congr 1; ext x
      simp only [coset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        have hmem : g0⁻¹ * x ∈ L := by
          rw [← QuotientGroup.eq_one_iff]
          change QuotientGroup.mk' L (g0⁻¹ * x) = 1
          rw [map_mul, map_inv, hx, inv_mul_cancel]
        exact ⟨⟨g0⁻¹ * x, hmem⟩, by change g0 * (g0⁻¹ * x) = x; group⟩
      · rintro ⟨l, rfl⟩
        change QuotientGroup.mk' L (g0 * l.1) = QuotientGroup.mk' L g0
        rw [map_mul]
        have hl1 : QuotientGroup.mk' L l.1 = 1 := (QuotientGroup.eq_one_iff l.1).mpr l.2
        rw [hl1, mul_one]
    -- For each q : H ⧸ P, |coset ∩ L_q q| * p ≤ |L|!
    have hq_bound : ∀ q : H ⧸ P, (coset.filter (fun x => x ∈ L_q q)).card * p ≤ Nat.card L := by
      intro q
      by_cases hEq : L_q q = L
      · -- L_q q = L has empty intersection with coset since g0 ∉ L!
        have hempty : coset.filter (fun x => x ∈ L_q q) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx hxL
          rw [hEq] at hxL
          have h1 : QuotientGroup.mk' L x = QuotientGroup.mk' L g0 := (Finset.mem_filter.mp hx).2
          have hx1 : QuotientGroup.mk' L x = 1 := (QuotientGroup.eq_one_iff x).mpr hxL
          rw [hx1] at h1
          exact hc1 h1.symm
        simp [hempty]
      · -- L_q q ≠ L: both are normal of index p in P, so |L_q q ⊓ L| * p = |L|!
        have : (L_q q).Normal := hL_q_norm q
        have hsup_top : L_q q ⊔ L = ⊤ := by
          have hnot_le : ¬ L_q q ≤ L := fun hle =>
            hEq (Subgroup.eq_of_le_of_card_ge hle (le_of_eq (hL_q_card q).symm))
          have hne_L : L_q q ⊔ L ≠ L := fun h => hnot_le (le_sup_left.trans (le_of_eq h))
          have hmul : L.relIndex (L_q q ⊔ L) * (L_q q ⊔ L).index = p := by
            rw [← hL_idx]; exact Subgroup.relIndex_mul_index le_sup_right
          have hrel_gt1 : 1 < L.relIndex (L_q q ⊔ L) := by
            by_contra hle1
            have hrel_pos : 0 < L.relIndex (L_q q ⊔ L) := subgroup_index_pos _
            have hrel1 : L.relIndex (L_q q ⊔ L) = 1 := by omega
            have hsub_eq : L.subgroupOf (L_q q ⊔ L) = ⊤ := Subgroup.index_eq_one.mp hrel1
            apply hne_L
            apply le_antisymm _ le_sup_right
            intro x hx
            have : (⟨x, hx⟩ : (L_q q ⊔ L : Subgroup P)) ∈ L.subgroupOf (L_q q ⊔ L) := hsub_eq.symm ▸ trivial
            exact this
          have hidx1 : (L_q q ⊔ L).index = 1 := by
            have hdvd : L.relIndex (L_q q ⊔ L) ∣ p := ⟨(L_q q ⊔ L).index, hmul.symm⟩
            rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
            · omega
            · rw [hp_eq] at hmul; have := hp.pos; nlinarith
          exact Subgroup.index_eq_one.mp hidx1
        have hinf_card : Nat.card (L_q q ⊓ L : Subgroup P) * p = Nat.card L := by
          have h1 := card_sup_mul_card_inf (L_q q) L
          rw [hsup_top, Subgroup.card_top, hL_q_card q] at h1
          have h2 : Nat.card L * p = Nat.card P := by rw [← hL_idx]; exact Subgroup.card_mul_index L
          have hLpos : 0 < Nat.card L := Nat.card_pos
          nlinarith
        -- coset ∩ L_q q is either empty or translates injectively into L_q q ⊓ L!
        by_cases hne : (coset.filter (fun x => x ∈ L_q q)).Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          have hx0_c : QuotientGroup.mk' L x0 = QuotientGroup.mk' L g0 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hx0).1).2
          have hx0_L : x0 ∈ L_q q := (Finset.mem_filter.mp hx0).2
          let g_inj : {x // x ∈ coset.filter (fun x => x ∈ L_q q)} → (L_q q ⊓ L : Subgroup P) :=
            fun ⟨x, hx⟩ => ⟨x0⁻¹ * x, ⟨(L_q q).mul_mem ((L_q q).inv_mem hx0_L) (Finset.mem_filter.mp hx).2, by
              change x0⁻¹ * x ∈ L
              rw [← QuotientGroup.eq_one_iff]
              change QuotientGroup.mk' L (x0⁻¹ * x) = 1
              rw [map_mul, map_inv, hx0_c, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, inv_mul_cancel]⟩⟩
          have hg_inj : Function.Injective g_inj := fun ⟨x₁, _⟩ ⟨x₂, _⟩ h =>
            Subtype.ext (mul_left_cancel (congr_arg Subtype.val h))
          have hle := Nat.card_le_card_of_injective g_inj hg_inj
          have hcard_le : (coset.filter (fun x => x ∈ L_q q)).card ≤ Nat.card (L_q q ⊓ L : Subgroup P) := by
            rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
            exact hle
          rw [← hinf_card]
          exact Nat.mul_le_mul_right p hcard_le
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    -- Sum over q : H ⧸ P: |⋃_q (coset ∩ L_q q)| * p ≤ |H : P| * |L| ≤ B * |L| < p * |L| = |coset| * p!
    have hunion_lt : (Finset.univ.biUnion (fun q : H ⧸ P => coset.filter (fun x => x ∈ L_q q))).card < coset.card := by
      have h1 : (Finset.univ.biUnion (fun q : H ⧸ P => coset.filter (fun x => x ∈ L_q q))).card * p ≤
          B * Nat.card L := by
        calc (Finset.univ.biUnion (fun q : H ⧸ P => coset.filter (fun x => x ∈ L_q q))).card * p
            ≤ (∑ q : H ⧸ P, (coset.filter (fun x => x ∈ L_q q)).card) * p :=
              Nat.mul_le_mul_right p Finset.card_biUnion_le
          _ = ∑ q : H ⧸ P, (coset.filter (fun x => x ∈ L_q q)).card * p := Finset.sum_mul _ _ _
          _ ≤ ∑ _q : H ⧸ P, Nat.card L := Finset.sum_le_sum fun q _ => hq_bound q
          _ = Fintype.card (H ⧸ P) * Nat.card L := by simp
          _ = P.index * Nat.card L := by rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
          _ ≤ B * Nat.card L := Nat.mul_le_mul_right _ hB
      rw [hcoset_card]
      have hLpos : 0 < Nat.card L := Nat.card_pos
      have hBp : B < p := by omega
      have h2 : B * Nat.card L < Nat.card L * p := by
        rw [mul_comm (Nat.card L) p]; exact Nat.mul_lt_mul_of_pos_right hBp hLpos
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2)
    -- Hence ∃ x ∈ coset not in ⋃_q L_q q, so σ.character x.1 = 0!
    have hex : ∃ x ∈ coset, x ∉ Finset.univ.biUnion (fun q : H ⧸ P => coset.filter (fun y => y ∈ L_q q)) := by
      by_contra hall; push Not at hall
      have hle := Finset.card_le_card (show coset ⊆ Finset.univ.biUnion _ from hall)
      omega
    obtain ⟨x, hx_c, hx_not⟩ := hex
    refine ⟨x, (Finset.mem_filter.mp hx_c).2, ?_⟩
    by_contra hne0
    obtain ⟨q, hxq⟩ := hsupp_in_union x hne0
    exact hx_not (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨hx_c, hxq⟩⟩)
  -- Now count the p - 1 nontrivial cosets via zero H-conjugacy classes of σ!
  -- Each zero H-class K meets at most P.index ≤ B cosets of L (since P ⧸ L is abelian!).
  have : Fintype (P ⧸ L) := Fintype.ofFinite (P ⧸ L)
  have : Fintype (H ⧸ P) := Fintype.ofFinite (H ⧸ P)
  have : Fintype (ConjClasses H) := Fintype.ofFinite _
  let zeroH : Finset (ConjClasses H) :=
    Finset.univ.filter (fun c => ∀ g : H, ConjClasses.mk g = c → σ.character g = 0)
  have hzeroH_card : zeroH.card ≤ m := by
    have h1 : zeroH.card = charZeroClassCount σ.character := by
      unfold charZeroClassCount
      rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
    rw [h1]
    exact le_trans (le_maxCharZeros_of_isIrrChar ⟨dH, σ, hσ_irr, rfl⟩) hm
  -- P ⧸ L is cyclic of prime order p, hence abelian!
  have hPL_card : Fintype.card (P ⧸ L) = p := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hL_idx]
  have : IsCyclic (P ⧸ L) := isCyclic_of_prime_card (p := p) (by rw [← Subgroup.index_eq_card, hL_idx])
  have hPL_comm : IsMulCommutative (P ⧸ L) := inferInstance
  -- For each c ∈ zeroH, the set of cosets in P ⧸ L meeting c has cardinality ≤ B!
  let cosetsOfClass (cl : ConjClasses H) : Finset (P ⧸ L) :=
    Finset.univ.filter (fun c : P ⧸ L => ∃ x : P, QuotientGroup.mk' L x = c ∧ ConjClasses.mk x.1 = cl)
  have hcosets_le : ∀ cl : ConjClasses H, (cosetsOfClass cl).card ≤ B := by
    intro cl
    by_cases hne : (cosetsOfClass cl).Nonempty
    · obtain ⟨c0, hc0⟩ := hne
      obtain ⟨x0, _, hx0_cl⟩ := (Finset.mem_filter.mp hc0).2
      -- Every x : P with ConjClasses.mk x.1 = cl is h * x0 * h⁻¹ = y * (q.out * x0 * q.out⁻¹) * y⁻¹
      -- for some y ∈ P, q : H ⧸ P, whose image in abelian P ⧸ L depends ONLY on q!
      let f_q : (H ⧸ P) → (P ⧸ L) := fun q =>
        QuotientGroup.mk' L ⟨q.out⁻¹ * x0.1 * q.out, by
          have := Subgroup.Normal.conj_mem inferInstance x0.1 x0.2 q.out⁻¹
          rwa [inv_inv] at this⟩
      have hsub : cosetsOfClass cl ⊆ Finset.univ.image f_q := by
        intro c hc
        obtain ⟨x, rfl, hx_cl⟩ := (Finset.mem_filter.mp hc).2
        have hconj : IsConj x0.1 x.1 :=
          ConjClasses.mk_eq_mk_iff_isConj.mp (hx0_cl.trans hx_cl.symm)
        obtain ⟨h, hh⟩ := isConj_iff.mp hconj
        let q : H ⧸ P := QuotientGroup.mk h⁻¹
        have hq_out : (q.out : H ⧸ P) = (h⁻¹ : H ⧸ P) := QuotientGroup.out_eq' q
        have hyP : h * q.out ∈ P := by
          have h1 : q.out⁻¹ * h⁻¹ ∈ P := QuotientGroup.eq.mp hq_out
          have h2 := P.inv_mem h1
          simpa [mul_inv_rev] using h2
        let y : P := ⟨h * q.out, hyP⟩
        let xq : P := ⟨q.out⁻¹ * x0.1 * q.out, by
          have := Subgroup.Normal.conj_mem inferInstance x0.1 x0.2 q.out⁻¹
          rwa [inv_inv] at this⟩
        have hx_eq : x = y * xq * y⁻¹ := by
          ext
          change x.1 = (h * q.out) * (q.out⁻¹ * x0.1 * q.out) * (h * q.out)⁻¹
          rw [← hh]; group
        rw [Finset.mem_image]
        refine ⟨q, Finset.mem_univ q, ?_⟩
        change QuotientGroup.mk' L xq = QuotientGroup.mk' L x
        rw [hx_eq, map_mul, map_mul, map_inv, hPL_comm.is_comm.comm (QuotientGroup.mk' L y)]
        group
      calc (cosetsOfClass cl).card ≤ (Finset.univ.image f_q).card := Finset.card_le_card hsub
        _ ≤ Fintype.card (H ⧸ P) := Finset.card_image_le
        _ = P.index := by rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
        _ ≤ B := hB
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  -- Every nontrivial coset c ≠ 1 lies in cosetsOfClass cl for some cl ∈ zeroH!
  have hnontriv_sub : (Finset.univ.erase (1 : P ⧸ L)) ⊆ zeroH.biUnion cosetsOfClass := by
    intro c hc
    have hc1 : c ≠ 1 := (Finset.mem_erase.mp hc).1
    obtain ⟨x, hx_c, hx_zero⟩ := hex_zero_coset c hc1
    rw [Finset.mem_biUnion]
    refine ⟨ConjClasses.mk x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun g hg => ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx_c, rfl⟩⟩⟩
    obtain ⟨h, hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hg.symm)
    have hchar := σ.char_conj x.1 h
    rw [hh] at hchar
    exact hchar.trans hx_zero
  -- Count: p - 1 ≤ |zeroH| * B ≤ m * B ⇒ contradiction with p > 2 B m and p > 2 B!
  have hcount : p - 1 ≤ B * m := by
    calc p - 1 = (Finset.univ.erase (1 : P ⧸ L)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hPL_card]
      _ ≤ (zeroH.biUnion cosetsOfClass).card := Finset.card_le_card hnontriv_sub
      _ ≤ ∑ cl ∈ zeroH, (cosetsOfClass cl).card := Finset.card_biUnion_le
      _ ≤ ∑ _cl ∈ zeroH, B := Finset.sum_le_sum fun cl _ => hcosets_le cl
      _ = zeroH.card * B := by simp
      _ = B * zeroH.card := mul_comm _ _
      _ ≤ B * m := Nat.mul_le_mul_left B hzeroH_card
  have hp2 : 2 ≤ p := hp.two_le
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp at hcount; omega
  · have : B * m + 1 ≤ 2 * B * m := by nlinarith
    omega

/-! ### Section 4: Nilpotent Sylow Decomposition & Frattini–Coprime–Fitting Engine -/

/-- In any finite nilpotent group `F` and any prime `p`, `O_p(F)` and `O_{p'}(F)` are
complementary normal subgroups (`O_p(F) ⊔ O_{p'}(F) = ⊤` and `O_p(F) ⊓ O_{p'}(F) = ⊥`),
and they commute elementwise. -/
theorem nilpotent_split_p_p' {F : Type*} [Group F] [Finite F] [Group.IsNilpotent F]
    (p : ℕ) [hpFact : Fact p.Prime] :
    maxNormalPSubgroup F p ⊔ maxNormalP'Subgroup F p = ⊤ ∧
    maxNormalPSubgroup F p ⊓ maxNormalP'Subgroup F p = ⊥ ∧
    ∀ a ∈ maxNormalPSubgroup F p, ∀ b ∈ maxNormalP'Subgroup F p, a * b = b * a := by
  have hp : p.Prime := hpFact.out
  set P := maxNormalPSubgroup F p
  set N := maxNormalP'Subgroup F p
  have hP_p : IsPGroup p P := maxNormalPSubgroup_isPGroup p
  have hN_cop : Nat.Coprime (Nat.card N) p := maxNormalP'Subgroup_coprime p
  -- Step 1: P ⊓ N = ⊥ since gcd(|P|, |N|) = 1
  have hinf : P ⊓ N = ⊥ := by
    obtain ⟨a, ha⟩ := (IsPGroup.iff_card (p := p) (G := P)).mp hP_p
    have hcop_PN : Nat.Coprime (Nat.card P) (Nat.card N) := by
      rw [ha]; exact (hN_cop.symm.pow_left a)
    have hd1 : Nat.card (P ⊓ N : Subgroup F) ∣ Nat.card P := Subgroup.card_dvd_of_le inf_le_left
    have hd2 : Nat.card (P ⊓ N : Subgroup F) ∣ Nat.card N := Subgroup.card_dvd_of_le inf_le_right
    have h1 : Nat.card (P ⊓ N : Subgroup F) = 1 :=
      Nat.eq_one_of_dvd_one (hcop_PN.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hsub : Subsingleton (P ⊓ N : Subgroup F) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact congr_arg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : (P ⊓ N : Subgroup F)) 1)
  -- Step 2: P and N commute elementwise since both are normal and P ⊓ N = ⊥!
  have hcomm : ∀ a ∈ P, ∀ b ∈ N, a * b = b * a := fun a ha b hb => by
    have h1 : a * b * a⁻¹ * b⁻¹ ∈ P := by
      have hba : b * a⁻¹ * b⁻¹ ∈ P := Subgroup.Normal.conj_mem inferInstance a⁻¹ (P.inv_mem ha) b
      have : a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) := by group
      rw [this]; exact P.mul_mem ha hba
    have h2 : a * b * a⁻¹ * b⁻¹ ∈ N := by
      have hab : a * b * a⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance b hb a
      exact N.mul_mem hab (N.inv_mem hb)
    have hbot : a * b * a⁻¹ * b⁻¹ ∈ P ⊓ N := ⟨h1, h2⟩
    rw [hinf, Subgroup.mem_bot] at hbot
    calc a * b = (a * b * a⁻¹ * b⁻¹) * b * a := by group
      _ = b * a := by rw [hbot]; group
  -- Step 3: P ⊔ N = ⊤ because every Sylow q-subgroup of nilpotent F is normal,
  -- hence lies in P (if q = p) or in N (if q ≠ p)!
  have hsup : P ⊔ N = ⊤ := by
    -- Show |F| ∣ |P ⊔ N| by checking every prime power q^e ∣ |F|!
    have hdvd : Nat.card F ∣ Nat.card (P ⊔ N : Subgroup F) := by
      rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
      intro q
      by_cases hq : q.Prime
      · have : Fact q.Prime := ⟨hq⟩
        obtain ⟨S⟩ : Nonempty (Sylow q F) := inferInstance
        have hS_norm : S.toSubgroup.Normal :=
          ((Group.isNilpotent_of_finite_tfae (G := F)).out 1 4 rfl rfl).mp inferInstance q inferInstance S
        have hS_le : S.toSubgroup ≤ P ⊔ N := by
          by_cases hqp : q = p
          · subst hqp
            exact (le_maxNormalPSubgroup S.toSubgroup S.isPGroup').trans le_sup_left
          · have hS_cop : Nat.Coprime (Nat.card S.toSubgroup) p := by
              obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := q) (G := S.toSubgroup)).mp S.isPGroup'
              rw [hk]
              exact ((Nat.coprime_primes hq hp).mpr hqp).pow_left k
            exact (le_maxNormalP'Subgroup S.toSubgroup hS_cop).trans le_sup_right
        have hS_card : Nat.card S.toSubgroup = q ^ (Nat.card F).factorization q :=
          S.card_eq_multiplicity
        have hd : Nat.card S.toSubgroup ∣ Nat.card (P ⊔ N : Subgroup F) :=
          Subgroup.card_dvd_of_le hS_le
        rw [hS_card] at hd
        exact (hq.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hd
      · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
    have hle : Nat.card F ≤ Nat.card (P ⊔ N : Subgroup F) := Nat.le_of_dvd Nat.card_pos hdvd
    exact Subgroup.eq_of_le_of_card_ge le_top (by simpa [Subgroup.card_top] using hle)
  exact ⟨hsup, hinf, hcomm⟩

/-- Any finite nilpotent `p'`-group `N` modulo its Frattini subgroup `frattini N` satisfies
`IsCoprimeElemAbelianProd p (N ⧸ frattini N)`. -/
theorem nilpotent_quotient_frattini_coprime_elem_abelian
    {p : ℕ} {N : Type*} [Group N] [Finite N] [Group.IsNilpotent N]
    (hcop : Nat.Coprime (Nat.card N) p) :
    IsCoprimeElemAbelianProd p (N ⧸ frattini N) := by
  have : (frattini N).Normal := inferInstance
  -- Every maximal subgroup K < N of finite nilpotent N is normal of prime index q ∣ |N|!
  have hcoatom_comm : ∀ (K : Subgroup N), IsCoatom K →
      (∀ x y : N, x * y * x⁻¹ * y⁻¹ ∈ K) ∧
      ∀ x : N, x ^ (∏ q ∈ (Nat.card N).primeFactors, q) ∈ K := by
    intro K hK
    obtain ⟨hK_norm, hK_prime⟩ := isCoatom_normal_and_prime_index hK
    have : K.Normal := hK_norm
    have hQ_card : Nat.card (N ⧸ K) = K.index := (Subgroup.index_eq_card K).symm
    have : Fact K.index.Prime := ⟨hK_prime⟩
    have : IsCyclic (N ⧸ K) := isCyclic_of_prime_card (p := K.index) hQ_card
    have hQ_comm : IsMulCommutative (N ⧸ K) := inferInstance
    constructor
    · intro x y
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' K (x * y * x⁻¹ * y⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hQ_comm.is_comm.comm (QuotientGroup.mk' K x)]
      group
    · intro x
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' K (x ^ ∏ q ∈ (Nat.card N).primeFactors, q) = 1
      rw [map_pow]
      have hKdvd : K.index ∣ Nat.card N := Subgroup.index_dvd_card K
      have hKmem : K.index ∈ (Nat.card N).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hK_prime, hKdvd, Nat.card_pos.ne'⟩
      obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun q => q) hKmem
      rw [ht, pow_mul]
      have : Fintype (N ⧸ K) := Fintype.ofFinite (N ⧸ K)
      have hpow : (QuotientGroup.mk' K x) ^ K.index = 1 := by
        rw [← hQ_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      rw [hpow, one_pow]
  -- Since frattini N = ⨅ {K | IsCoatom K}, both properties descend to frattini N!
  have hcomm_in_Φ : ∀ x y : N, x * y * x⁻¹ * y⁻¹ ∈ frattini N := fun x y => by
    change x * y * x⁻¹ * y⁻¹ ∈ ⨅ K : Subgroup N, ⨅ (_ : IsCoatom K), K
    rw [Subgroup.mem_iInf]
    intro K; rw [Subgroup.mem_iInf]
    intro hK; exact (hcoatom_comm K hK).1 x y
  have hpow_in_Φ : ∀ x : N, x ^ (∏ q ∈ (Nat.card N).primeFactors, q) ∈ frattini N := fun x => by
    change x ^ _ ∈ ⨅ K : Subgroup N, ⨅ (_ : IsCoatom K), K
    rw [Subgroup.mem_iInf]
    intro K; rw [Subgroup.mem_iInf]
    intro hK; exact (hcoatom_comm K hK).2 x
  refine ⟨?_, ?_, ?_⟩
  · -- Commutativity of N ⧸ frattini N
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini N) a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (frattini N) b
    have h1 : QuotientGroup.mk' (frattini N) (x * y * x⁻¹ * y⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hcomm_in_Φ x y)
    simp only [map_mul, map_inv] at h1
    calc QuotientGroup.mk' (frattini N) x * QuotientGroup.mk' (frattini N) y
        = (QuotientGroup.mk' (frattini N) x * QuotientGroup.mk' (frattini N) y *
            (QuotientGroup.mk' (frattini N) x)⁻¹ * (QuotientGroup.mk' (frattini N) y)⁻¹) *
            QuotientGroup.mk' (frattini N) y * QuotientGroup.mk' (frattini N) x := by group
      _ = QuotientGroup.mk' (frattini N) y * QuotientGroup.mk' (frattini N) x := by rw [h1]; group
  · -- Coprimality of |N ⧸ frattini N| with p
    have hdvd : Nat.card (N ⧸ frattini N) ∣ Nat.card N := by
      rw [← Subgroup.index_eq_card]; exact Subgroup.index_dvd_card (frattini N)
    exact hcop.coprime_dvd_left hdvd
  · -- Squarefree element order (divides squarefree M = ∏ q ∈ primeFactors |N|, q)
    intro v
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini N) v
    set M := ∏ q ∈ (Nat.card N).primeFactors, q
    have hvM : (QuotientGroup.mk' (frattini N) x) ^ M = 1 := by
      rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (hpow_in_Φ x)
    have hdvd : orderOf (QuotientGroup.mk' (frattini N) x) ∣ M :=
      orderOf_dvd_iff_pow_eq_one.mpr hvM
    have hM_sf : Squarefree M := by
      -- Product of distinct primes is squarefree!
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq hqq
      have hq_mem : q ∈ (Nat.card N).primeFactors := by
        have hd : q ∣ M := dvd_trans (dvd_mul_left q q) hqq
        obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff (fun r => r)).mp hd
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hqr_eq : q = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr
        exact hqr_eq ▸ hr
      have hM_eq : M = q * ∏ r ∈ (Nat.card N).primeFactors.erase q, r :=
        (Finset.mul_prod_erase _ (fun r => r) hq_mem).symm
      rw [hM_eq] at hqq
      have hd2 : q ∣ ∏ r ∈ (Nat.card N).primeFactors.erase q, r :=
        (Nat.mul_dvd_mul_iff_left hq.pos).mp hqq
      obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff (fun r => r)).mp hd2
      have hne : r ≠ q := (Finset.mem_erase.mp hr).1
      have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr).symm
    exact hM_sf.squarefree_of_dvd hdvd

/-- Core Frattini–Coprime–Fitting engine:
Given a finite group `G`, a prime `p`, `F = fittingSubgroup G`, and a normal subgroup
`S ◁ G` with `F ≤ S` and `IsPGroup p (S ⧸ F.subgroupOf S)`:
there exists a finite abelian `p'`-group `V` (`IsCoprimeElemAbelianProd p V`) with a
**faithful** action `φ : (S ⧸ F.subgroupOf S) →* MulAut V` such that every linear character
`lam : V →* ℂˣ` lifts to a linear character `θ : F →* ℂˣ` whose inertia subgroup in `S`
is precisely the preimage of `charStabilizer φ lam`! -/
theorem fitting_p_action_on_coprime_frattini
    {G : Type} [Group G] [Finite G] (p : ℕ) [hpFact : Fact p.Prime]
    (S : Subgroup G) [S.Normal] (hFS : fittingSubgroup G ≤ S)
    (hSp : IsPGroup p (S ⧸ (fittingSubgroup G).subgroupOf S)) :
    ∃ (V : Type) (_ : Group V) (_ : Finite V)
      (_ : IsCoprimeElemAbelianProd p V) (φ : (S ⧸ (fittingSubgroup G).subgroupOf S) →* MulAut V),
      Function.Injective φ ∧
      ∀ lam : V →* ℂˣ, ∃ θ : ((fittingSubgroup G).subgroupOf S) →* ℂˣ,
        inertiaSubgroup ((fittingSubgroup G).subgroupOf S) θ =
          (charStabilizer φ lam).comap (QuotientGroup.mk' ((fittingSubgroup G).subgroupOf S)) := by
  have hp : p.Prime := hpFact.out
  set F := fittingSubgroup G
  have : Group.IsNilpotent F := fittingSubgroup_isNilpotent
  let F_S : Subgroup S := F.subgroupOf S
  have : F_S.Normal := Subgroup.Normal.subgroupOf inferInstance S
  -- Split F = P_F × N_F (O_p(F) and O_{p'}(F))
  let P_F : Subgroup F := maxNormalPSubgroup F p
  let N_F : Subgroup F := maxNormalP'Subgroup F p
  obtain ⟨hPN_sup, hPN_inf, hPN_comm⟩ := nilpotent_split_p_p' (F := F) p
  -- N := N_F.map F.subtype ◁ G (characteristic in F ◁ G!)
  let N : Subgroup G := N_F.map F.subtype
  have hN_le_F : N ≤ F := Subgroup.map_subtype_le N_F
  have hN_norm : N.Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    let conjF : MulAut F :=
      { toFun := fun u => ⟨g * u.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⟩
        invFun := fun u => ⟨g⁻¹ * u.1 * g, by
          have := Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⁻¹
          rwa [inv_inv] at this⟩
        left_inv := fun u => by ext; simp [mul_assoc]
        right_inv := fun u => by ext; simp [mul_assoc]
        map_mul' := fun u v => by ext; simp [mul_assoc] }
    have hmap_cop : Nat.Coprime (Nat.card (N_F.map conjF.toMonoidHom)) p := by
      have heq : Nat.card (N_F.map conjF.toMonoidHom) = Nat.card N_F :=
        Nat.card_congr (Subgroup.equivMapOfInjective N_F conjF.toMonoidHom conjF.injective).symm
      rw [heq]; exact maxNormalP'Subgroup_coprime p
    have hmap_norm : (N_F.map conjF.toMonoidHom).Normal :=
      Subgroup.Normal.map inferInstance conjF.toMonoidHom conjF.surjective
    have hle : N_F.map conjF.toMonoidHom ≤ N_F := le_maxNormalP'Subgroup _ hmap_cop
    exact ⟨conjF y, hle ⟨y, hy, rfl⟩, rfl⟩
  have : N.Normal := hN_norm
  have hN_cop : Nat.Coprime (Nat.card N) p := by
    have heq : Nat.card N = Nat.card N_F :=
      Nat.card_congr (Subgroup.equivMapOfInjective N_F F.subtype Subtype.val_injective).symm
    rw [heq]; exact maxNormalP'Subgroup_coprime p
  have : Group.IsNilpotent N := by
    have : Group.IsNilpotent N_F := inferInstance
    let eN : N_F ≃* N := Subgroup.equivMapOfInjective N_F F.subtype Subtype.val_injective
    exact isNilpotent_of_mulEquiv eN
  -- V := N ⧸ frattini N satisfies IsCoprimeElemAbelianProd p V!
  let Φ := frattini N
  have : Φ.Normal := inferInstance
  let V := N ⧸ Φ
  have hV_prop : IsCoprimeElemAbelianProd p V :=
    nilpotent_quotient_frattini_coprime_elem_abelian hN_cop
  -- Every g : G induces a MulAut of N, preserving characteristic Φ = frattini N, hence a MulAut of V!
  let conjN (g : G) : MulAut N :=
    { toFun := fun n => ⟨g * n.1 * g⁻¹, hN_norm.conj_mem n.1 n.2 g⟩
      invFun := fun n => ⟨g⁻¹ * n.1 * g, by
        have := hN_norm.conj_mem n.1 n.2 g⁻¹; rwa [inv_inv] at this⟩
      left_inv := fun n => by ext; simp [mul_assoc]
      right_inv := fun n => by ext; simp [mul_assoc]
      map_mul' := fun n₁ n₂ => by ext; simp [mul_assoc] }
  have hΦ_conj : ∀ (g : G) (n : N), n ∈ Φ → conjN g n ∈ Φ := fun g n hn => by
    have hchar : Φ.Characteristic := frattini_characteristic
    have hfix : Φ.comap (conjN g)⁻¹.toMonoidHom = Φ := Subgroup.Characteristic.fixed hchar (conjN g)⁻¹
    have hmem : conjN g n ∈ Φ.comap (conjN g)⁻¹.toMonoidHom := by
      change (conjN g)⁻¹ (conjN g n) ∈ Φ
      simpa using hn
    rwa [hfix] at hmem
  let conjV (g : G) : MulAut V :=
    { toFun := QuotientGroup.map Φ Φ (conjN g).toMonoidHom (fun n hn => hΦ_conj g n hn)
      invFun := QuotientGroup.map Φ Φ (conjN g⁻¹).toMonoidHom (fun n hn => hΦ_conj g⁻¹ n hn)
      left_inv := fun v => by
        obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective Φ v
        change QuotientGroup.mk' Φ (conjN g⁻¹ (conjN g n)) = QuotientGroup.mk' Φ n
        congr 1; ext; simp only [conjN, MulEquiv.coe_mk, Equiv.coe_fn_mk]; group
      right_inv := fun v => by
        obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective Φ v
        change QuotientGroup.mk' Φ (conjN g (conjN g⁻¹ n)) = QuotientGroup.mk' Φ n
        congr 1; ext; simp only [conjN, MulEquiv.coe_mk, Equiv.coe_fn_mk]; group
      map_mul' := fun v₁ v₂ => map_mul _ v₁ v₂ }
  let φ_S : S →* MulAut V :=
    { toFun := fun s => conjV s.1
      map_one' := by
        ext v; obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective Φ v
        change QuotientGroup.mk' Φ (conjN 1 n) = QuotientGroup.mk' Φ n
        congr 1; ext; simp [conjN]
      map_mul' := fun s₁ s₂ => by
        ext v; obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective Φ v
        change QuotientGroup.mk' Φ (conjN (s₁.1 * s₂.1) n) =
          QuotientGroup.mk' Φ (conjN s₁.1 (conjN s₂.1 n))
        congr 1; ext; simp only [conjN, MulEquiv.coe_mk, Equiv.coe_fn_mk]; group }
  -- Step A: F_S ≤ φ_S.ker (since F = P_F ⊔ N_F, P_F centralizes N_F, and N ⧸ Φ is abelian!)
  have hF_le_ker : F_S ≤ φ_S.ker := by
    intro s hs
    change conjV s.1 = 1
    ext v
    obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective Φ v
    change QuotientGroup.mk' Φ (conjN s.1 n) = QuotientGroup.mk' Φ n
    -- Write ⟨s.1, hs⟩ = a * b with a ∈ P_F, b ∈ N_F (since P_F ⊔ N_F = ⊤)!
    have hsF : s.1 ∈ F := hs
    have hs_mem : (⟨s.1, hsF⟩ : F) ∈ P_F ⊔ N_F := hPN_sup.symm ▸ trivial
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup_of_normal_right P_F N_F hs_mem
    have hs_eq : s.1 = a.1 * b.1 := (congr_arg Subtype.val hab).symm
    obtain ⟨n_F, hn_F, hn_eq⟩ := n.2
    -- a commutes with n_F (since a ∈ P_F, n_F ∈ N_F)!
    have ha_comm : a.1 * n.1 = n.1 * a.1 := by
      rw [← hn_eq]; exact congr_arg Subtype.val (hPN_comm a ha n_F hn_F)
    -- b ∈ N_F ⇒ ⟨b.1, ...⟩ ∈ N, so conj b on N is trivial in abelian V = N ⧸ Φ!
    let bN : N := ⟨b.1, ⟨b, hb, rfl⟩⟩
    have hconj_eq : conjN s.1 n = bN * n * bN⁻¹ := by
      ext
      change s.1 * n.1 * s.1⁻¹ = b.1 * n.1 * b.1⁻¹
      rw [hs_eq]
      calc (a.1 * b.1) * n.1 * (a.1 * b.1)⁻¹
          = a.1 * (b.1 * n.1 * b.1⁻¹) * a.1⁻¹ := by group
        _ = b.1 * n.1 * b.1⁻¹ := by
            have hab_n : a.1 * (b.1 * n.1 * b.1⁻¹) = (b.1 * n.1 * b.1⁻¹) * a.1 := by
              have hbn : b * n_F * b⁻¹ ∈ N_F := Subgroup.Normal.conj_mem inferInstance n_F hn_F b
              have h1 := congr_arg Subtype.val (hPN_comm a ha (b * n_F * b⁻¹) hbn)
              have hn_eq' : n_F.1 = n.1 := hn_eq
              simpa [hn_eq'] using h1
            rw [hab_n]; group
    rw [hconj_eq, map_mul, map_mul, map_inv, hV_prop.1.is_comm.comm (QuotientGroup.mk' Φ bN)]
    group
  -- Step B: φ_S.ker ≤ F_S (Frattini argument ⇒ C := φ_S.ker.map S.subtype ◁ G is NILPOTENT ⇒ C ≤ F!)
  have hker_le_F : φ_S.ker ≤ F_S := by
    let C : Subgroup G := φ_S.ker.map S.subtype
    have hC_le_S : C ≤ S := Subgroup.map_subtype_le φ_S.ker
    have hF_le_C : F ≤ C := fun x hx => ⟨⟨x, hFS hx⟩, hF_le_ker hx, rfl⟩
    have hN_le_C : N ≤ C := hN_le_F.trans hF_le_C
    -- C is normal in G!
    have hC_norm : C.Normal := by
      refine ⟨fun x hx g => ?_⟩
      obtain ⟨s, hs_ker, rfl⟩ := hx
      refine ⟨⟨g * s.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance s.1 s.2 g⟩, ?_, rfl⟩
      -- g * s * g⁻¹ fixes V since s fixes V and conjV g is an automorphism!
      change conjV (g * s.1 * g⁻¹) = 1
      ext v
      have h1 : conjV (g * s.1 * g⁻¹) = conjV g * conjV s.1 * conjV g⁻¹ := by
        ext u; obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective Φ u
        change QuotientGroup.mk' Φ (conjN (g * s.1 * g⁻¹) n) =
          QuotientGroup.mk' Φ (conjN g (conjN s.1 (conjN g⁻¹ n)))
        congr 1; ext; simp only [conjN, MulEquiv.coe_mk, Equiv.coe_fn_mk]; group
      have hs1 : conjV s.1 = 1 := hs_ker
      rw [h1, hs1, mul_one]
      have hinv : conjV g * conjV g⁻¹ = 1 := by
        ext u; obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective Φ u
        change QuotientGroup.mk' Φ (conjN g (conjN g⁻¹ n)) = QuotientGroup.mk' Φ n
        congr 1; ext; simp only [conjN, MulEquiv.coe_mk, Equiv.coe_fn_mk]; group
      rw [hinv]
    -- Prove C is NILPOTENT!
    -- Step B1: C ⧸ N_C is a p-group (extension of F/N ≅ P_F by C/F ≤ S/F, both p-groups!)
    let N_C : Subgroup C := N.subgroupOf C
    have : N_C.Normal := Subgroup.Normal.subgroupOf hN_norm C
    have hN_C_cop : Nat.Coprime (Nat.card N_C) p := by
      have heq : Nat.card N_C = Nat.card N :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hN_le_C x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq]; exact hN_cop
    have hCN_p : IsPGroup p (C ⧸ N_C) := by
      -- |C ⧸ N_C| = |C : F| * |F : N| = |C : F| * |P_F|, a product of two p-powers!
      have hCF_p : IsPGroup p (C ⧸ F.subgroupOf C) := by
        have : (F.subgroupOf C).Normal := Subgroup.Normal.subgroupOf inferInstance C
        let f_CF : (C ⧸ F.subgroupOf C) →* (S ⧸ F_S) :=
          QuotientGroup.lift (F.subgroupOf C)
            ((QuotientGroup.mk' F_S).comp (Subgroup.inclusion hC_le_S))
            (fun c hc => (QuotientGroup.eq_one_iff _).mpr hc)
        have hf_inj : Function.Injective f_CF := by
          rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          intro q hq
          obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective _ q
          exact (QuotientGroup.eq_one_iff c).mpr ((QuotientGroup.eq_one_iff (Subgroup.inclusion hC_le_S c)).mp hq)
        exact IsPGroup.of_injective hSp f_CF hf_inj
      have hFN_p : IsPGroup p (F ⧸ N_F) := by
        -- F ⧸ N_F ≃* P_F since P_F ⊔ N_F = ⊤ and P_F ⊓ N_F = ⊥!
        let f_PN : P_F →* (F ⧸ N_F) := (QuotientGroup.mk' N_F).comp P_F.subtype
        have hf_surj : Function.Surjective f_PN := by
          intro q; obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N_F q
          have hx : x ∈ P_F ⊔ N_F := hPN_sup.symm ▸ trivial
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_right P_F N_F hx
          refine ⟨⟨a, ha⟩, ?_⟩
          change QuotientGroup.mk' N_F a = QuotientGroup.mk' N_F (a * b)
          have hb1 : QuotientGroup.mk' N_F b = 1 := (QuotientGroup.eq_one_iff b).mpr hb
          rw [map_mul, hb1, mul_one]
        exact (maxNormalPSubgroup_isPGroup p).of_surjective f_PN hf_surj
      obtain ⟨k₁, hk₁⟩ := (IsPGroup.iff_card (p := p)).mp hCF_p
      obtain ⟨k₂, hk₂⟩ := (IsPGroup.iff_card (p := p)).mp hFN_p
      rw [IsPGroup.iff_card]
      refine ⟨k₁ + k₂, ?_⟩
      rw [pow_add, ← hk₁, ← hk₂]
      -- |C ⧸ N_C| = |C : F| * |F : N|
      have : (F.subgroupOf C).Normal := Subgroup.Normal.subgroupOf inferInstance C
      have h1 : Nat.card (C ⧸ N_C) = N_C.index := (Subgroup.index_eq_card N_C).symm
      have h2 : Nat.card (C ⧸ F.subgroupOf C) = (F.subgroupOf C).index := (Subgroup.index_eq_card _).symm
      have h3 : Nat.card (F ⧸ N_F) = N_F.index := (Subgroup.index_eq_card N_F).symm
      have hNF_eq : N_C.relIndex (F.subgroupOf C) = N_F.index := by
        -- Both equal Nat.card F / Nat.card N!
        have ha : Nat.card N * N_F.index = Nat.card F := by
          have := Subgroup.card_mul_index N_F
          have hcardN : Nat.card N = Nat.card N_F :=
            Nat.card_congr (Subgroup.equivMapOfInjective N_F F.subtype Subtype.val_injective).symm
          rwa [← hcardN] at this
        have hb : Nat.card N_C * N_C.relIndex (F.subgroupOf C) = Nat.card (F.subgroupOf C) := by
          have hle : N_C ≤ F.subgroupOf C := fun c hc => hN_le_F hc
          have := Subgroup.card_mul_index (N_C.subgroupOf (F.subgroupOf C))
          have h1' : Nat.card (N_C.subgroupOf (F.subgroupOf C)) = Nat.card N_C :=
            Nat.card_congr
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rwa [h1'] at this
        have hc : Nat.card (F.subgroupOf C) = Nat.card F :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun x => ⟨⟨x.1, hF_le_C x.2⟩, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hd : Nat.card N_C = Nat.card N :=
          Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun x => ⟨⟨x.1, hN_le_C x.2⟩, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hc, hd] at hb
        have hNpos : 0 < Nat.card N := Nat.card_pos
        nlinarith
      rw [h1, h2, h3, ← hNF_eq, mul_comm]
      exact (Subgroup.relIndex_mul_index (show N_C ≤ F.subgroupOf C from fun c hc => hN_le_F hc)).symm
    -- Step B2: Pick a Sylow p-subgroup P_C of C; since |N_C| is p' and |C/N_C| is a p-power,
    -- P_C ⊔ N_C = ⊤ and P_C ⊓ N_C = ⊥!
    obtain ⟨P_C⟩ : Nonempty (Sylow p C) := inferInstance
    have hPC_inf : P_C.toSubgroup ⊓ N_C = ⊥ := by
      obtain ⟨a, ha⟩ := (IsPGroup.iff_card (p := p)).mp P_C.isPGroup'
      have hcop_PN : Nat.Coprime (Nat.card P_C.toSubgroup) (Nat.card N_C) :=
        ha ▸ hN_C_cop.symm.pow_left a
      have hd1 := Subgroup.card_dvd_of_le (inf_le_left : P_C.toSubgroup ⊓ N_C ≤ P_C.toSubgroup)
      have hd2 := Subgroup.card_dvd_of_le (inf_le_right : P_C.toSubgroup ⊓ N_C ≤ N_C)
      have h1 : Nat.card (P_C.toSubgroup ⊓ N_C : Subgroup C) = 1 :=
        Nat.eq_one_of_dvd_one (hcop_PN.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
      rw [Subgroup.eq_bot_iff_forall]; intro x hx
      have hsub := (Nat.card_eq_one_iff_unique.mp h1).1
      exact congr_arg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : (P_C.toSubgroup ⊓ N_C : Subgroup C)) 1)
    have hPC_sup : P_C.toSubgroup ⊔ N_C = ⊤ := by
      have hcard_PC : Nat.card P_C.toSubgroup = Nat.card (C ⧸ N_C) := by
        obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p)).mp hCN_p
        have hC_card : Nat.card C = Nat.card N_C * p ^ k := by
          rw [← hk, ← Subgroup.index_eq_card]; exact (Subgroup.card_mul_index N_C).symm
        rw [hk, P_C.card_eq_multiplicity, hC_card, Nat.factorization_mul Nat.card_pos.ne' (pow_pos hp.pos k).ne',
          Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
        have h0 : (Nat.card N_C).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun hd => hp.ne_one (Nat.eq_one_of_dvd_one (hN_C_cop.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)))
        rw [h0, zero_add]
      have hsup_card := card_sup_mul_card_inf P_C.toSubgroup N_C
      rw [hPC_inf, Subgroup.card_bot, mul_one, hcard_PC, ← Subgroup.index_eq_card,
        mul_comm, Subgroup.card_mul_index N_C] at hsup_card
      exact Subgroup.eq_of_le_of_card_ge le_top (by simpa [Subgroup.card_top] using hsup_card.ge)
    -- Step B3: Let Φ_C ≤ N_C be frattini N inside C. Notice Φ_C ◁ C, and N_C / Φ_C is CENTRAL in C / Φ_C!
    let eNC : N ≃* N_C :=
      { toFun := fun n => ⟨⟨n.1, hN_le_C n.2⟩, n.2⟩
        invFun := fun n => ⟨n.1.1, n.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    let Φ_NC : Subgroup N_C := Φ.map eNC.toMonoidHom
    let Φ_C : Subgroup C := Φ_NC.map N_C.subtype
    have hΦ_C_le : Φ_C ≤ N_C := Subgroup.map_subtype_le Φ_NC
    have hΦ_C_norm : Φ_C.Normal := by
      refine ⟨fun x hx c => ?_⟩
      obtain ⟨_, ⟨n, hnΦ, rfl⟩, rfl⟩ := hx
      refine ⟨eNC (conjN c.1 n), ⟨conjN c.1 n, hΦ_conj c.1 n hnΦ, rfl⟩, ?_⟩
      ext; rfl
    have : Φ_C.Normal := hΦ_C_norm
    -- Show P_C ⊔ Φ_C is NORMAL in C (because C ⧸ Φ_C is nilpotent: N_C/Φ_C is central and quotient is p-group)!
    have hPCΦ_norm : (P_C.toSubgroup ⊔ Φ_C).Normal := by
      -- For every n ∈ N_C and g ∈ P_C, g * n * g⁻¹ * n⁻¹ ∈ Φ_C (since g ∈ C = φ_S.ker)!
      have hcomm_in_ΦC : ∀ (c : C) (n : N_C), c * n.1 * c⁻¹ * n.1⁻¹ ∈ Φ_C := by
        intro c n
        obtain ⟨s, hs_ker, hsc⟩ := c.2
        have h1 : conjV s.1 (QuotientGroup.mk' Φ (eNC.symm n)) = QuotientGroup.mk' Φ (eNC.symm n) :=
          DFunLike.congr_fun hs_ker _
        change QuotientGroup.mk' Φ (conjN s.1 (eNC.symm n)) = QuotientGroup.mk' Φ (eNC.symm n) at h1
        have hmemΦ : conjN s.1 (eNC.symm n) * (eNC.symm n)⁻¹ ∈ Φ := by
          rw [← QuotientGroup.eq_one_iff]
          change QuotientGroup.mk' Φ _ = 1
          rw [map_mul, map_inv, h1, mul_inv_cancel]
        refine ⟨eNC (conjN s.1 (eNC.symm n) * (eNC.symm n)⁻¹), ⟨_, hmemΦ, rfl⟩, ?_⟩
        ext
        have hsc' : s.1 = c.1 := hsc
        change s.1 * n.1.1 * s.1⁻¹ * n.1.1⁻¹ = c.1 * n.1.1 * c.1⁻¹ * n.1.1⁻¹
        rw [hsc']
      -- Since C = P_C ⊔ N_C, it suffices to show P_C and N_C both normalize P_C ⊔ Φ_C!
      refine ⟨fun x hx c => ?_⟩
      have hle : (⊤ : Subgroup C) ≤ Subgroup.normalizer ((P_C.toSubgroup ⊔ Φ_C : Subgroup C) : Set C) := by
        rw [← hPC_sup, sup_le_iff]
        refine ⟨?_, ?_⟩
        · exact le_sup_left.trans Subgroup.le_normalizer
        · intro n hn
          rw [Subgroup.mem_normalizer_iff]
          intro y
          have hconj_mem : ∀ z ∈ P_C.toSubgroup ⊔ Φ_C, n * z * n⁻¹ ∈ P_C.toSubgroup ⊔ Φ_C := by
            intro z hz
            have hsub : P_C.toSubgroup ⊔ Φ_C ≤
                (P_C.toSubgroup ⊔ Φ_C).comap (MulAut.conj n).toMonoidHom := by
              rw [sup_le_iff]
              refine ⟨fun g hg => ?_, fun f hf => ?_⟩
              · change n * g * n⁻¹ ∈ P_C.toSubgroup ⊔ Φ_C
                have hcomm := hcomm_in_ΦC g⁻¹ ⟨n, hn⟩
                have heq : n * g * n⁻¹ = g * (g⁻¹ * n * (g⁻¹)⁻¹ * n⁻¹) := by group
                rw [heq]
                exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hg) (Subgroup.mem_sup_right hcomm)
              · change n * f * n⁻¹ ∈ P_C.toSubgroup ⊔ Φ_C
                exact Subgroup.mem_sup_right (hΦ_C_norm.conj_mem f hf n)
            exact hsub hz
          constructor
          · intro hy; exact hconj_mem y hy
          · intro hy
            have hconj_inv : ∀ z ∈ P_C.toSubgroup ⊔ Φ_C, n⁻¹ * z * n ∈ P_C.toSubgroup ⊔ Φ_C := by
              intro z hz
              have hsub : P_C.toSubgroup ⊔ Φ_C ≤
                  (P_C.toSubgroup ⊔ Φ_C).comap (MulAut.conj n⁻¹).toMonoidHom := by
                rw [sup_le_iff]
                refine ⟨fun g hg => ?_, fun f hf => ?_⟩
                · change n⁻¹ * g * n⁻¹⁻¹ ∈ P_C.toSubgroup ⊔ Φ_C
                  have hcomm := hcomm_in_ΦC g⁻¹ ⟨n⁻¹, N_C.inv_mem hn⟩
                  have heq : n⁻¹ * g * n⁻¹⁻¹ = g * (g⁻¹ * n⁻¹ * (g⁻¹)⁻¹ * (n⁻¹)⁻¹) := by group
                  rw [heq]
                  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hg) (Subgroup.mem_sup_right hcomm)
                · change n⁻¹ * f * n⁻¹⁻¹ ∈ P_C.toSubgroup ⊔ Φ_C
                  exact Subgroup.mem_sup_right (hΦ_C_norm.conj_mem f hf n⁻¹)
              simpa [inv_inv] using hsub hz
            have h2 := hconj_inv (n * y * n⁻¹) hy
            simpa [mul_assoc] using h2
      have hc_norm : c ∈ Subgroup.normalizer ((P_C.toSubgroup ⊔ Φ_C : Subgroup C) : Set C) := hle trivial
      exact (Subgroup.mem_normalizer_iff.mp hc_norm x).mp hx
    -- Step B4: Frattini argument on P_C ∈ Syl_p(P_C ⊔ Φ_C) ◁ C gives C = Φ_C ⊔ N_C(P_C)!
    have hPC_norm : P_C.toSubgroup.Normal := by
      let H := P_C.toSubgroup ⊔ Φ_C
      have : H.Normal := hPCΦ_norm
      -- Frattini argument directly via Sylow.normalizer_sup_eq_top'!
      have hfrat : Subgroup.normalizer (P_C.toSubgroup : Set C) ⊔ H = ⊤ :=
        Sylow.normalizer_sup_eq_top' P_C (le_sup_left : P_C.toSubgroup ≤ H)
      -- Hence N_C(P_C) ⊔ Φ_C = ⊤ (since P_C ≤ N_C(P_C))!
      have hnorm_Φ : Subgroup.normalizer (P_C.toSubgroup : Set C) ⊔ Φ_C = ⊤ := by
        rw [← hfrat]
        change Subgroup.normalizer (P_C.toSubgroup : Set C) ⊔ Φ_C =
          Subgroup.normalizer (P_C.toSubgroup : Set C) ⊔ (P_C.toSubgroup ⊔ Φ_C)
        rw [← sup_assoc, sup_eq_left.mpr Subgroup.le_normalizer]
      -- Intersect with N_C: (N_C(P_C).subgroupOf N_C) ⊔ frattini N_C = ⊤!
      have hfrat_NC : ((Subgroup.normalizer (P_C.toSubgroup : Set C)).subgroupOf N_C) ⊔ frattini N_C = ⊤ := by
        have hΦ_eq : Φ_NC = frattini N_C := by
          ext x
          change x ∈ (frattini N).map eNC.toMonoidHom ↔ x ∈ frattini N_C
          have h1 := frattini_le_comap_frattini_of_surjective (φ := eNC.toMonoidHom) eNC.surjective
          have h2 := frattini_le_comap_frattini_of_surjective (φ := eNC.symm.toMonoidHom) eNC.symm.surjective
          constructor
          · rintro ⟨y, hy, rfl⟩; exact h1 hy
          · intro hx; refine ⟨eNC.symm x, h2 hx, eNC.apply_symm_apply x⟩
        rw [← hΦ_eq, eq_top_iff]
        intro n _
        have hn_top : n.1 ∈ Subgroup.normalizer (P_C.toSubgroup : Set C) ⊔ Φ_C := hnorm_Φ.symm ▸ trivial
        obtain ⟨u, hu, f, hf, huf⟩ := mem_sup_of_normal_right (Subgroup.normalizer (P_C.toSubgroup : Set C)) Φ_C hn_top
        obtain ⟨f', hf', rfl⟩ := hf
        have hu_in_NC : u ∈ N_C := by
          have : u = n.1 * f'.1⁻¹ := by rw [← huf]; change u = u * f'.1 * f'.1⁻¹; group
          rw [this]; exact N_C.mul_mem n.2 (N_C.inv_mem f'.2)
        have hprod : (⟨u, hu_in_NC⟩ : N_C) * f' = n := Subtype.ext huf
        rw [← hprod]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hu) (Subgroup.mem_sup_right hf')
      -- By frattini_nongenerating: N_C(P_C).subgroupOf N_C = ⊤, i.e., N_C ≤ N_C(P_C)!
      have hNC_norm : (Subgroup.normalizer (P_C.toSubgroup : Set C)).subgroupOf N_C = ⊤ :=
        frattini_nongenerating hfrat_NC
      have htop_norm : Subgroup.normalizer (P_C.toSubgroup : Set C) = ⊤ := by
        rw [eq_top_iff, ← hPC_sup, sup_le_iff]
        refine ⟨Subgroup.le_normalizer, fun n hn => ?_⟩
        have h1 : (⟨n, hn⟩ : N_C) ∈ (Subgroup.normalizer (P_C.toSubgroup : Set C)).subgroupOf N_C :=
          hNC_norm.symm ▸ trivial
        exact h1
      exact Subgroup.normalizer_eq_top_iff.mp htop_norm
    -- Step B5: Both P_C and N_C are normal nilpotent subgroups of C with P_C ⊔ N_C = ⊤,
    -- so C is NILPOTENT, hence C ≤ fittingSubgroup G = F!
    have : P_C.toSubgroup.Normal := hPC_norm
    have : Group.IsNilpotent P_C.toSubgroup := P_C.isPGroup'.isNilpotent
    have : Group.IsNilpotent N_C := isNilpotent_of_mulEquiv eNC
    have : Group.IsNilpotent (P_C.toSubgroup ⊔ N_C : Subgroup C) :=
      isNilpotent_sup_of_normal P_C.toSubgroup N_C
    have : Group.IsNilpotent C := by
      let eTop : (P_C.toSubgroup ⊔ N_C : Subgroup C) ≃* C :=
        { toFun := Subtype.val
          invFun := fun c => ⟨c, hPC_sup.symm ▸ trivial⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      exact isNilpotent_of_mulEquiv eTop
    have hC_le_F : C ≤ F := le_fittingSubgroup C
    intro s hs_ker
    exact hC_le_F ⟨s, hs_ker, rfl⟩
  -- Step C: φ_S factors as a FAITHFUL homomorphism φ : (S ⧸ F_S) →* MulAut V!
  let φ : (S ⧸ F_S) →* MulAut V :=
    QuotientGroup.lift F_S φ_S (fun s hs => hF_le_ker hs)
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro q hq
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective F_S q
    exact (QuotientGroup.eq_one_iff s).mpr (hker_le_F hq)
  refine ⟨V, inferInstance, inferInstance, hV_prop, φ, hφ_inj, ?_⟩
  -- Step D: Lift any lam : V →* ℂˣ to θ : F_S →* ℂˣ (trivial on P_F, lam ∘ mk' Φ on N_F)!
  intro lam
  -- Build projection π_NF : F →* N_F using F = P_F × N_F (via F ⧸ P_F ≃* N_F)!
  let incl_NF : N_F →* (F ⧸ P_F) := (QuotientGroup.mk' P_F).comp N_F.subtype
  have hincl_bij : Function.Bijective incl_NF := by
    constructor
    · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro x hx
      have hxP : x.1 ∈ P_F := (QuotientGroup.eq_one_iff x.1).mp hx
      have hbot : x.1 ∈ P_F ⊓ N_F := ⟨hxP, x.2⟩
      rw [hPN_inf, Subgroup.mem_bot] at hbot
      exact Subtype.ext hbot
    · intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective P_F q
      have hx : x ∈ P_F ⊔ N_F := hPN_sup.symm ▸ trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_right P_F N_F hx
      refine ⟨⟨b, hb⟩, ?_⟩
      change QuotientGroup.mk' P_F b = QuotientGroup.mk' P_F (a * b)
      have ha1 : QuotientGroup.mk' P_F a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
      rw [map_mul, ha1, one_mul]
  let e_FP : (F ⧸ P_F) ≃* N_F := (MulEquiv.ofBijective incl_NF hincl_bij).symm
  let eNF_N : N_F ≃* N := Subgroup.equivMapOfInjective N_F F.subtype Subtype.val_injective
  let eFS_F : F_S ≃* F :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hFS x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let proj_V : F_S →* V :=
    (QuotientGroup.mk' Φ).comp (eNF_N.toMonoidHom.comp (e_FP.toMonoidHom.comp
      ((QuotientGroup.mk' P_F).comp eFS_F.toMonoidHom)))
  -- Key equivariance: for any s : S and x : F_S, proj_V (s⁻¹ * x * s) = conjV s⁻¹ (proj_V x)!
  have hproj_equiv : ∀ (s : S) (x : F_S),
      proj_V ⟨s⁻¹ * x.1 * s, by simpa using Subgroup.Normal.conj_mem inferInstance x.1 x.2 s⁻¹⟩ =
        conjV s.1⁻¹ (proj_V x) := by
    intro s x
    -- Write eFS_F x = a * b with a ∈ P_F, b ∈ N_F
    have hx_mem : eFS_F x ∈ P_F ⊔ N_F := hPN_sup.symm ▸ trivial
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup_of_normal_right P_F N_F hx_mem
    have hproj_ab : proj_V x = QuotientGroup.mk' Φ (eNF_N ⟨b, hb⟩) := by
      simp only [proj_V, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hab, map_mul]
      have ha1 : QuotientGroup.mk' P_F a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
      rw [ha1, map_one, map_one, map_one, one_mul]
      congr 2
      exact e_FP.apply_symm_apply ⟨b, hb⟩
    -- Conjugate: s⁻¹ * a * s ∈ P_F (since P_F is characteristic in F ◁ G!) and s⁻¹ * b * s ∈ N_F!
    have ha_conj : (⟨s.1⁻¹ * a.1 * s.1, by simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 s.1⁻¹⟩ : F) ∈ P_F := by
      let conjF : MulAut F :=
        { toFun := fun u => ⟨s.1⁻¹ * u.1 * s.1, by simpa using Subgroup.Normal.conj_mem inferInstance u.1 u.2 s.1⁻¹⟩
          invFun := fun u => ⟨s.1 * u.1 * s.1⁻¹, Subgroup.Normal.conj_mem inferInstance u.1 u.2 s.1⟩
          left_inv := fun u => by ext; simp [mul_assoc]
          right_inv := fun u => by ext; simp [mul_assoc]
          map_mul' := fun u v => by ext; simp [mul_assoc] }
      have hmap_p : IsPGroup p (P_F.map conjF.toMonoidHom) :=
        (maxNormalPSubgroup_isPGroup p).map conjF.toMonoidHom
      have hmap_norm : (P_F.map conjF.toMonoidHom).Normal :=
        Subgroup.Normal.map inferInstance conjF.toMonoidHom conjF.surjective
      exact le_maxNormalPSubgroup _ hmap_p ⟨a, ha, rfl⟩
    let b' : N := conjN s.1⁻¹ (eNF_N ⟨b, hb⟩)
    have hb'_F : (⟨b'.1, hN_le_F b'.2⟩ : F) ∈ N_F := by
      obtain ⟨y, hy, hyb⟩ := b'.2
      have : (⟨b'.1, hN_le_F b'.2⟩ : F) = y := Subtype.ext hyb.symm
      exact this ▸ hy
    have hx'_eq : eFS_F ⟨s⁻¹ * x.1 * s, by simpa using Subgroup.Normal.conj_mem inferInstance x.1 x.2 s⁻¹⟩ =
        ⟨s.1⁻¹ * a.1 * s.1, by simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 s.1⁻¹⟩ *
        ⟨b'.1, hN_le_F b'.2⟩ := by
      apply Subtype.ext
      have hxeq : x.1.1 = a.1 * b.1 := (congr_arg Subtype.val hab).symm
      have hb'_val : b'.1 = s.1⁻¹ * b.1 * s.1 := by
        change s.1⁻¹ * b.1 * (s.1⁻¹)⁻¹ = s.1⁻¹ * b.1 * s.1
        rw [inv_inv]
      change s.1⁻¹ * x.1.1 * s.1 = (s.1⁻¹ * a.1 * s.1) * b'.1
      rw [hb'_val, hxeq]; group
    rw [hproj_ab]
    simp only [proj_V, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hx'_eq, map_mul]
    have ha'1 : QuotientGroup.mk' P_F ⟨s.1⁻¹ * a.1 * s.1, by simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 s.1⁻¹⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ha_conj
    rw [ha'1, map_one, map_one, map_one, one_mul]
    have hstep : e_FP (QuotientGroup.mk' P_F ⟨b'.1, hN_le_F b'.2⟩) = ⟨⟨b'.1, hN_le_F b'.2⟩, hb'_F⟩ :=
      e_FP.apply_symm_apply ⟨⟨b'.1, hN_le_F b'.2⟩, hb'_F⟩
    rw [hstep]
    change QuotientGroup.mk' Φ (eNF_N ⟨⟨b'.1, hN_le_F b'.2⟩, hb'_F⟩) = QuotientGroup.mk' Φ b'
    congr 1
  -- Also proj_V is SURJECTIVE (every v = mk' Φ n comes from n ∈ N ≤ F)!
  have hproj_surj : Function.Surjective proj_V := by
    intro v
    obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective Φ v
    obtain ⟨b, hb, hbn⟩ := n.2
    refine ⟨eFS_F.symm b, ?_⟩
    simp only [proj_V, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
    have hstep : e_FP (QuotientGroup.mk' P_F b) = ⟨b, hb⟩ := e_FP.apply_symm_apply ⟨b, hb⟩
    rw [hstep]
    congr 1; exact Subtype.ext hbn
  refine ⟨lam.comp proj_V, ?_⟩
  ext s
  simp only [inertiaSubgroup, Subgroup.mem_comap, charStabilizer, Subgroup.mem_mk]
  constructor
  · intro hs v
    obtain ⟨x, rfl⟩ := hproj_surj v
    have h3 := hs ⟨s * x.1 * s⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 s⟩
    change lam (proj_V ⟨s⁻¹ * (s * x.1 * s⁻¹) * s, _⟩) =
      lam (proj_V ⟨s * x.1 * s⁻¹, _⟩) at h3
    have hl : (⟨s⁻¹ * (s * x.1 * s⁻¹) * s, by
        simpa using Subgroup.Normal.conj_mem inferInstance _
          (Subgroup.Normal.conj_mem inferInstance x.1 x.2 s) s⁻¹⟩ : F_S) = x := by
      ext; group
    rw [hl] at h3
    have hr : proj_V ⟨s * x.1 * s⁻¹, Subgroup.Normal.conj_mem inferInstance x.1 x.2 s⟩ =
        conjV s.1 (proj_V x) := by
      have := hproj_equiv s⁻¹ x
      simpa using this
    rw [hr] at h3
    exact h3.symm
  · intro hs x
    change lam (proj_V ⟨s⁻¹ * x.1 * s, _⟩) = lam (proj_V x)
    rw [hproj_equiv s x]
    have h1 := hs (conjV s.1⁻¹ (proj_V x))
    have h2 : φ (QuotientGroup.mk' F_S s) (conjV s.1⁻¹ (proj_V x)) = proj_V x := by
      change conjV s.1 (conjV s.1⁻¹ (proj_V x)) = proj_V x
      obtain ⟨n, hn⟩ := QuotientGroup.mk'_surjective Φ (proj_V x)
      rw [← hn]
      change QuotientGroup.mk' Φ (conjN s.1 (conjN s.1⁻¹ n)) = QuotientGroup.mk' Φ n
      congr 1; ext; simp only [conjN, MulEquiv.coe_mk, Equiv.coe_fn_mk]; group
    rw [h2] at h1
    exact h1.symm

/-! ### Section 5: Lemma 3.6 (Abelian Fitting-Quotient Collapse) -/

/-- Lemma 3.6 (Abelian Fitting-quotient collapse):
if `F = F(G) ≤ M ◁ G` with `|G : M| ≤ B'`, `m(G) ≤ m`, and `M / F` abelian, then
`|M : F| ≤ (B' m + 1)^{B' m + 1}`. -/
theorem lem_3_6_abelian_collapse_proved (G : Type) [Group G] [Finite G]
    (M : Subgroup G) [M.Normal] (hFM : fittingSubgroup G ≤ M)
    (hab : IsMulCommutative (M ⧸ (fittingSubgroup G).subgroupOf M))
    (B' m : ℕ) (hB' : M.index ≤ B') (hm : maxCharZeros G ≤ m) :
    (fittingSubgroup G).relIndex M ≤ (B' * m + 1) ^ (B' * m + 1) := by
  classical
  set F := fittingSubgroup G
  let F_M : Subgroup M := F.subgroupOf M
  have : F_M.Normal := Subgroup.Normal.subgroupOf inferInstance M
  set Q := M ⧸ F_M
  have hrel_eq : F.relIndex M = Nat.card Q := (Subgroup.index_eq_card F_M).symm
  rw [hrel_eq]
  -- Step 1: For every prime p ∣ |Q|, the Sylow p-subgroup S_p / F of Q satisfies |S_p / F| ≤ B' * m + 1!
  have hp_part_le : ∀ p ∈ (Nat.card Q).primeFactors,
      p ^ (Nat.card Q).factorization p ≤ B' * m + 1 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    -- Q is finite abelian, hence nilpotent, so its unique Sylow p-subgroup Sbar_p = O_p(Q) ◁ Q!
    have : Group.IsNilpotent Q := isNilpotent_of_isMulCommutative
    let Sbar_p : Subgroup Q := maxNormalPSubgroup Q p
    have hSbar_card : Nat.card Sbar_p = p ^ (Nat.card Q).factorization p := by
      obtain ⟨Syl⟩ : Nonempty (Sylow p Q) := inferInstance
      have hSyl_norm : Syl.toSubgroup.Normal :=
        ((Group.isNilpotent_of_finite_tfae (G := Q)).out 1 4 rfl rfl).mp inferInstance p inferInstance Syl
      have hEq : Sbar_p = Syl.toSubgroup :=
        Syl.is_maximal' (maxNormalPSubgroup_isPGroup p) (le_maxNormalPSubgroup Syl.toSubgroup Syl.isPGroup')
      rw [hEq, Syl.card_eq_multiplicity]
    -- Pull Sbar_p back to S_p ≤ M ≤ G! S_p is characteristic in M ◁ G, hence S_p ◁ G!
    let S_M : Subgroup M := Sbar_p.comap (QuotientGroup.mk' F_M)
    let S_p : Subgroup G := S_M.map M.subtype
    have hF_le_Sp : F ≤ S_p := fun x hx =>
      ⟨⟨x, hFM hx⟩, by
        change QuotientGroup.mk' F_M ⟨x, hFM hx⟩ ∈ Sbar_p
        have h1 : QuotientGroup.mk' F_M ⟨x, hFM hx⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hx
        rw [h1]; exact Sbar_p.one_mem, rfl⟩
    have hSp_le_M : S_p ≤ M := Subgroup.map_subtype_le S_M
    have hSp_norm : S_p.Normal := by
      refine ⟨fun x hx g => ?_⟩
      obtain ⟨u, hu, rfl⟩ := hx
      let conjM : MulAut M :=
        { toFun := fun w => ⟨g * w.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance w.1 w.2 g⟩
          invFun := fun w => ⟨g⁻¹ * w.1 * g, by
            have := Subgroup.Normal.conj_mem inferInstance w.1 w.2 g⁻¹; rwa [inv_inv] at this⟩
          left_inv := fun w => by ext; simp [mul_assoc]
          right_inv := fun w => by ext; simp [mul_assoc]
          map_mul' := fun w₁ w₂ => by ext; simp [mul_assoc] }
      -- conjM preserves F_M ◁ M, hence induces an automorphism of Q = M ⧸ F_M, fixing O_p(Q) = Sbar_p!
      let conjQ : MulAut Q :=
        { toFun := QuotientGroup.map F_M F_M conjM.toMonoidHom (fun w hw =>
            Subgroup.Normal.conj_mem (H := F) inferInstance w.1 hw g)
          invFun := QuotientGroup.map F_M F_M conjM.symm.toMonoidHom (fun w hw => by
            have := Subgroup.Normal.conj_mem (H := F) inferInstance w.1 hw g⁻¹
            rwa [inv_inv] at this)
          left_inv := fun q => by
            obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective F_M q
            change QuotientGroup.mk' F_M (conjM.symm (conjM w)) = QuotientGroup.mk' F_M w
            rw [conjM.symm_apply_apply]
          right_inv := fun q => by
            obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective F_M q
            change QuotientGroup.mk' F_M (conjM (conjM.symm w)) = QuotientGroup.mk' F_M w
            rw [conjM.apply_symm_apply]
          map_mul' := fun q₁ q₂ => map_mul _ q₁ q₂ }
      have hmap_p : IsPGroup p (Sbar_p.map conjQ.toMonoidHom) :=
        (maxNormalPSubgroup_isPGroup p).map conjQ.toMonoidHom
      have hmap_norm : (Sbar_p.map conjQ.toMonoidHom).Normal :=
        Subgroup.Normal.map inferInstance conjQ.toMonoidHom conjQ.surjective
      have hmem : conjQ (QuotientGroup.mk' F_M u) ∈ Sbar_p :=
        le_maxNormalPSubgroup _ hmap_p ⟨QuotientGroup.mk' F_M u, hu, rfl⟩
      exact ⟨conjM u, hmem, rfl⟩
    have : S_p.Normal := hSp_norm
    -- S_p ⧸ F.subgroupOf S_p ≃* Sbar_p is a finite ABELIAN p-group!
    let F_Sp : Subgroup S_p := F.subgroupOf S_p
    have : F_Sp.Normal := Subgroup.Normal.subgroupOf inferInstance S_p
    let eSp : (S_p ⧸ F_Sp) ≃* Sbar_p := by
      let f : S_p →* Sbar_p :=
        { toFun := fun s => ⟨QuotientGroup.mk' F_M ⟨s.1, hSp_le_M s.2⟩, by
            obtain ⟨u, hu, hus⟩ := s.2
            have : (⟨s.1, hSp_le_M s.2⟩ : M) = u := Subtype.ext hus.symm
            exact this ▸ hu⟩
          map_one' := by ext; exact map_one (QuotientGroup.mk' F_M)
          map_mul' := fun x y => by ext; exact map_mul (QuotientGroup.mk' F_M) ⟨x.1, hSp_le_M x.2⟩ ⟨y.1, hSp_le_M y.2⟩ }
      have hf_surj : Function.Surjective f := by
        rintro ⟨q, hq⟩
        obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective F_M q
        exact ⟨⟨u.1, ⟨u, hq, rfl⟩⟩, rfl⟩
      have hf_ker : f.ker = F_Sp := by
        ext s
        simp only [MonoidHom.mem_ker, Subtype.ext_iff, f, MonoidHom.coe_mk, OneHom.coe_mk,
          Subgroup.coe_one]
        exact QuotientGroup.eq_one_iff (⟨s.1, hSp_le_M s.2⟩ : M)
      exact (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
    have hSp_p : IsPGroup p (S_p ⧸ F_Sp) :=
      (maxNormalPSubgroup_isPGroup p).of_surjective eSp.symm.toMonoidHom eSp.symm.surjective
    have hSp_comm : IsMulCommutative (S_p ⧸ F_Sp) :=
      ⟨⟨fun x y => eSp.injective (by rw [map_mul, map_mul]; exact Subtype.ext (hab.is_comm.comm _ _))⟩⟩
    -- Apply our Frattini-Coprime-Fitting Engine + Lemma 3.2 (abelian branch)!
    obtain ⟨V, _, _, hV_prop, φ, hφ_inj, hlift⟩ :=
      fitting_p_action_on_coprime_frattini p S_p hF_le_Sp hSp_p
    obtain ⟨lam, hlam_bot⟩ := (lem_3_2_coprime_nc_proved p (S_p ⧸ F_Sp) V hSp_p hV_prop φ hφ_inj).2 hSp_comm
    obtain ⟨θ, hθ_inert⟩ := hlift lam
    -- inertiaSubgroup F_Sp θ = F_Sp!
    have hθ_inert_eq : inertiaSubgroup F_Sp θ = F_Sp := by
      rw [hθ_inert, hlam_bot]
      ext s
      simp only [Subgroup.mem_comap, Subgroup.mem_bot]
      exact QuotientGroup.eq_one_iff s
    -- Build 1-dim rep ρ_θ of F_Sp and induce it to S_p: by indRep_isIrreducible_of_inertia_eq,
    -- ψ := indRep F_Sp ρ_θ is IRREDUCIBLE on S_p and vanishes outside F_Sp!
    let ρ_θ : Representation ℂ F_Sp (Fin 1 → ℂ) := linearRep θ
    have hρ_θ_irr : ρ_θ.IsIrreducible := isIrreducible_linearRep θ
    have hψ_irr : (indRep F_Sp ρ_θ).IsIrreducible := by
      refine indRep_isIrreducible_of_inertia_eq F_Sp ρ_θ hρ_θ_irr fun s hs => ?_
      rw [← hθ_inert_eq]
      intro x
      have hchar : ∀ y : F_Sp, ρ_θ.character y = (θ y : ℂ) := fun y => by
        change LinearMap.trace ℂ (Fin 1 → ℂ) ((θ y : ℂ) • LinearMap.id) = (θ y : ℂ)
        rw [map_smul, LinearMap.trace_id, Module.finrank_fin_fun, smul_eq_mul, Nat.cast_one, mul_one]
      have h2 := hs ⟨s⁻¹ * x.1 * s, by simpa using Subgroup.Normal.conj_mem inferInstance x.1 x.2 s⁻¹⟩
      rw [hchar, hchar] at h2
      have hconj_eq : (⟨s * (s⁻¹ * x.1 * s) * s⁻¹,
          Subgroup.Normal.conj_mem inferInstance _
            (by simpa using Subgroup.Normal.conj_mem inferInstance x.1 x.2 s⁻¹) s⟩ : F_Sp) = x := by
        ext; group
      rw [hconj_eq] at h2
      exact Units.ext h2.symm
    have hψ_supp : ∀ s : S_p, (indRep F_Sp ρ_θ).character s ≠ 0 → s ∈ F_Sp := by
      intro s hs
      by_contra hs_not
      apply hs
      have : Fintype S_p := Fintype.ofFinite S_p
      rw [indRep_character]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [dite_eq_right]
      intro hmem
      have h1 := Subgroup.Normal.conj_mem inferInstance _ hmem q.out
      exact absurd (by simpa [mul_assoc] using h1) hs_not
    -- Pick χ ∈ Irr(G) lying over ψ! Since F ◁ G and charSupp ψ ⊆ F_Sp, χ vanishes on ALL of S_p \ F!
    obtain ⟨dG, χ, hχ_irr, f_int, hf_ne⟩ := exists_irr_lying_over S_p (indRep F_Sp ρ_θ) hψ_irr
    have hcliff := clifford_supp_subset S_p (indRep F_Sp ρ_θ) hψ_irr χ hχ_irr f_int hf_ne
    have hχ_zero : ∀ s : S_p, s ∉ F_Sp → χ.character s.1 = 0 := by
      intro s hs_not
      by_contra hne
      obtain ⟨q, hψ_ne⟩ := hcliff s hne
      have hmem : (⟨q.out⁻¹ * s.1 * q.out, by simpa using Subgroup.Normal.conj_mem inferInstance s.1 s.2 q.out⁻¹⟩ : S_p) ∈ F_Sp :=
        hψ_supp _ hψ_ne
      have hmemF : q.out⁻¹ * s.1 * q.out ∈ F := hmem
      have h1 := Subgroup.Normal.conj_mem (H := F) inferInstance _ hmemF q.out
      exact hs_not (show s.1 ∈ F by simpa [mul_assoc] using h1)
    -- Count nontrivial cosets of F_Sp in S_p via zero G-classes of χ!
    have : Fintype (S_p ⧸ F_Sp) := Fintype.ofFinite _
    have : Fintype (G ⧸ M) := Fintype.ofFinite _
    have : Fintype (ConjClasses G) := Fintype.ofFinite _
    have : Fintype Sbar_p := Fintype.ofFinite Sbar_p
    let zeroG : Finset (ConjClasses G) :=
      Finset.univ.filter (fun c => ∀ g : G, ConjClasses.mk g = c → χ.character g = 0)
    have hzeroG_card : zeroG.card ≤ m := by
      have h1 : zeroG.card = charZeroClassCount χ.character := by
        unfold charZeroClassCount
        rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
      rw [h1]
      exact le_trans (le_maxCharZeros_of_isIrrChar ⟨dG, χ, hχ_irr, rfl⟩) hm
    let cosetsOfClass (cl : ConjClasses G) : Finset Sbar_p :=
      Finset.univ.filter (fun c : Sbar_p => ∃ s : S_p, eSp (QuotientGroup.mk' F_Sp s) = c ∧ ConjClasses.mk s.1 = cl)
    have hcosets_le : ∀ cl : ConjClasses G, (cosetsOfClass cl).card ≤ B' := by
      intro cl
      by_cases hne : (cosetsOfClass cl).Nonempty
      · obtain ⟨c0, hc0⟩ := hne
        obtain ⟨s0, _, hs0_cl⟩ := (Finset.mem_filter.mp hc0).2
        let f_q : (G ⧸ M) → Q := fun q =>
          QuotientGroup.mk' F_M ⟨q.out⁻¹ * s0.1 * q.out, by
            have := Subgroup.Normal.conj_mem inferInstance s0.1 (hSp_le_M s0.2) q.out⁻¹
            rwa [inv_inv] at this⟩
        have hsub : (cosetsOfClass cl).image (fun c : Sbar_p => c.1) ⊆ Finset.univ.image f_q := by
          intro q_c hqc
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hqc
          obtain ⟨s, rfl, hs_cl⟩ := (Finset.mem_filter.mp hc).2
          obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hs0_cl.trans hs_cl.symm))
          let q : G ⧸ M := QuotientGroup.mk g⁻¹
          have hq_out : (q.out : G ⧸ M) = q := QuotientGroup.out_eq' q
          have hyM : g * q.out ∈ M := by
            have h1 : q.out⁻¹ * g⁻¹ ∈ M := QuotientGroup.eq.mp hq_out
            have h2 := M.inv_mem h1
            simpa [mul_inv_rev] using h2
          let y : M := ⟨g * q.out, hyM⟩
          let sq : M := ⟨q.out⁻¹ * s0.1 * q.out, by
            have := Subgroup.Normal.conj_mem inferInstance s0.1 (hSp_le_M s0.2) q.out⁻¹
            rwa [inv_inv] at this⟩
          have hs_eq : (⟨s.1, hSp_le_M s.2⟩ : M) = y * sq * y⁻¹ := by
            ext; change s.1 = (g * q.out) * (q.out⁻¹ * s0.1 * q.out) * (g * q.out)⁻¹
            rw [← hg]; group
          rw [Finset.mem_image]
          refine ⟨q, Finset.mem_univ q, ?_⟩
          have hc_val : (eSp (QuotientGroup.mk' F_Sp s)).1 = QuotientGroup.mk' F_M ⟨s.1, hSp_le_M s.2⟩ := rfl
          rw [hc_val, hs_eq, map_mul, map_mul, map_inv, hab.is_comm.comm (QuotientGroup.mk' F_M y)]
          have hcancel : QuotientGroup.mk' F_M sq * QuotientGroup.mk' F_M y * (QuotientGroup.mk' F_M y)⁻¹ =
              QuotientGroup.mk' F_M sq := by group
          rw [hcancel]
        have hcard_img : ((cosetsOfClass cl).image (fun c : Sbar_p => c.1)).card = (cosetsOfClass cl).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        calc (cosetsOfClass cl).card
            = ((cosetsOfClass cl).image (fun c : Sbar_p => c.1)).card := hcard_img.symm
          _ ≤ (Finset.univ.image f_q).card := Finset.card_le_card hsub
          _ ≤ Fintype.card (G ⧸ M) := Finset.card_image_le
          _ = M.index := by rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
          _ ≤ B' := hB'
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    have hnontriv : (Finset.univ.erase (1 : Sbar_p)) ⊆ zeroG.biUnion cosetsOfClass := by
      intro c hc
      have hc1 : c ≠ 1 := (Finset.mem_erase.mp hc).1
      obtain ⟨s, hs⟩ := QuotientGroup.mk'_surjective F_Sp (eSp.symm c)
      have hs_not : s ∉ F_Sp := fun h => hc1 (by
        have h1 : QuotientGroup.mk' F_Sp s = 1 := (QuotientGroup.eq_one_iff s).mpr h
        rw [h1] at hs; exact (eSp.apply_symm_apply c).symm.trans (hs.symm ▸ map_one eSp))
      have hχ0 : χ.character s.1 = 0 := hχ_zero s hs_not
      rw [Finset.mem_biUnion]
      refine ⟨ConjClasses.mk s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun g hg => ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, by rw [hs, eSp.apply_symm_apply], rfl⟩⟩⟩
      obtain ⟨h, hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hg.symm)
      have hchar := χ.char_conj s.1 h
      rw [hh] at hchar; exact hchar.trans hχ0
    have hcard_le : Nat.card Sbar_p - 1 ≤ B' * m := by
      calc Nat.card Sbar_p - 1
          = (Finset.univ.erase (1 : Sbar_p)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.card_eq_fintype_card]
        _ ≤ (zeroG.biUnion cosetsOfClass).card := Finset.card_le_card hnontriv
        _ ≤ ∑ cl ∈ zeroG, (cosetsOfClass cl).card := Finset.card_biUnion_le
        _ ≤ ∑ _cl ∈ zeroG, B' := Finset.sum_le_sum fun cl _ => hcosets_le cl
        _ = zeroG.card * B' := by simp
        _ = B' * zeroG.card := mul_comm _ _
        _ ≤ B' * m := Nat.mul_le_mul_left B' hzeroG_card
    rw [← hSbar_card]; omega
  -- Step 2: Multiply over all p ∈ (Nat.card Q).primeFactors (every such p ≤ B' * m + 1, so at most B' * m + 1 primes!)
  have hQ_prod : Nat.card Q = ∏ p ∈ (Nat.card Q).primeFactors, p ^ (Nat.card Q).factorization p :=
    (prod_primeFactors_pow_factorization Nat.card_pos.ne').symm
  have hpf_sub : (Nat.card Q).primeFactors ⊆ Finset.Icc 1 (B' * m + 1) := by
    intro p hp_mem
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have h1 : 1 ≤ (Nat.card Q).factorization p := by
      have hdvd : p ∣ Nat.card Q := Nat.dvd_of_mem_primeFactors hp_mem
      exact (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp (by simpa using hdvd)
    have hp_le : p ≤ p ^ (Nat.card Q).factorization p :=
      le_trans (by simp) (Nat.pow_le_pow_right hp.pos h1)
    exact Finset.mem_Icc.mpr ⟨hp.one_lt.le, le_trans hp_le (hp_part_le p hp_mem)⟩
  have hpf_card : (Nat.card Q).primeFactors.card ≤ B' * m + 1 := by
    calc (Nat.card Q).primeFactors.card ≤ (Finset.Icc 1 (B' * m + 1)).card := Finset.card_le_card hpf_sub
      _ = B' * m + 1 := by simp
  calc Nat.card Q
      = ∏ p ∈ (Nat.card Q).primeFactors, p ^ (Nat.card Q).factorization p := hQ_prod
    _ ≤ ∏ _p ∈ (Nat.card Q).primeFactors, (B' * m + 1) := Finset.prod_le_prod hp_part_le
    _ = (B' * m + 1) ^ (Nat.card Q).primeFactors.card := by simp
    _ ≤ (B' * m + 1) ^ (B' * m + 1) := Nat.pow_le_pow_right (by omega) hpf_card

/-! ### Section 6: Nilpotent Normal-Abelian Combine & Proposition 3.7 (One-Step Descent) -/

/-- Shared helper: given a finite nilpotent normal subgroup `H ◁ G` such that every prime `p`
with nonabelian `O_p(H)` satisfies `p ≤ P_max` and admits a `G`-normal abelian subgroup
`C_p ≤ O_p(H)` of index `≤ K_max` in `O_p(H)`, there exists a `G`-normal abelian subgroup
`A ◁ G` with `A ≤ H` and `|H : A| ≤ (max 1 K_max) ^ P_max`. -/
theorem nilpotent_normal_abelian_combine
    {G : Type} [Group G] [Finite G] (H : Subgroup G) [H.Normal] [Group.IsNilpotent H]
    (P_max K_max : ℕ)
    (hprime : ∀ (p : ℕ) [Fact p.Prime],
      ¬ IsMulCommutative (maxNormalPSubgroup H p) →
        p ≤ P_max ∧
        ∃ C : Subgroup H, C ≤ maxNormalPSubgroup H p ∧ (C.map H.subtype).Normal ∧
          IsMulCommutative C ∧ C.relIndex (maxNormalPSubgroup H p) ≤ K_max) :
    ∃ A : Subgroup G, A.Normal ∧ A ≤ H ∧ IsMulCommutative A ∧
      A.relIndex H ≤ (max 1 K_max) ^ P_max := by
  classical
  set S : Finset ℕ := (Nat.card H).primeFactors
  -- For each p ∈ S, pick C_p ≤ O_p(H) normal in G and abelian!
  have hC_ex : ∀ p : S, ∃ C : Subgroup H,
      C ≤ maxNormalPSubgroup H p.1 ∧ (C.map H.subtype).Normal ∧ IsMulCommutative C ∧
      (IsMulCommutative (maxNormalPSubgroup H p.1) → C = maxNormalPSubgroup H p.1) ∧
      (¬ IsMulCommutative (maxNormalPSubgroup H p.1) →
        p.1 ≤ P_max ∧ C.relIndex (maxNormalPSubgroup H p.1) ≤ K_max) := by
    intro ⟨p, hpS⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have : Fact p.Prime := ⟨hp⟩
    by_cases hab : IsMulCommutative (maxNormalPSubgroup H p)
    · refine ⟨maxNormalPSubgroup H p, le_rfl, ?_, hab, fun _ => rfl, fun h => absurd hab h⟩
      -- O_p(H) is characteristic in H ◁ G, hence normal in G!
      refine ⟨fun x hx g => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hx
      let conjH : MulAut H :=
        { toFun := fun u => ⟨g * u.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⟩
          invFun := fun u => ⟨g⁻¹ * u.1 * g, by
            have := Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⁻¹; rwa [inv_inv] at this⟩
          left_inv := fun u => by ext; simp [mul_assoc]
          right_inv := fun u => by ext; simp [mul_assoc]
          map_mul' := fun u v => by ext; simp [mul_assoc] }
      have hmap_p : IsPGroup p ((maxNormalPSubgroup H p).map conjH.toMonoidHom) :=
        (maxNormalPSubgroup_isPGroup p).map conjH.toMonoidHom
      have hmap_norm : ((maxNormalPSubgroup H p).map conjH.toMonoidHom).Normal :=
        Subgroup.Normal.map inferInstance conjH.toMonoidHom conjH.surjective
      exact ⟨conjH y, le_maxNormalPSubgroup _ hmap_p ⟨y, hy, rfl⟩, rfl⟩
    · obtain ⟨hp_le, C, hC_le, hC_norm, hC_comm, hC_idx⟩ := hprime p hab
      exact ⟨C, hC_le, hC_norm, hC_comm, fun h => absurd h hab, fun _ => ⟨hp_le, hC_idx⟩⟩
  choose C_p hC_le hC_norm hC_comm hC_ab hC_nonab using hC_ex
  -- Distinct Sylow subgroups of nilpotent H commute elementwise!
  have hcomm_pq : ∀ (p q : S), ∀ a ∈ C_p p, ∀ b ∈ C_p q, a * b = b * a := by
    intro p q a ha b hb
    by_cases hpq : p = q
    · subst hpq
      exact congr_arg Subtype.val ((hC_comm p).is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
    · have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have hq : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
      have : Fact p.1.Prime := ⟨hp⟩
      have : Fact q.1.Prime := ⟨hq⟩
      have hne : q.1 ≠ p.1 := fun h => hpq (Subtype.ext h.symm)
      -- O_q(H) ≤ O_{p'}(H) since gcd(|O_q(H)|, p) = 1!
      have hq_le_p' : maxNormalPSubgroup H q.1 ≤ maxNormalP'Subgroup H p.1 := by
        apply le_maxNormalP'Subgroup
        obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := q.1)).mp (maxNormalPSubgroup_isPGroup (G := H) q.1)
        rw [hk]
        exact ((Nat.coprime_primes hq hp).mpr hne).pow_left k
      exact (nilpotent_split_p_p' (F := H) p.1).2.2 a (hC_le p ha) b (hq_le_p' (hC_le q hb))
  -- Define A_H := ⨆ p : S, C_p p ≤ H and A := A_H.map H.subtype ≤ G!
  let A_H : Subgroup H := ⨆ p : S, C_p p
  let A : Subgroup G := A_H.map H.subtype
  have hA_le_H : A ≤ H := Subgroup.map_subtype_le A_H
  have hA_norm : A.Normal := by
    have hA_eq : A = ⨆ p : S, (C_p p).map H.subtype := by
      simp only [A, A_H, Subgroup.map_iSup]
    rw [hA_eq]
    refine ⟨fun x hx g => ?_⟩
    have hle : (⨆ p : S, (C_p p).map H.subtype) ≤
        (⨆ p : S, (C_p p).map H.subtype).comap (MulAut.conj g).toMonoidHom := by
      refine iSup_le fun p => ?_
      intro y hy
      change g * y * g⁻¹ ∈ ⨆ p : S, (C_p p).map H.subtype
      exact Subgroup.mem_iSup_of_mem p ((hC_norm p).conj_mem y hy g)
    exact hle hx
  have hA_comm : IsMulCommutative A := by
    -- First show A_H is commutative (all generators in ⋃ p, C_p p commute pairwise!)
    have hAH_comm : IsMulCommutative A_H := by
      refine ⟨⟨fun u v => ?_⟩⟩
      apply Subtype.ext
      -- For every p and a ∈ C_p p, A_H ≤ centralizer {a}
      have hgen_cent : ∀ (p : S) (a : H), a ∈ C_p p → A_H ≤ Subgroup.centralizer {a} := by
        intro p a ha
        refine iSup_le fun q b hb => Subgroup.mem_centralizer_iff.mpr fun r hr => ?_
        rw [Set.mem_singleton_iff.mp hr]
        exact hcomm_pq p q a ha b hb
      have hv_cent : A_H ≤ Subgroup.centralizer {v.1} := by
        refine iSup_le fun p a ha => Subgroup.mem_centralizer_iff.mpr fun r hr => ?_
        rw [Set.mem_singleton_iff.mp hr]
        exact (Subgroup.mem_centralizer_iff.mp (hgen_cent p a ha v.2) a rfl).symm
      exact (Subgroup.mem_centralizer_iff.mp (hv_cent u.2) v.1 rfl).symm
    let eA : A_H ≃* A := Subgroup.equivMapOfInjective A_H H.subtype Subtype.val_injective
    exact ⟨⟨fun x y => by
      have h := hAH_comm.is_comm.comm (eA.symm x) (eA.symm y)
      have h' := congr_arg eA h
      simpa [map_mul] using h'⟩⟩
  -- Bound |H : A| = A_H.index ≤ (max 1 K_max) ^ P_max!
  -- Show ∏ p : S, Nat.card (C_p p) ≤ Nat.card A_H by constructing an injective product map!
  have hprod_le_AH : ∏ p : S, Nat.card (C_p p) ≤ Nat.card A_H := by
    -- Order S as a List and multiply elements of (∀ p : S, C_p p) in order!
    let l : List S := Finset.univ.toList
    have hl_nodup : l.Nodup := Finset.nodup_toList _
    have hl_mem : ∀ p : S, p ∈ l := fun p => Finset.mem_toList.mpr (Finset.mem_univ p)
    -- Product homomorphism Φ : (∀ p : S, C_p p) →* A_H!
    -- Since all C_p p commute pairwise, the ordered product along l is a group homomorphism!
    have hprod_comm_mul : ∀ (xs : List S) (f g : ∀ p : S, C_p p),
        (xs.map (fun p => (f p * g p).1)).prod =
        (xs.map (fun p => (f p).1)).prod * (xs.map (fun p => (g p).1)).prod := by
      intro xs f g
      induction xs with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        -- Commute (g p).1 past (ps.map (fun q => (f q).1)).prod!
        have hcomm_list : ∀ (ys : List S),
            (g p).1 * (ys.map (fun q => (f q).1)).prod = (ys.map (fun q => (f q).1)).prod * (g p).1 := by
          intro ys
          induction ys with
          | nil => simp
          | cons q qs ihq =>
            simp only [List.map_cons, List.prod_cons]
            calc (g p).1 * ((f q).1 * (qs.map (fun r => (f r).1)).prod)
                = ((g p).1 * (f q).1) * (qs.map (fun r => (f r).1)).prod := by group
              _ = ((f q).1 * (g p).1) * (qs.map (fun r => (f r).1)).prod := by rw [hcomm_pq p q _ (g p).2 _ (f q).2]
              _ = (f q).1 * ((g p).1 * (qs.map (fun r => (f r).1)).prod) := by group
              _ = (f q).1 * ((qs.map (fun r => (f r).1)).prod * (g p).1) := by rw [ihq]
              _ = (f q).1 * (qs.map (fun r => (f r).1)).prod * (g p).1 := by group
        change ((f p).1 * (g p).1) * ((ps.map (fun q => (f q).1)).prod * (ps.map (fun q => (g q).1)).prod) = _
        calc ((f p).1 * (g p).1) * ((ps.map (fun q => (f q).1)).prod * (ps.map (fun q => (g q).1)).prod)
            = (f p).1 * ((g p).1 * (ps.map (fun q => (f q).1)).prod) * (ps.map (fun q => (g q).1)).prod := by group
          _ = (f p).1 * ((ps.map (fun q => (f q).1)).prod * (g p).1) * (ps.map (fun q => (g q).1)).prod := by rw [hcomm_list ps]
          _ = ((f p).1 * (ps.map (fun q => (f q).1)).prod) * ((g p).1 * (ps.map (fun q => (g q).1)).prod) := by group
    have hprod_mem_AH : ∀ (xs : List S) (f : ∀ p : S, C_p p),
        (xs.map (fun p => (f p).1)).prod ∈ A_H := by
      intro xs f
      induction xs with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.prod_cons]
        exact A_H.mul_mem (Subgroup.mem_iSup_of_mem p (f p).2) ih
    let Φ : (∀ p : S, C_p p) →* A_H :=
      { toFun := fun f => ⟨(l.map (fun p => (f p).1)).prod, hprod_mem_AH l f⟩
        map_one' := by
          apply Subtype.ext; change (l.map (fun _ => (1 : H))).prod = 1
          induction l with
          | nil => simp
          | cons _ _ _ => simp
        map_mul' := fun f g => Subtype.ext (hprod_comm_mul l f g) }
    -- Φ is INJECTIVE: if ∏ p, f p = 1, then for each p, f p = (∏_{q ≠ p} f q)⁻¹ ∈ O_p(H) ⊓ O_{p'}(H) = ⊥!
    have hΦ_inj : Function.Injective Φ := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro f hf
      funext p
      apply Subtype.ext
      have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
      have : Fact p.1.Prime := ⟨hp⟩
      -- Show (l.map (fun q => (f q).1)).prod = (f p).1 * rest where rest ∈ O_{p'}(H)!
      have hsplit : ∀ (xs : List S), xs.Nodup → p ∈ xs →
          ∃ r : H, r ∈ maxNormalP'Subgroup H p.1 ∧
            (xs.map (fun q => (f q).1)).prod = (f p).1 * r := by
        intro xs
        induction xs with
        | nil => intro _ h; exact absurd h List.not_mem_nil
        | cons q qs ih =>
          intro hnd hmem
          rw [List.nodup_cons] at hnd
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · refine ⟨(qs.map (fun r => (f r).1)).prod, ?_, by simp⟩
            have hall : ∀ (ys : List S), (∀ r ∈ ys, r ≠ p) →
                (ys.map (fun r => (f r).1)).prod ∈ maxNormalP'Subgroup H p.1 := by
              intro ys hys
              induction ys with
              | nil => simp
              | cons r rs ihr =>
                simp only [List.map_cons, List.prod_cons]
                refine (maxNormalP'Subgroup H p.1).mul_mem ?_ (ihr fun s hs => hys s (List.mem_cons_of_mem r hs))
                have hr : r.1.Prime := Nat.prime_of_mem_primeFactors r.2
                have : Fact r.1.Prime := ⟨hr⟩
                have hrp : r.1 ≠ p.1 := fun h => hys r List.mem_cons_self (Subtype.ext h)
                have hle : maxNormalPSubgroup H r.1 ≤ maxNormalP'Subgroup H p.1 := by
                  apply le_maxNormalP'Subgroup
                  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := r.1)).mp (maxNormalPSubgroup_isPGroup (G := H) r.1)
                  rw [hk]; exact ((Nat.coprime_primes hr hp).mpr hrp).pow_left k
                exact hle (hC_le r (f r).2)
            exact hall qs (fun r hr hEq => hnd.1 (hEq ▸ hr))
          · obtain ⟨r, hr, hqs⟩ := ih hnd.2 hmem'
            have hq : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
            have : Fact q.1.Prime := ⟨hq⟩
            have hqp : q.1 ≠ p.1 := fun h => hnd.1 (Subtype.ext h.symm ▸ hmem')
            have hfq_p' : (f q).1 ∈ maxNormalP'Subgroup H p.1 := by
              have hle : maxNormalPSubgroup H q.1 ≤ maxNormalP'Subgroup H p.1 := by
                apply le_maxNormalP'Subgroup
                obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := q.1)).mp (maxNormalPSubgroup_isPGroup (G := H) q.1)
                rw [hk]; exact ((Nat.coprime_primes hq hp).mpr hqp).pow_left k
              exact hle (hC_le q (f q).2)
            refine ⟨(f q).1 * r, (maxNormalP'Subgroup H p.1).mul_mem hfq_p' hr, ?_⟩
            simp only [List.map_cons, List.prod_cons, hqs]
            calc (f q).1 * ((f p).1 * r) = ((f q).1 * (f p).1) * r := by group
              _ = ((f p).1 * (f q).1) * r := by rw [hcomm_pq q p _ (f q).2 _ (f p).2]
              _ = (f p).1 * ((f q).1 * r) := by group
      obtain ⟨r, hr, heq⟩ := hsplit l hl_nodup (hl_mem p)
      have hprod1 : (l.map (fun q => (f q).1)).prod = 1 := congr_arg Subtype.val hf
      rw [hprod1] at heq
      have hfp_eq : (f p).1 = r⁻¹ := eq_inv_of_mul_eq_one_left heq.symm
      have hbot : (f p).1 ∈ maxNormalPSubgroup H p.1 ⊓ maxNormalP'Subgroup H p.1 :=
        ⟨hC_le p (f p).2, hfp_eq ▸ (maxNormalP'Subgroup H p.1).inv_mem hr⟩
      rw [(nilpotent_split_p_p' (F := H) p.1).2.1, Subgroup.mem_bot] at hbot
      exact hbot
    have hcard := Nat.card_le_card_of_injective Φ hΦ_inj
    simpa [Nat.card_pi] using hcard
  -- Now compare Nat.card H = ∏ p : S, Nat.card (O_p(H)) with ∏ p : S, Nat.card (C_p p)!
  have hH_prod : Nat.card H = ∏ p : S, Nat.card (maxNormalPSubgroup H p.1) := by
    have h1 : Nat.card H = ∏ p ∈ S, p ^ (Nat.card H).factorization p :=
      (prod_primeFactors_pow_factorization Nat.card_pos.ne').symm
    rw [h1, ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have : Fact p.1.Prime := ⟨hp⟩
    obtain ⟨Syl⟩ : Nonempty (Sylow p.1 H) := inferInstance
    have hSyl_norm : Syl.toSubgroup.Normal :=
      ((Group.isNilpotent_of_finite_tfae (G := H)).out 1 4 rfl rfl).mp inferInstance p.1 inferInstance Syl
    have hEq : maxNormalPSubgroup H p.1 = Syl.toSubgroup :=
      Syl.is_maximal' (maxNormalPSubgroup_isPGroup p.1) (le_maxNormalPSubgroup Syl.toSubgroup Syl.isPGroup')
    rw [hEq, Syl.card_eq_multiplicity]
  have hAH_idx : A_H.index ≤ ∏ p : S, (C_p p).relIndex (maxNormalPSubgroup H p.1) := by
    have h1 : Nat.card A_H * A_H.index = Nat.card H := Subgroup.card_mul_index A_H
    have h2 : (∏ p : S, Nat.card (C_p p)) * (∏ p : S, (C_p p).relIndex (maxNormalPSubgroup H p.1)) =
        Nat.card H := by
      rw [← Finset.prod_mul_distrib, hH_prod]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hcard_sub : Nat.card ((C_p p).subgroupOf (maxNormalPSubgroup H p.1)) = Nat.card (C_p p) :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hC_le p x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [← hcard_sub]
      exact Subgroup.card_mul_index ((C_p p).subgroupOf (maxNormalPSubgroup H p.1))
    have hpos : 0 < ∏ p : S, Nat.card (C_p p) := Finset.prod_pos fun p _ => Nat.card_pos
    have h3 : (∏ p : S, Nat.card (C_p p)) * A_H.index ≤
        (∏ p : S, Nat.card (C_p p)) * (∏ p : S, (C_p p).relIndex (maxNormalPSubgroup H p.1)) := by
      rw [h2, ← h1]
      exact Nat.mul_le_mul_right A_H.index hprod_le_AH
    exact Nat.le_of_mul_le_mul_left h3 hpos
  -- Filter to nonabelian primes (at most P_max of them, each contributing ≤ max 1 K_max)!
  let S_nonab : Finset S := Finset.univ.filter (fun p : S => ¬ IsMulCommutative (maxNormalPSubgroup H p.1))
  have hprod_nonab : (∏ p : S, (C_p p).relIndex (maxNormalPSubgroup H p.1)) ≤ (max 1 K_max) ^ P_max := by
    have h1 : (∏ p : S, (C_p p).relIndex (maxNormalPSubgroup H p.1)) =
        ∏ p ∈ S_nonab, (C_p p).relIndex (maxNormalPSubgroup H p.1) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun p _ hp_not => ?_
      have hab : IsMulCommutative (maxNormalPSubgroup H p.1) := by
        by_contra hna; exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hna⟩)
      rw [hC_ab p hab, Subgroup.relIndex_self]
    rw [h1]
    have hS_card : S_nonab.card ≤ P_max := by
      have himg : S_nonab.image Subtype.val ⊆ Finset.Icc 1 P_max := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hp_prime := Nat.prime_of_mem_primeFactors p.2
        have hna := (Finset.mem_filter.mp hp).2
        exact Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, (hC_nonab p hna).1⟩
      calc S_nonab.card = (S_nonab.image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (Finset.Icc 1 P_max).card := Finset.card_le_card himg
        _ = P_max := by simp
    calc ∏ p ∈ S_nonab, (C_p p).relIndex (maxNormalPSubgroup H p.1)
        ≤ ∏ _p ∈ S_nonab, max 1 K_max := Finset.prod_le_prod fun p hp =>
          le_trans (hC_nonab p (Finset.mem_filter.mp hp).2).2 (le_max_right 1 K_max)
      _ = (max 1 K_max) ^ S_nonab.card := by simp
      _ ≤ (max 1 K_max) ^ P_max := Nat.pow_le_pow_right (le_max_left 1 K_max) hS_card
  refine ⟨A, hA_norm, hA_le_H, hA_comm, ?_⟩
  have hrel : A.relIndex H = A_H.index := by
    rw [Subgroup.relIndex, subgroupOf_map_subtype_eq]
  rw [hrel]
  exact le_trans hAH_idx hprod_nonab

/-- Proposition 3.7 (One-step Fitting descent):
given `(P2)` and `(P3)`, for all `B ≥ 1` and `m : ℕ` there exists `B'` such that
any finite group `G` with `m(G) ≤ m` and `|G : F_2(G)| ≤ B` satisfies `|G : F(G)| ≤ B'`. -/
theorem prop_3_7_descent_proved (hP2 : ShalevJZProp) (hP3 : IsaacsPassmanProp)
    (B m : ℕ) (hB : 1 ≤ B) :
    ∃ B' : ℕ, ∀ (G : Type) [Group G] [Finite G],
      maxCharZeros G ≤ m → (upperFittingSeries G 2).index ≤ B →
      (fittingSubgroup G).index ≤ B' := by
  classical
  obtain ⟨D_Sh, hD_Sh⟩ := hP2
  -- Define uniform constants depending ONLY on B, m!
  let D₀ : ℕ := max 1 (max (3 + Nat.log 2 (2 * B) + 1) (D_Sh (max 1 (2 * B * m))))
  obtain ⟨F_D0, hF_D0⟩ := lem_3_4_bdl_general_proved hP3 D₀ (le_max_left 1 _)
  let P_max : ℕ := max (2 * B) (2 * B * m)
  let K_max : ℕ := (B * (F_D0 B m) ^ 4).factorial
  let B'' : ℕ := B * (max 1 K_max) ^ P_max
  refine ⟨B'' * (B'' * m + 1) ^ (B'' * m + 1), ?_⟩
  intro G _ _ hm hF2_idx
  set F := fittingSubgroup G
  set F₂ := upperFittingSeries G 2
  have hF_le_F2 : F ≤ F₂ := by
    change fittingSubgroup G ≤ upperFittingSeries G 2
    rw [← upperFittingSeries_one G]
    exact upperFittingSeries_mono G 1
  -- Pass to Gbar = G ⧸ F, where H := F₂.map (mk' F) = fittingSubgroup Gbar is NILPOTENT!
  let πF := QuotientGroup.mk' F
  let Gbar := G ⧸ F
  let H : Subgroup Gbar := fittingSubgroup Gbar
  have : Group.IsNilpotent H := fittingSubgroup_isNilpotent
  have hF2_eq_comap : F₂ = H.comap πF := by
    let e1 : (G ⧸ upperFittingSeries G 1) ≃* (G ⧸ F) :=
      QuotientGroup.quotientMulEquivOfEq (upperFittingSeries_one G)
    have hfit := fittingSubgroup_map_mulEquiv e1
    ext g
    change g ∈ (fittingSubgroup (G ⧸ upperFittingSeries G 1)).comap
        (QuotientGroup.mk' (upperFittingSeries G 1)) ↔ πF g ∈ fittingSubgroup (G ⧸ F)
    rw [Subgroup.mem_comap, ← hfit]
    constructor
    · intro hg; exact ⟨_, hg, rfl⟩
    · rintro ⟨q, hq, hqg⟩
      have heq : q = QuotientGroup.mk' (upperFittingSeries G 1) g := e1.injective hqg
      exact heq ▸ hq
  have hH_idx : H.index ≤ B := by
    have heq : H.index = F₂.index := by
      rw [hF2_eq_comap]; exact (Subgroup.index_comap_of_surjective H (QuotientGroup.mk'_surjective F)).symm
    rw [heq]; exact hF2_idx
  have hm_bar : maxCharZeros Gbar ≤ m := le_trans (eq_2_1_quotient_mono_proved G F) hm
  -- Apply nilpotent_normal_abelian_combine to H = F(Gbar) ◁ Gbar!
  obtain ⟨Abar, hAbar_norm, hAbar_le_H, hAbar_comm, hAbar_rel⟩ :=
    nilpotent_normal_abelian_combine (G := Gbar) H P_max K_max (fun p _ hnonab => by
      have hp : p.Prime := (inferInstance : Fact p.Prime).out
      let P_H : Subgroup H := maxNormalPSubgroup H p
      let K_H : Subgroup H := maxNormalP'Subgroup H p
      obtain ⟨hPK_sup, hPK_inf, hPK_comm⟩ := nilpotent_split_p_p' (F := H) p
      -- K_Gbar := K_H.map H.subtype ◁ Gbar (characteristic in H ◁ Gbar!)
      let K_Gbar : Subgroup Gbar := K_H.map H.subtype
      have hK_le_H : K_Gbar ≤ H := Subgroup.map_subtype_le K_H
      have hK_norm : K_Gbar.Normal := by
        refine ⟨fun x hx g => ?_⟩
        obtain ⟨y, hy, rfl⟩ := hx
        let conjH : MulAut H :=
          { toFun := fun u => ⟨g * u.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⟩
            invFun := fun u => ⟨g⁻¹ * u.1 * g, by
              have := Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⁻¹; rwa [inv_inv] at this⟩
            left_inv := fun u => by ext; simp [mul_assoc]
            right_inv := fun u => by ext; simp [mul_assoc]
            map_mul' := fun u v => by ext; simp [mul_assoc] }
        have hmap_cop : Nat.Coprime (Nat.card (K_H.map conjH.toMonoidHom)) p := by
          have heq : Nat.card (K_H.map conjH.toMonoidHom) = Nat.card K_H :=
            Nat.card_congr (Subgroup.equivMapOfInjective K_H conjH.toMonoidHom conjH.injective).symm
          rw [heq]; exact maxNormalP'Subgroup_coprime p
        have hmap_norm : (K_H.map conjH.toMonoidHom).Normal :=
          Subgroup.Normal.map inferInstance conjH.toMonoidHom conjH.surjective
        exact ⟨conjH y, le_maxNormalP'Subgroup _ hmap_cop ⟨y, hy, rfl⟩, rfl⟩
      have : K_Gbar.Normal := hK_norm
      -- Quotient Gbar / K_Gbar has normal p-subgroup H_K := H.map (mk' K_Gbar) ≃* P_H of index |Gbar : H| ≤ B!
      let πK := QuotientGroup.mk' K_Gbar
      let H_K : Subgroup (Gbar ⧸ K_Gbar) := H.map πK
      have : H_K.Normal := Subgroup.Normal.map inferInstance πK (QuotientGroup.mk'_surjective K_Gbar)
      -- Explicit isomorphism ePH : P_H ≃* H_K!
      let f_PH : P_H →* H_K :=
        { toFun := fun x => ⟨πK x.1.1, ⟨x.1.1, x.1.2, rfl⟩⟩
          map_one' := by ext; simp
          map_mul' := fun x y => by ext; simp }
      have hf_PH_bij : Function.Bijective f_PH := by
        constructor
        · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          intro x hx
          have hxK : x.1.1 ∈ K_Gbar := (QuotientGroup.eq_one_iff x.1.1).mp (congr_arg Subtype.val hx)
          obtain ⟨y, hy, hyx⟩ := hxK
          have hxKH : x.1 ∈ K_H := (Subtype.ext hyx : y = x.1) ▸ hy
          have hbot : x.1 ∈ P_H ⊓ K_H := ⟨x.2, hxKH⟩
          rw [hPK_inf, Subgroup.mem_bot] at hbot
          exact Subtype.ext hbot
        · rintro ⟨q, x, hxH, rfl⟩
          have hx_sup : (⟨x, hxH⟩ : H) ∈ P_H ⊔ K_H := hPK_sup.symm ▸ trivial
          obtain ⟨a, ha, b, hb, hab⟩ := mem_sup_of_normal_right P_H K_H hx_sup
          refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
          have hx_eq : x = a.1 * b.1 := (congr_arg Subtype.val hab).symm
          change πK a.1 = πK x
          have hb1 : πK b.1 = 1 := (QuotientGroup.eq_one_iff b.1).mpr ⟨b, hb, rfl⟩
          rw [hx_eq, map_mul, hb1, mul_one]
      let ePH : P_H ≃* H_K := MulEquiv.ofBijective f_PH hf_PH_bij
      have hHK_p : IsPGroup p H_K :=
        (maxNormalPSubgroup_isPGroup p).of_surjective ePH.toMonoidHom ePH.surjective
      have hHK_nonab : ¬ IsMulCommutative H_K := fun hcomm => hnonab
        ⟨⟨fun x y => ePH.injective (by rw [map_mul, map_mul]; exact hcomm.is_comm.comm _ _)⟩⟩
      have hHK_idx : H_K.index ≤ B := by
        have hcomap : H_K.comap πK = H := by
          ext g; simp only [Subgroup.mem_comap, H_K, Subgroup.mem_map]
          constructor
          · rintro ⟨x, hxH, hgx⟩
            have hmem : x⁻¹ * g ∈ K_Gbar := by
              rw [← QuotientGroup.eq_one_iff]; change πK (x⁻¹ * g) = 1
              rw [map_mul, map_inv, hgx, inv_mul_cancel]
            have : g = x * (x⁻¹ * g) := by group
            rw [this]; exact H.mul_mem hxH (hK_le_H hmem)
          · intro hg; exact ⟨g, hg, rfl⟩
        rw [← Subgroup.index_comap_of_surjective H_K (QuotientGroup.mk'_surjective K_Gbar), hcomap]
        exact hH_idx
      have hm_K : maxCharZeros (Gbar ⧸ K_Gbar) ≤ m :=
        le_trans (eq_2_1_quotient_mono_proved Gbar K_Gbar) hm_bar
      -- Step 1: Lemma 3.5 bounds p ≤ P_max = max (2*B) (2*B*m)!
      have hp_le : p ≤ P_max := lem_3_5_prime_bound_proved p (Gbar ⧸ K_Gbar) H_K hHK_p hHK_nonab B m hHK_idx hm_K
      -- Step 2: Bound derivedLength H_K = derivedLength P_H ≤ D₀ using Lemma 3.2 + (P2) Shalev-JZ!
      have hHK_dl : derivedLength H_K ≤ D₀ := by
        -- Pull P_H back to S_p ≤ F₂ ≤ G (so S_p ◁ G, F ≤ S_p, S_p / F ≃* P_H)!
        let P_Gbar : Subgroup Gbar := P_H.map H.subtype
        have hP_le_H : P_Gbar ≤ H := Subgroup.map_subtype_le P_H
        have hP_norm : P_Gbar.Normal := by
          refine ⟨fun x hx g => ?_⟩
          obtain ⟨y, hy, rfl⟩ := hx
          let conjH : MulAut H :=
            { toFun := fun u => ⟨g * u.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⟩
              invFun := fun u => ⟨g⁻¹ * u.1 * g, by
                have := Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⁻¹; rwa [inv_inv] at this⟩
              left_inv := fun u => by ext; simp [mul_assoc]
              right_inv := fun u => by ext; simp [mul_assoc]
              map_mul' := fun u v => by ext; simp [mul_assoc] }
          have hmap_p : IsPGroup p (P_H.map conjH.toMonoidHom) :=
            (maxNormalPSubgroup_isPGroup p).map conjH.toMonoidHom
          have hmap_norm : (P_H.map conjH.toMonoidHom).Normal :=
            Subgroup.Normal.map inferInstance conjH.toMonoidHom conjH.surjective
          exact ⟨conjH y, le_maxNormalPSubgroup _ hmap_p ⟨y, hy, rfl⟩, rfl⟩
        let S_p : Subgroup G := P_Gbar.comap πF
        have : S_p.Normal := Subgroup.Normal.comap hP_norm πF
        have hF_le_Sp : F ≤ S_p := fun x hx => by
          change πF x ∈ P_Gbar
          have hx1 : πF x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
          rw [hx1]; exact P_Gbar.one_mem
        have hSp_le_F2 : S_p ≤ F₂ := by
          rw [hF2_eq_comap]; exact Subgroup.comap_mono hP_le_H
        let F_Sp : Subgroup S_p := F.subgroupOf S_p
        have : F_Sp.Normal := Subgroup.Normal.subgroupOf inferInstance S_p
        -- S_p / F_Sp ≃* P_H ≃* H_K!
        let f_Sp : S_p →* P_H :=
          { toFun := fun s => ⟨⟨πF s.1, hP_le_H s.2⟩, by
              obtain ⟨y, hy, hys⟩ := s.2
              have : (⟨πF s.1, hP_le_H s.2⟩ : H) = y := Subtype.ext hys.symm
              exact this ▸ hy⟩
            map_one' := by ext; exact map_one πF
            map_mul' := fun x y => by ext; exact map_mul πF x.1 y.1 }
        have hf_Sp_surj : Function.Surjective f_Sp := by
          rintro ⟨y, hy⟩
          obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective F y.1
          refine ⟨⟨g, ⟨y, hy, hg.symm⟩⟩, Subtype.ext (Subtype.ext hg)⟩
        have hf_Sp_ker : f_Sp.ker = F_Sp := by
          ext s; simp only [MonoidHom.mem_ker, Subtype.ext_iff, f_Sp, MonoidHom.coe_mk, OneHom.coe_mk,
            Subgroup.coe_one]
          exact QuotientGroup.eq_one_iff s.1
        let eSp_PH : (S_p ⧸ F_Sp) ≃* P_H :=
          (QuotientGroup.quotientMulEquivOfEq hf_Sp_ker.symm).trans
            (QuotientGroup.quotientKerEquivOfSurjective f_Sp hf_Sp_surj)
        let eSp_HK : (S_p ⧸ F_Sp) ≃* H_K := eSp_PH.trans ePH
        have hSp_p : IsPGroup p (S_p ⧸ F_Sp) :=
          hHK_p.of_surjective eSp_HK.symm.toMonoidHom eSp_HK.symm.surjective
        -- Apply Frattini-Coprime-Fitting Engine + Lemma 3.2 (general branch)!
        obtain ⟨V, _, _, hV_prop, φ, hφ_inj, hlift⟩ :=
          fitting_p_action_on_coprime_frattini p S_p hF_le_Sp hSp_p
        obtain ⟨lam, hlam_dl⟩ := (lem_3_2_coprime_nc_proved p (S_p ⧸ F_Sp) V hSp_p hV_prop φ hφ_inj).1
        obtain ⟨θ, hθ_inert⟩ := hlift lam
        -- Let Lbar := normalClosure (charStabilizer φ lam) ◁ S_p ⧸ F_Sp: dl(Lbar) ≤ 3!
        set Lbar : Subgroup (S_p ⧸ F_Sp) := Subgroup.normalClosure (charStabilizer φ lam : Set (S_p ⧸ F_Sp))
        have : Lbar.Normal := Subgroup.normalClosure_normal
        have hLbar_dl : derivedLength Lbar ≤ 3 := by
          split_ifs at hlam_dl <;> omega
        -- Pick ψ ∈ Irr(S_p) lying over the 1-dim rep ρ_θ of F_Sp:
        -- by clifford_linear_eigenspace_supp, charSupp ψ ⊆ L := Lbar.comap (mk' F_Sp)!
        let ρ_θ : Representation ℂ F_Sp (Fin 1 → ℂ) := linearRep θ
        have hρ_θ_irr : ρ_θ.IsIrreducible := isIrreducible_linearRep θ
        obtain ⟨dS, ψ, hψ_irr, f_intS, hf_intS_ne⟩ := exists_irr_lying_over F_Sp ρ_θ hρ_θ_irr
        -- Build nonzero θ-eigenvector u₀ for ψ on F_Sp from the nonzero intertwining map f_intS : ψ|_{F_Sp} → ρ_θ!
        have hex_eig : ∃ u₀ : Fin dS → ℂ, u₀ ≠ 0 ∧ ∀ x : F_Sp, ψ x.1 u₀ = (θ x : ℂ) • u₀ := by
          let ψ_F : Representation ℂ F_Sp (Fin dS → ℂ) := ψ.comp F_Sp.subtype
          let K_sub : Subrepresentation ψ_F :=
            { toSubmodule := LinearMap.ker f_intS.toLinearMap
              apply_mem_toSubmodule := fun x v hv => by
                rw [LinearMap.mem_ker]
                have h1 := LinearMap.congr_fun (f_intS.isIntertwining' x) v
                simp only [LinearMap.comp_apply] at h1
                change f_intS.toLinearMap ((ψ.comp F_Sp.subtype) x v) = 0
                rw [h1, LinearMap.mem_ker.mp hv, map_zero] }
          obtain ⟨W_sub, hsup, hinf⟩ := exists_isCompl_subrepresentation ψ_F K_sub
          have hW_ne : W_sub.toSubmodule ≠ ⊥ := by
            intro hbot
            have hK_top : K_sub.toSubmodule = ⊤ := by rw [← hsup, hbot, sup_bot_eq]
            apply hf_intS_ne
            apply Representation.IntertwiningMap.ext
            apply LinearMap.ext
            intro v
            exact LinearMap.mem_ker.mp (hK_top.symm ▸ trivial : v ∈ K_sub.toSubmodule)
          obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := (Submodule.ne_bot_iff W_sub.toSubmodule).mp hW_ne
          refine ⟨u₀, hu₀_ne, fun x => ?_⟩
          have hdiff_W : ψ x.1 u₀ - (θ x : ℂ) • u₀ ∈ W_sub.toSubmodule :=
            W_sub.toSubmodule.sub_mem (W_sub.apply_mem_toSubmodule x hu₀_mem)
              (W_sub.toSubmodule.smul_mem _ hu₀_mem)
          have hdiff_K : ψ x.1 u₀ - (θ x : ℂ) • u₀ ∈ K_sub.toSubmodule := by
            rw [LinearMap.mem_ker, map_sub, map_smul]
            have h1 := LinearMap.congr_fun (f_intS.isIntertwining' x) u₀
            simp only [LinearMap.comp_apply] at h1
            change f_intS.toLinearMap ((ψ.comp F_Sp.subtype) x u₀) - (θ x : ℂ) • f_intS.toLinearMap u₀ = 0
            rw [h1]
            change ((θ x : ℂ) • LinearMap.id) (f_intS.toLinearMap u₀) - (θ x : ℂ) • f_intS.toLinearMap u₀ = 0
            simp
          have hbot : ψ x.1 u₀ - (θ x : ℂ) • u₀ ∈ K_sub.toSubmodule ⊓ W_sub.toSubmodule :=
            ⟨hdiff_K, hdiff_W⟩
          rw [hinf, Submodule.mem_bot] at hbot
          exact sub_eq_zero.mp hbot
        obtain ⟨u₀, hu₀_ne, hu₀_eig⟩ := hex_eig
        have hψ_supp := (clifford_linear_eigenspace_supp F_Sp θ ψ hψ_irr u₀ hu₀_ne hu₀_eig).2
        let L : Subgroup S_p := Lbar.comap (QuotientGroup.mk' F_Sp)
        have hψ_in_L : ∀ s : S_p, ψ.character s ≠ 0 → s ∈ L := fun s hs => by
          obtain ⟨q, hmem⟩ := hψ_supp s hs
          have hmem' : q.out⁻¹ * s * q.out ∈ (charStabilizer φ lam).comap (QuotientGroup.mk' F_Sp) :=
            hθ_inert ▸ hmem
          have h1 : QuotientGroup.mk' F_Sp (q.out⁻¹ * s * q.out) ∈ Lbar :=
            Subgroup.subset_normalClosure hmem'
          have h2 : QuotientGroup.mk' F_Sp q.out * QuotientGroup.mk' F_Sp (q.out⁻¹ * s * q.out) *
              (QuotientGroup.mk' F_Sp q.out)⁻¹ ∈ Lbar :=
            Subgroup.Normal.conj_mem inferInstance _ h1 (QuotientGroup.mk' F_Sp q.out)
          have h3 : QuotientGroup.mk' F_Sp q.out * QuotientGroup.mk' F_Sp (q.out⁻¹ * s * q.out) *
              (QuotientGroup.mk' F_Sp q.out)⁻¹ = QuotientGroup.mk' F_Sp s := by
            rw [← map_inv, ← map_mul, ← map_mul]; congr 1; group
          rwa [h3] at h2
        -- Now pick χ ∈ Irr(G) lying over ψ!
        obtain ⟨dG, χ, hχ_irr, f_intG, hf_intG_ne⟩ := exists_irr_lying_over S_p ψ hψ_irr
        have hcliffG := clifford_supp_subset S_p ψ hψ_irr χ hχ_irr f_intG hf_intG_ne
        -- Define G-conjugates of Lbar inside Q_p := S_p ⧸ F_Sp!
        -- CRUCIAL: F₂ = S_p ⊔ K_p acts on Q_p the SAME way S_p does (since K_H centralizes P_H!),
        -- so F₂ normalizes Lbar, hence Lbar has at most |G : F₂| ≤ B conjugates in Q_p!
        let conjQp (g : G) : MulAut (S_p ⧸ F_Sp) :=
          let conjSp : MulAut S_p :=
            { toFun := fun s => ⟨g * s.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance s.1 s.2 g⟩
              invFun := fun s => ⟨g⁻¹ * s.1 * g, by
                have := Subgroup.Normal.conj_mem inferInstance s.1 s.2 g⁻¹; rwa [inv_inv] at this⟩
              left_inv := fun s => by ext; simp [mul_assoc]
              right_inv := fun s => by ext; simp [mul_assoc]
              map_mul' := fun s₁ s₂ => by ext; simp [mul_assoc] }
          { toFun := QuotientGroup.map F_Sp F_Sp conjSp.toMonoidHom (fun s hs =>
              Subgroup.Normal.conj_mem (H := F) inferInstance s.1 hs g)
            invFun := QuotientGroup.map F_Sp F_Sp conjSp.symm.toMonoidHom (fun s hs => by
              have := Subgroup.Normal.conj_mem (H := F) inferInstance s.1 hs g⁻¹; rwa [inv_inv] at this)
            left_inv := fun q => by
              obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective F_Sp q
              change QuotientGroup.mk' F_Sp (conjSp.symm (conjSp s)) = QuotientGroup.mk' F_Sp s
              rw [conjSp.symm_apply_apply]
            right_inv := fun q => by
              obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective F_Sp q
              change QuotientGroup.mk' F_Sp (conjSp (conjSp.symm s)) = QuotientGroup.mk' F_Sp s
              rw [conjSp.apply_symm_apply]
            map_mul' := fun q₁ q₂ => map_mul _ q₁ q₂ }
        -- For every y ∈ F₂, conjQp y fixes Lbar (because πF y ∈ H = P_H ⊔ K_H, P_H normalizes Lbar, K_H centralizes P_H!)
        have hF2_fix_Lbar : ∀ (y : G), y ∈ F₂ → ∀ x ∈ Lbar, conjQp y x ∈ Lbar := by
          intro y hy x hx
          -- Show eSp_PH (conjQp y x) = a * eSp_PH x * a⁻¹ for some a ∈ P_H!
          have hyH : πF y ∈ H := by rw [hF2_eq_comap] at hy; exact hy
          have hy_sup : (⟨πF y, hyH⟩ : H) ∈ P_H ⊔ K_H := hPK_sup.symm ▸ trivial
          obtain ⟨a, ha, b, hb, hab⟩ := mem_sup_of_normal_right P_H K_H hy_sup
          obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective F_Sp x
          obtain ⟨sa, hsa⟩ := eSp_PH.surjective ⟨a, ha⟩
          have hconj_eq : conjQp y (QuotientGroup.mk' F_Sp s) = sa * QuotientGroup.mk' F_Sp s * sa⁻¹ := by
            apply eSp_PH.injective
            rw [map_mul, map_mul, map_inv, hsa]
            apply Subtype.ext; apply Subtype.ext
            change πF (y * s.1 * y⁻¹) = a.1 * πF s.1 * a.1⁻¹
            have hy_eq : πF y = a.1 * b.1 := (congr_arg Subtype.val hab).symm
            have hb_comm : b.1 * πF s.1 = πF s.1 * b.1 := by
              have hs_in_PH : (⟨πF s.1, hP_le_H s.2⟩ : H) ∈ P_H := (eSp_PH (QuotientGroup.mk' F_Sp s)).2
              exact (congr_arg Subtype.val (hPK_comm _ hs_in_PH b hb)).symm
            rw [map_mul, map_mul, map_inv, hy_eq]
            calc a.1 * b.1 * πF s.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * πF s.1) * b.1⁻¹ * a.1⁻¹ := by group
              _ = a.1 * (πF s.1 * b.1) * b.1⁻¹ * a.1⁻¹ := by rw [hb_comm]
              _ = a.1 * πF s.1 * a.1⁻¹ := by group
          rw [hconj_eq]
          exact Subgroup.Normal.conj_mem inferInstance _ hx sa
        -- Case split on Lbar.index ≤ 2 * B vs 2 * B < Lbar.index!
        have : Group.IsNilpotent (S_p ⧸ F_Sp) := hSp_p.isNilpotent
        have : Group.IsSolvable (S_p ⧸ F_Sp) := inferInstance
        have : Group.IsNilpotent H_K := hHK_p.isNilpotent
        have : Group.IsSolvable H_K := inferInstance
        have hdl_eq : derivedLength H_K = derivedLength (S_p ⧸ F_Sp) :=
          le_antisymm (derivedLength_le_of_injective eSp_HK.symm.toMonoidHom eSp_HK.symm.injective)
            (derivedLength_le_of_injective eSp_HK.toMonoidHom eSp_HK.injective)
        rw [hdl_eq]
        by_cases hidx_small : Lbar.index ≤ 2 * B
        · -- Subcase A: |Q_p : Lbar| ≤ 2 * B ⇒ dl(Q_p) ≤ dl(Lbar) + log₂(2*B) + 1 ≤ D₀!
          have h1 := derivedLength_extension_le Lbar
          have h2 : derivedLength ((S_p ⧸ F_Sp) ⧸ Lbar) ≤ Nat.log 2 (Nat.card ((S_p ⧸ F_Sp) ⧸ Lbar)) :=
            derivedLength_le_log2_card
          have h3 : Nat.card ((S_p ⧸ F_Sp) ⧸ Lbar) ≤ 2 * B := by
            rw [← Subgroup.index_eq_card]; exact hidx_small
          have h4 : Nat.log 2 (Nat.card ((S_p ⧸ F_Sp) ⧸ Lbar)) ≤ Nat.log 2 (2 * B) :=
            Nat.log_mono_right h3
          have hD0_ge : 3 + Nat.log 2 (2 * B) + 1 ≤ D₀ :=
            le_trans (le_max_left _ _) (le_max_right 1 _)
          omega
        · -- Subcase B: 2 * B < Lbar.index ⇒ union of the ≤ B conjugates of Lbar covers < 1/2 of Q_p!
          push Not at hidx_small
          have : Fintype (S_p ⧸ F_Sp) := Fintype.ofFinite _
          have : Fintype (G ⧸ F₂) := Fintype.ofFinite _
          let Lbar_q (q : G ⧸ F₂) : Subgroup (S_p ⧸ F_Sp) := Lbar.map (conjQp q.out).toMonoidHom
          let U_fin : Finset (S_p ⧸ F_Sp) :=
            Finset.univ.biUnion (fun q : G ⧸ F₂ => Finset.univ.filter (fun x => x ∈ Lbar_q q))
          have hU_card : 2 * U_fin.card < Nat.card (S_p ⧸ F_Sp) := by
            have h1 : U_fin.card ≤ B * Nat.card Lbar := by
              calc U_fin.card
                  ≤ ∑ q : G ⧸ F₂, (Finset.univ.filter (fun x : S_p ⧸ F_Sp => x ∈ Lbar_q q)).card :=
                    Finset.card_biUnion_le
                _ = ∑ q : G ⧸ F₂, Nat.card (Lbar_q q) := by
                    refine Finset.sum_congr rfl fun q _ => ?_
                    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
                _ = ∑ _q : G ⧸ F₂, Nat.card Lbar := by
                    refine Finset.sum_congr rfl fun q _ =>
                      Nat.card_congr (Subgroup.equivMapOfInjective Lbar (conjQp q.out).toMonoidHom (conjQp q.out).injective).symm
                _ = Fintype.card (G ⧸ F₂) * Nat.card Lbar := by simp
                _ = F₂.index * Nat.card Lbar := by rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
                _ ≤ B * Nat.card Lbar := Nat.mul_le_mul_right _ hF2_idx
            have hLbar_mul : Nat.card Lbar * Lbar.index = Nat.card (S_p ⧸ F_Sp) :=
              Subgroup.card_mul_index Lbar
            have hLpos : 0 < Nat.card Lbar := Nat.card_pos
            nlinarith
          let Z_fin : Finset (S_p ⧸ F_Sp) := Finset.univ \ U_fin
          have hZ_gt_half : Nat.card (S_p ⧸ F_Sp) < 2 * Z_fin.card := by
            have h1 : Z_fin.card + U_fin.card = Nat.card (S_p ⧸ F_Sp) := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ← Nat.card_eq_fintype_card]
              have hle : U_fin.card ≤ Nat.card (S_p ⧸ F_Sp) := by omega
              omega
            omega
          -- Every x ∈ Z_fin lifts to s ∈ S_p with χ.character s.1 = 0!
          have hZ_zero : ∀ x ∈ Z_fin, ∀ s : S_p, QuotientGroup.mk' F_Sp s = x → χ.character s.1 = 0 := by
            intro x hxZ s hsx
            by_contra hne
            obtain ⟨qS, hψ_ne⟩ := hcliffG s hne
            have hs'_in_L : (⟨qS.out⁻¹ * s.1 * qS.out, by simpa using Subgroup.Normal.conj_mem inferInstance s.1 s.2 qS.out⁻¹⟩ : S_p) ∈ L :=
              hψ_in_L _ hψ_ne
            -- Write qS.out = qF2.out * y with y ∈ F₂!
            let qF2 : G ⧸ F₂ := QuotientGroup.mk qS.out
            have hqF2_out : (qF2.out : G ⧸ F₂) = qF2 := QuotientGroup.out_eq' qF2
            have hyF2 : qF2.out⁻¹ * qS.out ∈ F₂ := QuotientGroup.eq.mp hqF2_out
            -- Show x = conjQp qF2.out (conjQp y (mk' F_Sp s')) ∈ Lbar_q qF2!
            have hx_in_Lq : x ∈ Lbar_q qF2 := by
              let z := QuotientGroup.mk' F_Sp ⟨qS.out⁻¹ * s.1 * qS.out,
                by simpa using Subgroup.Normal.conj_mem inferInstance s.1 s.2 qS.out⁻¹⟩
              have hz_L : z ∈ Lbar := hs'_in_L
              have hyz_L : conjQp (qF2.out⁻¹ * qS.out) z ∈ Lbar := hF2_fix_Lbar _ hyF2 z hz_L
              refine ⟨conjQp (qF2.out⁻¹ * qS.out) z, hyz_L, ?_⟩
              rw [← hsx]
              change QuotientGroup.mk' F_Sp ⟨qF2.out * ((qF2.out⁻¹ * qS.out) * (qS.out⁻¹ * s.1 * qS.out) * (qF2.out⁻¹ * qS.out)⁻¹) * qF2.out⁻¹, _⟩ =
                QuotientGroup.mk' F_Sp s
              congr 1; ext; change qF2.out * ((qF2.out⁻¹ * qS.out) * (qS.out⁻¹ * s.1 * qS.out) * (qF2.out⁻¹ * qS.out)⁻¹) * qF2.out⁻¹ = s.1
              group
            have hxU : x ∈ U_fin := Finset.mem_biUnion.mpr ⟨qF2, Finset.mem_univ qF2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_in_Lq⟩⟩
            exact (Finset.mem_sdiff.mp hxZ).2 hxU
          -- Z_fin is covered by ≤ B * m conjugacy classes of Q_p = S_p ⧸ F_Sp!
          have : Fintype (ConjClasses (S_p ⧸ F_Sp)) := Fintype.ofFinite _
          have : Fintype (ConjClasses G) := Fintype.ofFinite _
          let zeroG : Finset (ConjClasses G) :=
            Finset.univ.filter (fun c => ∀ g : G, ConjClasses.mk g = c → χ.character g = 0)
          have hzeroG_card : zeroG.card ≤ m := by
            have h1 : zeroG.card = charZeroClassCount χ.character := by
              unfold charZeroClassCount
              rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
            rw [h1]
            exact le_trans (le_maxCharZeros_of_isIrrChar ⟨dG, χ, hχ_irr, rfl⟩) hm
          let classesOfG (cl : ConjClasses G) : Finset (ConjClasses (S_p ⧸ F_Sp)) :=
            Finset.univ.filter (fun c : ConjClasses (S_p ⧸ F_Sp) =>
              ∃ s : S_p, ConjClasses.mk (QuotientGroup.mk' F_Sp s) = c ∧ ConjClasses.mk s.1 = cl)
          -- Each G-class cl yields at most B conjugacy classes in Q_p (since F₂ acts on Q_p as inner automorphisms of Q_p!)
          have hclasses_le : ∀ cl : ConjClasses G, (classesOfG cl).card ≤ B := by
            intro cl
            by_cases hne : (classesOfG cl).Nonempty
            · obtain ⟨c0, hc0⟩ := hne
              obtain ⟨s0, _, hs0_cl⟩ := (Finset.mem_filter.mp hc0).2
              let f_q : (G ⧸ F₂) → ConjClasses (S_p ⧸ F_Sp) := fun q =>
                ConjClasses.mk (conjQp q.out⁻¹ (QuotientGroup.mk' F_Sp s0))
              have hsub : classesOfG cl ⊆ Finset.univ.image f_q := by
                intro c hc
                obtain ⟨s, rfl, hs_cl⟩ := (Finset.mem_filter.mp hc).2
                obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hs0_cl.trans hs_cl.symm))
                let q : G ⧸ F₂ := QuotientGroup.mk g⁻¹
                have hq_out : (q.out : G ⧸ F₂) = q := QuotientGroup.out_eq' q
                have hyF2 : g * q.out ∈ F₂ := by
                  have h1 : q.out⁻¹ * g⁻¹ ∈ F₂ := QuotientGroup.eq.mp hq_out
                  have h2 := F₂.inv_mem h1
                  simpa [mul_inv_rev] using h2
                -- conjQp (g * q.out) acts on Q_p by conjugation by some element sa ∈ Q_p!
                have hyH : πF (g * q.out) ∈ H := by
                  change g * q.out ∈ H.comap πF
                  exact hF2_eq_comap ▸ hyF2
                have hy_sup : (⟨πF (g * q.out), hyH⟩ : H) ∈ P_H ⊔ K_H := hPK_sup.symm ▸ trivial
                obtain ⟨a, ha, b, hb, hab⟩ := mem_sup_of_normal_right P_H K_H hy_sup
                obtain ⟨sa, hsa⟩ := eSp_PH.surjective ⟨a, ha⟩
                rw [Finset.mem_image]
                refine ⟨q, Finset.mem_univ q, ?_⟩
                change ConjClasses.mk (conjQp q.out⁻¹ (QuotientGroup.mk' F_Sp s0)) =
                  ConjClasses.mk (QuotientGroup.mk' F_Sp s)
                rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
                refine ⟨sa, ?_⟩
                apply eSp_PH.injective
                rw [map_mul, map_mul, map_inv, hsa]
                apply Subtype.ext; apply Subtype.ext
                have hval_s0 : (eSp_PH (conjQp q.out⁻¹ (QuotientGroup.mk' F_Sp s0))).1.1 =
                    πF (q.out⁻¹ * s0.1 * q.out) := by
                  change πF (q.out⁻¹ * s0.1 * (q.out⁻¹)⁻¹) = _
                  rw [inv_inv]
                simp only [Subgroup.coe_mul, Subgroup.coe_inv, hval_s0]
                change a.1 * πF (q.out⁻¹ * s0.1 * q.out) * a.1⁻¹ = πF s.1
                have hy_eq : πF (g * q.out) = a.1 * b.1 := (congr_arg Subtype.val hab).symm
                have hb_comm : b.1 * πF (q.out⁻¹ * s0.1 * q.out) = πF (q.out⁻¹ * s0.1 * q.out) * b.1 := by
                  let sq : S_p := ⟨q.out⁻¹ * s0.1 * q.out, by
                    have := Subgroup.Normal.conj_mem inferInstance s0.1 s0.2 q.out⁻¹; rwa [inv_inv] at this⟩
                  have hsq_PH : (⟨πF sq.1, hP_le_H sq.2⟩ : H) ∈ P_H := (eSp_PH (QuotientGroup.mk' F_Sp sq)).2
                  exact (congr_arg Subtype.val (hPK_comm _ hsq_PH b hb)).symm
                have hg_eq : s.1 = (g * q.out) * (q.out⁻¹ * s0.1 * q.out) * (g * q.out)⁻¹ := by
                  rw [← hg]; group
                conv_rhs => rw [hg_eq, map_mul, map_mul, map_inv, hy_eq]
                calc a.1 * πF (q.out⁻¹ * s0.1 * q.out) * a.1⁻¹
                    = a.1 * (πF (q.out⁻¹ * s0.1 * q.out) * b.1) * b.1⁻¹ * a.1⁻¹ := by group
                  _ = a.1 * (b.1 * πF (q.out⁻¹ * s0.1 * q.out)) * b.1⁻¹ * a.1⁻¹ := by rw [hb_comm]
                  _ = a.1 * b.1 * πF (q.out⁻¹ * s0.1 * q.out) * (a.1 * b.1)⁻¹ := by group
              calc (classesOfG cl).card ≤ (Finset.univ.image f_q).card := Finset.card_le_card hsub
                _ ≤ Fintype.card (G ⧸ F₂) := Finset.card_image_le
                _ = F₂.index := by rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
                _ ≤ B := hF2_idx
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
          let C_fin : Finset (ConjClasses (S_p ⧸ F_Sp)) := zeroG.biUnion classesOfG
          have hC_card : C_fin.card ≤ B * m := by
            calc C_fin.card ≤ ∑ cl ∈ zeroG, (classesOfG cl).card := Finset.card_biUnion_le
              _ ≤ ∑ _cl ∈ zeroG, B := Finset.sum_le_sum fun cl _ => hclasses_le cl
              _ = zeroG.card * B := by simp
              _ = B * zeroG.card := mul_comm _ _
              _ ≤ B * m := Nat.mul_le_mul_left B hzeroG_card
          have hZ_pos : 0 < Z_fin.card := by
            have := Nat.card_pos (α := S_p ⧸ F_Sp); omega
          have hcover : ∀ x ∈ Z_fin, ConjClasses.mk x ∈ C_fin := fun x hx => by
            obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective F_Sp x
            have hχ0 := hZ_zero (QuotientGroup.mk' F_Sp s) hx s rfl
            rw [Finset.mem_biUnion]
            refine ⟨ConjClasses.mk s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun g hg => ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, rfl, rfl⟩⟩⟩
            obtain ⟨h, hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hg.symm)
            have hchar := χ.char_conj s.1 h
            rw [hh] at hchar; exact hchar.trans hχ0
          -- Pigeonhole gives x ∈ Q_p with |C_{Q_p}(x)| < 2 * B * m!
          obtain ⟨_, x, _, hx_cent⟩ := exists_small_centralizer_of_class_cover Z_fin C_fin hcover hZ_gt_half
          have hcent_le : Nat.card (Subgroup.centralizer ({x} : Set (S_p ⧸ F_Sp))) ≤ max 1 (2 * B * m) := by
            have h2 : Nat.card (Subgroup.centralizer ({x} : Set (S_p ⧸ F_Sp))) ≤ 2 * B * m := by
              have hle : 2 * C_fin.card ≤ 2 * B * m := by
                have := Nat.mul_le_mul_left 2 hC_card
                linarith
              omega
            exact le_trans h2 (le_max_right 1 _)
          -- Apply (P2) Shalev-JZ!
          have hsh := hD_Sh p (S_p ⧸ F_Sp) hSp_p (max 1 (2 * B * m)) (le_max_left 1 _) ⟨x, hcent_le⟩
          exact le_trans hsh (le_trans (le_max_right _ _) (le_max_right 1 _))
      -- Step 3: Apply Lemma 3.4(2) + (P3) Isaacs-Passman + normalCore on H_K ◁ Gbar ⧸ K_Gbar!
      have hb_HK : maxCharDeg H_K ≤ F_D0 B m :=
        hF_D0 p (Gbar ⧸ K_Gbar) H_K hHK_p hHK_dl B m hHK_idx hm_K
      obtain ⟨A_HK, hA_HK_comm, hA_HK_idx⟩ := hP3 H_K hHK_p.isNilpotent
      have hA_HK_idx_le : A_HK.index ≤ (F_D0 B m) ^ 4 :=
        le_trans hA_HK_idx (Nat.pow_le_pow_left hb_HK 4)
      -- Take normalCore of A_HK.map H_K.subtype in Gbar ⧸ K_Gbar!
      let A_sub : Subgroup (Gbar ⧸ K_Gbar) := A_HK.map H_K.subtype
      have hA_sub_le : A_sub ≤ H_K := Subgroup.map_subtype_le A_HK
      have hA_sub_idx : A_sub.index ≤ B * (F_D0 B m) ^ 4 := by
        rw [← Subgroup.relIndex_mul_index hA_sub_le, Subgroup.relIndex, subgroupOf_map_subtype_eq, mul_comm]
        exact Nat.mul_le_mul hHK_idx hA_HK_idx_le
      let C_core : Subgroup (Gbar ⧸ K_Gbar) := A_sub.normalCore
      have : C_core.Normal := A_sub.normalCore_normal
      have hC_core_le_A : C_core ≤ A_sub := A_sub.normalCore_le
      have hC_core_le_HK : C_core ≤ H_K := hC_core_le_A.trans hA_sub_le
      have hC_core_idx : C_core.index ≤ K_max :=
        le_trans (index_normalCore_le_factorial A_sub) (Nat.factorial_le hA_sub_idx)
      -- Pull C_core back along ePH : P_H ≃* H_K to C ≤ P_H ≤ H!
      let C_PH : Subgroup P_H := (C_core.subgroupOf H_K).comap ePH.toMonoidHom
      let C : Subgroup H := C_PH.map P_H.subtype
      refine ⟨hp_le, C, Subgroup.map_subtype_le C_PH, ?_, ?_, ?_⟩
      · -- (C.map H.subtype) is normal in Gbar!
        -- Notice C.map H.subtype = P_Gbar ⊓ C_core.comap πK!
        let P_Gbar : Subgroup Gbar := P_H.map H.subtype
        have hP_norm : P_Gbar.Normal := by
          refine ⟨fun x hx g => ?_⟩
          obtain ⟨y, hy, rfl⟩ := hx
          let conjH : MulAut H :=
            { toFun := fun u => ⟨g * u.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⟩
              invFun := fun u => ⟨g⁻¹ * u.1 * g, by
                have := Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⁻¹; rwa [inv_inv] at this⟩
              left_inv := fun u => by ext; simp [mul_assoc]
              right_inv := fun u => by ext; simp [mul_assoc]
              map_mul' := fun u v => by ext; simp [mul_assoc] }
          have hmap_p : IsPGroup p (P_H.map conjH.toMonoidHom) :=
            (maxNormalPSubgroup_isPGroup p).map conjH.toMonoidHom
          have hmap_norm : (P_H.map conjH.toMonoidHom).Normal :=
            Subgroup.Normal.map inferInstance conjH.toMonoidHom conjH.surjective
          exact ⟨conjH y, le_maxNormalPSubgroup _ hmap_p ⟨y, hy, rfl⟩, rfl⟩
        have hC_eq : C.map H.subtype = P_Gbar ⊓ C_core.comap πK := by
          ext g
          simp only [C, Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_comap, P_Gbar]
          constructor
          · rintro ⟨_, ⟨⟨u, huP⟩, huC, rfl⟩, rfl⟩
            exact ⟨⟨u, huP, rfl⟩, huC⟩
          · rintro ⟨⟨u, huP, rfl⟩, huC⟩
            exact ⟨u, ⟨⟨u, huP⟩, huC, rfl⟩, rfl⟩
        rw [hC_eq]
        have : P_Gbar.Normal := hP_norm
        have : (C_core.comap πK).Normal := Subgroup.Normal.comap inferInstance πK
        infer_instance
      · -- C is abelian (embeds via ePH into A_HK)!
        let f_C : C →* A_HK :=
          { toFun := fun x =>
              let y : P_H := ⟨x.1, Subgroup.map_subtype_le C_PH x.2⟩
              have hy_A : (ePH y).1 ∈ A_sub := hC_core_le_A (by
                obtain ⟨z, hz, hzx⟩ := x.2
                have : y = z := Subtype.ext hzx.symm
                exact this ▸ hz)
              ⟨ePH y, by
                obtain ⟨a, ha, haeq⟩ := hy_A
                have : ePH y = a := Subtype.ext haeq.symm
                exact this ▸ ha⟩
            map_one' := by ext; exact congr_arg Subtype.val (map_one ePH)
            map_mul' := fun x y => by
              ext; exact congr_arg Subtype.val (map_mul ePH ⟨x.1, Subgroup.map_subtype_le C_PH x.2⟩
                ⟨y.1, Subgroup.map_subtype_le C_PH y.2⟩) }
        have hf_C_inj : Function.Injective f_C := fun x₁ x₂ h => by
          have h1 : ePH ⟨x₁.1, Subgroup.map_subtype_le C_PH x₁.2⟩ =
              ePH ⟨x₂.1, Subgroup.map_subtype_le C_PH x₂.2⟩ := congr_arg Subtype.val h
          exact Subtype.ext (congr_arg (Subtype.val : P_H → H) (ePH.injective h1))
        exact ⟨⟨fun x y => hf_C_inj (by rw [map_mul, map_mul]; exact hA_HK_comm.is_comm.comm _ _)⟩⟩
      · -- C.relIndex P_H = C_PH.index = (C_core.subgroupOf H_K).index ≤ C_core.index ≤ K_max!
        rw [Subgroup.relIndex, subgroupOf_map_subtype_eq]
        have h1 : C_PH.index = (C_core.subgroupOf H_K).index :=
          Subgroup.index_comap_of_surjective _ ePH.surjective
        have h2 : (C_core.subgroupOf H_K).index ≤ C_core.index := by
          have hmul := Subgroup.relIndex_mul_index hC_core_le_HK
          have := subgroup_index_pos H_K
          change C_core.relIndex H_K ≤ C_core.index
          nlinarith
        rw [h1]; exact le_trans h2 hC_core_idx)
  -- Pull Abar ◁ Gbar back to M := Abar.comap πF ◁ G!
  let M : Subgroup G := Abar.comap πF
  have : M.Normal := Subgroup.Normal.comap hAbar_norm πF
  have hF_le_M : F ≤ M := fun x hx => by
    change πF x ∈ Abar
    have hx1 : πF x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [hx1]; exact Abar.one_mem
  have hM_idx : M.index ≤ B'' := by
    have h1 : M.index = Abar.index := Subgroup.index_comap_of_surjective Abar (QuotientGroup.mk'_surjective F)
    have h2 : Abar.index = Abar.relIndex H * H.index := (Subgroup.relIndex_mul_index hAbar_le_H).symm
    rw [h1, h2, mul_comm]
    exact Nat.mul_le_mul hH_idx hAbar_rel
  -- M ⧸ F.subgroupOf M ≃* Abar is ABELIAN!
  have hM_ab : IsMulCommutative (M ⧸ F.subgroupOf M) := by
    let f_M : M →* Abar :=
      { toFun := fun x => ⟨πF x.1, x.2⟩
        map_one' := by ext; exact map_one πF
        map_mul' := fun x y => by ext; exact map_mul πF x.1 y.1 }
    have hf_M_ker : f_M.ker = F.subgroupOf M := by
      ext x; simp only [MonoidHom.mem_ker, Subtype.ext_iff, f_M, MonoidHom.coe_mk, OneHom.coe_mk,
        Subgroup.coe_one]
      exact QuotientGroup.eq_one_iff x.1
    let φ_M : (M ⧸ F.subgroupOf M) →* Abar :=
      QuotientGroup.lift (F.subgroupOf M) f_M (fun x hx => hf_M_ker.symm ▸ hx)
    have hφ_M_inj : Function.Injective φ_M := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ q
      exact (QuotientGroup.eq_one_iff x).mpr (hf_M_ker ▸ hq)
    exact ⟨⟨fun x y => hφ_M_inj (by rw [map_mul, map_mul]; exact hAbar_comm.is_comm.comm _ _)⟩⟩
  -- Apply Lemma 3.6 (abelian collapse) to M ◁ G!
  have hMF_rel : F.relIndex M ≤ (B'' * m + 1) ^ (B'' * m + 1) :=
    lem_3_6_abelian_collapse_proved G M hF_le_M hM_ab B'' m hM_idx hm
  rw [← Subgroup.relIndex_mul_index hF_le_M, mul_comm]
  exact Nat.mul_le_mul hM_idx hMF_rel

/-! ### Section 7: Theorems 1.1, 1.3(a), and Remark 1.4 / Conjecture 6.1 Equivalences -/

/-- Theorem 1.1 (Proof of Part I):
given published inputs `(P1)` Moreto (2021, Thm. A), `(P2)` Shalev (1993) / Jaikin-Zapirain (2000),
and `(P3)` Isaacs--Passman (1964) / Isaacs (1976, Thm. 12.26), there exists a function
`f₁ : ℕ → ℕ` such that `|G : F(G)| ≤ f₁(m(G))` for every finite group `G`. -/
theorem thm_1_1_part1_proved
    (hP1 : MoretoF8BoundProp) (hP2 : ShalevJZProp) (hP3 : IsaacsPassmanProp) :
    ∃ f₁ : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
      (fittingSubgroup G).index ≤ f₁ (maxCharZeros G) := by
  obtain ⟨B₈, hB₈⟩ := hP1
  -- One-step descent function step : (ℕ → ℕ) → (ℕ → ℕ) reducing F_{k+2} bound to F_{k+1} bound!
  have hstep : ∀ (f : ℕ → ℕ), ∃ f' : ℕ → ℕ, ∀ (k : ℕ) (G : Type) [Group G] [Finite G],
      (upperFittingSeries G (k + 2)).index ≤ f (maxCharZeros G) →
      (upperFittingSeries G (k + 1)).index ≤ f' (maxCharZeros G) := by
    intro f
    have hB' : ∀ m : ℕ, ∃ B' : ℕ, ∀ (H : Type) [Group H] [Finite H],
        maxCharZeros H ≤ m → (upperFittingSeries H 2).index ≤ max 1 (f m) →
        (fittingSubgroup H).index ≤ B' := fun m =>
      prop_3_7_descent_proved hP2 hP3 (max 1 (f m)) m (le_max_left 1 _)
    choose f' hf' using hB'
    refine ⟨f', fun k G _ _ hk2 => ?_⟩
    set Q := G ⧸ upperFittingSeries G k
    have hmQ : maxCharZeros Q ≤ maxCharZeros G :=
      eq_2_1_quotient_mono_proved G (upperFittingSeries G k)
    have hQ2 : (upperFittingSeries Q 2).index ≤ max 1 (f (maxCharZeros G)) := by
      rw [upperFittingSeries_quotient_index_two G k]
      exact le_trans hk2 (le_max_right 1 _)
    have hQ1 := hf' (maxCharZeros G) Q hmQ hQ2
    rwa [upperFittingSeries_quotient_index_one G k] at hQ1
  -- Iterate 7 times from k = 8 down to k = 1!
  obtain ⟨B₇, hB₇⟩ := hstep B₈
  obtain ⟨B₆, hB₆⟩ := hstep B₇
  obtain ⟨B₅, hB₅⟩ := hstep B₆
  obtain ⟨B₄, hB₄⟩ := hstep B₅
  obtain ⟨B₃, hB₃⟩ := hstep B₄
  obtain ⟨B₂, hB₂⟩ := hstep B₃
  obtain ⟨B₁, hB₁⟩ := hstep B₂
  refine ⟨B₁, fun G _ _ => ?_⟩
  rw [← upperFittingSeries_one G]
  exact hB₁ 0 G (hB₂ 1 G (hB₃ 2 G (hB₄ 3 G (hB₅ 4 G (hB₆ 5 G (hB₇ 6 G (hB₈ G)))))))

/-- Theorem 1.3(a) (Normal-abelian index bound at bounded derived length):
for every `d : ℕ`, there exists `f₂ : ℕ → ℕ` such that every finite group `G`
with `dl(F(G)) ≤ d` contains a normal abelian subgroup `A ◁ G` (`A ≤ F(G)`)
of index `|G : A| ≤ f₂(m(G))`. -/
theorem thm_1_3a_normal_abelian_index_proved
    (hP1 : MoretoF8BoundProp) (hP2 : ShalevJZProp) (hP3 : IsaacsPassmanProp) (d : ℕ) :
    ∃ f₂ : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
      derivedLength (fittingSubgroup G) ≤ d →
      ∃ A : Subgroup G, A.Normal ∧ A ≤ fittingSubgroup G ∧
        IsMulCommutative A ∧ A.index ≤ f₂ (maxCharZeros G) := by
  obtain ⟨f₁, hf₁⟩ := thm_1_1_part1_proved hP1 hP2 hP3
  obtain ⟨F_d, hF_d⟩ := lem_3_4_bdl_general_proved hP3 (max 1 d) (le_max_left 1 d)
  let f₂ : ℕ → ℕ := fun m =>
    let B := f₁ m
    let P_max := max (2 * B) (2 * B * m)
    let K_max := (B * (F_d B m) ^ 4).factorial
    B * (max 1 K_max) ^ P_max
  refine ⟨f₂, fun G _ _ hdl => ?_⟩
  set m := maxCharZeros G
  set B := f₁ m
  set F := fittingSubgroup G
  have : Group.IsNilpotent F := fittingSubgroup_isNilpotent
  have : Group.IsSolvable F := inferInstance
  have hF_idx : F.index ≤ B := hf₁ G
  let P_max := max (2 * B) (2 * B * m)
  let K_max := (B * (F_d B m) ^ 4).factorial
  obtain ⟨A, hA_norm, hA_le_F, hA_comm, hA_rel⟩ :=
    nilpotent_normal_abelian_combine (G := G) F P_max K_max (fun p _ hnonab => by
      have hp : p.Prime := (inferInstance : Fact p.Prime).out
      let P_F : Subgroup F := maxNormalPSubgroup F p
      let K_F : Subgroup F := maxNormalP'Subgroup F p
      obtain ⟨hPK_sup, hPK_inf, _⟩ := nilpotent_split_p_p' (F := F) p
      let K_G : Subgroup G := K_F.map F.subtype
      have hK_le_F : K_G ≤ F := Subgroup.map_subtype_le K_F
      have hK_norm : K_G.Normal := by
        refine ⟨fun x hx g => ?_⟩
        obtain ⟨y, hy, rfl⟩ := hx
        let conjF : MulAut F :=
          { toFun := fun u => ⟨g * u.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⟩
            invFun := fun u => ⟨g⁻¹ * u.1 * g, by
              have := Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⁻¹; rwa [inv_inv] at this⟩
            left_inv := fun u => by ext; simp [mul_assoc]
            right_inv := fun u => by ext; simp [mul_assoc]
            map_mul' := fun u v => by ext; simp [mul_assoc] }
        have hmap_cop : Nat.Coprime (Nat.card (K_F.map conjF.toMonoidHom)) p := by
          have heq : Nat.card (K_F.map conjF.toMonoidHom) = Nat.card K_F :=
            Nat.card_congr (Subgroup.equivMapOfInjective K_F conjF.toMonoidHom conjF.injective).symm
          rw [heq]; exact maxNormalP'Subgroup_coprime p
        have hmap_norm : (K_F.map conjF.toMonoidHom).Normal :=
          Subgroup.Normal.map inferInstance conjF.toMonoidHom conjF.surjective
        exact ⟨conjF y, le_maxNormalP'Subgroup _ hmap_cop ⟨y, hy, rfl⟩, rfl⟩
      have : K_G.Normal := hK_norm
      let πK := QuotientGroup.mk' K_G
      let F_K : Subgroup (G ⧸ K_G) := F.map πK
      have : F_K.Normal := Subgroup.Normal.map inferInstance πK (QuotientGroup.mk'_surjective K_G)
      let f_PF : P_F →* F_K :=
        { toFun := fun x => ⟨πK x.1.1, ⟨x.1.1, x.1.2, rfl⟩⟩
          map_one' := by ext; simp
          map_mul' := fun x y => by ext; simp }
      have hf_PF_bij : Function.Bijective f_PF := by
        constructor
        · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          intro x hx
          have hxK : x.1.1 ∈ K_G := (QuotientGroup.eq_one_iff x.1.1).mp (congr_arg Subtype.val hx)
          obtain ⟨y, hy, hyx⟩ := hxK
          have hxKF : x.1 ∈ K_F := (Subtype.ext hyx : y = x.1) ▸ hy
          have hbot : x.1 ∈ P_F ⊓ K_F := ⟨x.2, hxKF⟩
          rw [hPK_inf, Subgroup.mem_bot] at hbot
          exact Subtype.ext hbot
        · rintro ⟨q, x, hxF, rfl⟩
          have hx_sup : (⟨x, hxF⟩ : F) ∈ P_F ⊔ K_F := hPK_sup.symm ▸ trivial
          obtain ⟨a, ha, b, hb, hab⟩ := mem_sup_of_normal_right P_F K_F hx_sup
          refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
          have hx_eq : x = a.1 * b.1 := (congr_arg Subtype.val hab).symm
          change πK a.1 = πK x
          have hb1 : πK b.1 = 1 := (QuotientGroup.eq_one_iff b.1).mpr ⟨b, hb, rfl⟩
          rw [hx_eq, map_mul, hb1, mul_one]
      let ePF : P_F ≃* F_K := MulEquiv.ofBijective f_PF hf_PF_bij
      have hFK_p : IsPGroup p F_K :=
        (maxNormalPSubgroup_isPGroup p).of_surjective ePF.toMonoidHom ePF.surjective
      have hFK_nonab : ¬ IsMulCommutative F_K := fun hcomm => hnonab
        ⟨⟨fun x y => ePF.injective (by rw [map_mul, map_mul]; exact hcomm.is_comm.comm _ _)⟩⟩
      have hFK_idx : F_K.index ≤ B := by
        have hcomap : F_K.comap πK = F := by
          ext g; simp only [Subgroup.mem_comap, F_K, Subgroup.mem_map]
          constructor
          · rintro ⟨x, hxF, hgx⟩
            have hmem : x⁻¹ * g ∈ K_G := by
              rw [← QuotientGroup.eq_one_iff]; change πK (x⁻¹ * g) = 1
              rw [map_mul, map_inv, hgx, inv_mul_cancel]
            have : g = x * (x⁻¹ * g) := by group
            rw [this]; exact F.mul_mem hxF (hK_le_F hmem)
          · intro hg; exact ⟨g, hg, rfl⟩
        rw [← Subgroup.index_comap_of_surjective F_K (QuotientGroup.mk'_surjective K_G), hcomap]
        exact hF_idx
      have hm_K : maxCharZeros (G ⧸ K_G) ≤ m := eq_2_1_quotient_mono_proved G K_G
      have hp_le : p ≤ P_max := lem_3_5_prime_bound_proved p (G ⧸ K_G) F_K hFK_p hFK_nonab B m hFK_idx hm_K
      have hFK_dl : derivedLength F_K ≤ max 1 d := by
        have h1 : derivedLength F_K ≤ derivedLength P_F :=
          derivedLength_le_of_injective ePF.symm.toMonoidHom ePF.symm.injective
        have h2 : derivedLength P_F ≤ derivedLength F :=
          derivedLength_le_of_injective P_F.subtype Subtype.val_injective
        exact le_trans (le_trans h1 h2) (le_trans hdl (le_max_right 1 d))
      have hb_FK : maxCharDeg F_K ≤ F_d B m :=
        hF_d p (G ⧸ K_G) F_K hFK_p hFK_dl B m hFK_idx hm_K
      obtain ⟨A_FK, hA_FK_comm, hA_FK_idx⟩ := hP3 F_K hFK_p.isNilpotent
      have hA_FK_idx_le : A_FK.index ≤ (F_d B m) ^ 4 :=
        le_trans hA_FK_idx (Nat.pow_le_pow_left hb_FK 4)
      let A_sub : Subgroup (G ⧸ K_G) := A_FK.map F_K.subtype
      have hA_sub_le : A_sub ≤ F_K := Subgroup.map_subtype_le A_FK
      have hA_sub_idx : A_sub.index ≤ B * (F_d B m) ^ 4 := by
        rw [← Subgroup.relIndex_mul_index hA_sub_le, Subgroup.relIndex, subgroupOf_map_subtype_eq, mul_comm]
        exact Nat.mul_le_mul hFK_idx hA_FK_idx_le
      let C_core : Subgroup (G ⧸ K_G) := A_sub.normalCore
      have : C_core.Normal := A_sub.normalCore_normal
      have hC_core_le_A : C_core ≤ A_sub := A_sub.normalCore_le
      have hC_core_le_FK : C_core ≤ F_K := hC_core_le_A.trans hA_sub_le
      have hC_core_idx : C_core.index ≤ K_max :=
        le_trans (index_normalCore_le_factorial A_sub) (Nat.factorial_le hA_sub_idx)
      let C_PF : Subgroup P_F := (C_core.subgroupOf F_K).comap ePF.toMonoidHom
      let C : Subgroup F := C_PF.map P_F.subtype
      refine ⟨hp_le, C, Subgroup.map_subtype_le C_PF, ?_, ?_, ?_⟩
      · let P_G : Subgroup G := P_F.map F.subtype
        have hP_norm : P_G.Normal := by
          refine ⟨fun x hx g => ?_⟩
          obtain ⟨y, hy, rfl⟩ := hx
          let conjF : MulAut F :=
            { toFun := fun u => ⟨g * u.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⟩
              invFun := fun u => ⟨g⁻¹ * u.1 * g, by
                have := Subgroup.Normal.conj_mem inferInstance u.1 u.2 g⁻¹; rwa [inv_inv] at this⟩
              left_inv := fun u => by ext; simp [mul_assoc]
              right_inv := fun u => by ext; simp [mul_assoc]
              map_mul' := fun u v => by ext; simp [mul_assoc] }
          have hmap_p : IsPGroup p (P_F.map conjF.toMonoidHom) :=
            (maxNormalPSubgroup_isPGroup p).map conjF.toMonoidHom
          have hmap_norm : (P_F.map conjF.toMonoidHom).Normal :=
            Subgroup.Normal.map inferInstance conjF.toMonoidHom conjF.surjective
          exact ⟨conjF y, le_maxNormalPSubgroup _ hmap_p ⟨y, hy, rfl⟩, rfl⟩
        have hC_eq : C.map F.subtype = P_G ⊓ C_core.comap πK := by
          ext g
          simp only [C, Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_comap, P_G]
          constructor
          · rintro ⟨_, ⟨⟨u, huP⟩, huC, rfl⟩, rfl⟩
            exact ⟨⟨u, huP, rfl⟩, huC⟩
          · rintro ⟨⟨u, huP, rfl⟩, huC⟩
            exact ⟨u, ⟨⟨u, huP⟩, huC, rfl⟩, rfl⟩
        rw [hC_eq]
        have : P_G.Normal := hP_norm
        have : (C_core.comap πK).Normal := Subgroup.Normal.comap inferInstance πK
        infer_instance
      · let f_C : C →* A_FK :=
          { toFun := fun x =>
              let y : P_F := ⟨x.1, Subgroup.map_subtype_le C_PF x.2⟩
              have hy_A : (ePF y).1 ∈ A_sub := hC_core_le_A (by
                obtain ⟨z, hz, hzx⟩ := x.2
                have : y = z := Subtype.ext hzx.symm
                exact this ▸ hz)
              ⟨ePF y, by
                obtain ⟨a, ha, haeq⟩ := hy_A
                have : ePF y = a := Subtype.ext haeq.symm
                exact this ▸ ha⟩
            map_one' := by ext; exact congr_arg Subtype.val (map_one ePF)
            map_mul' := fun x y => by
              ext; exact congr_arg Subtype.val (map_mul ePF ⟨x.1, Subgroup.map_subtype_le C_PF x.2⟩
                ⟨y.1, Subgroup.map_subtype_le C_PF y.2⟩) }
        have hf_C_inj : Function.Injective f_C := fun x₁ x₂ h => by
          have h1 : ePF ⟨x₁.1, Subgroup.map_subtype_le C_PF x₁.2⟩ =
              ePF ⟨x₂.1, Subgroup.map_subtype_le C_PF x₂.2⟩ := congr_arg Subtype.val h
          exact Subtype.ext (congr_arg (Subtype.val : P_F → F) (ePF.injective h1))
        exact ⟨⟨fun x y => hf_C_inj (by rw [map_mul, map_mul]; exact hA_FK_comm.is_comm.comm _ _)⟩⟩
      · rw [Subgroup.relIndex, subgroupOf_map_subtype_eq]
        have h1 : C_PF.index = (C_core.subgroupOf F_K).index :=
          Subgroup.index_comap_of_surjective _ ePF.surjective
        have h2 : (C_core.subgroupOf F_K).index ≤ C_core.index := by
          have hmul := Subgroup.relIndex_mul_index hC_core_le_FK
          have := subgroup_index_pos F_K
          change C_core.relIndex F_K ≤ C_core.index
          nlinarith
        rw [h1]; exact le_trans h2 hC_core_idx)
  refine ⟨A, hA_norm, hA_le_F, hA_comm, ?_⟩
  rw [← Subgroup.relIndex_mul_index hA_le_F, mul_comm]
  exact Nat.mul_le_mul hF_idx hA_rel

/-- Remark 1.4 & Conjecture 6.1 equivalences:
given `(P1)`--`(P3)`:
(1) bounding `dl(F(G))` purely in terms of `m(G)` across all finite groups is equivalent to
the existence of a normal abelian subgroup `A ◁ G` of index bounded purely in terms of `m(G)`;
(2) for finite solvable groups, bounding `dl(G)` in terms of `m(G)` is equivalent to bounding
`dl(F(G))` in terms of `m(G)`. -/
theorem rem_1_4_conj_6_1_equiv_proved
    (hP1 : MoretoF8BoundProp) (hP2 : ShalevJZProp) (hP3 : IsaacsPassmanProp) :
    ((∃ f : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
        derivedLength (fittingSubgroup G) ≤ f (maxCharZeros G)) ↔
      (∃ g : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
        ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ A.index ≤ g (maxCharZeros G))) ∧
    ((∃ f : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
        Group.IsSolvable G → derivedLength G ≤ f (maxCharZeros G)) ↔
      (∃ f : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
        Group.IsSolvable G → derivedLength (fittingSubgroup G) ≤ f (maxCharZeros G))) := by
  constructor
  · constructor
    · rintro ⟨f, hf⟩
      have hf2 : ∀ d : ℕ, ∃ f₂ : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
          derivedLength (fittingSubgroup G) ≤ d →
          ∃ A : Subgroup G, A.Normal ∧ A ≤ fittingSubgroup G ∧
            IsMulCommutative A ∧ A.index ≤ f₂ (maxCharZeros G) :=
        thm_1_3a_normal_abelian_index_proved hP1 hP2 hP3
      choose F₂ hF₂ using hf2
      refine ⟨fun m => F₂ (f m) m, fun G _ _ => ?_⟩
      obtain ⟨A, hAn, _, hAc, hAidx⟩ := hF₂ (f (maxCharZeros G)) G (hf G)
      exact ⟨A, hAn, hAc, hAidx⟩
    · rintro ⟨g, hg⟩
      refine ⟨fun m => 1 + (Nat.log 2 (g m) + 1), fun G _ _ => ?_⟩
      obtain ⟨A, hAn, hAc, hAidx⟩ := hg G
      have : A.Normal := hAn
      have : IsMulCommutative A := hAc
      have hA_le_F : A ≤ fittingSubgroup G := (tab_1_normal_abelian_lower_bound_proved G A hAc).1
      set F := fittingSubgroup G
      have : Group.IsNilpotent F := fittingSubgroup_isNilpotent
      have : Group.IsSolvable F := inferInstance
      let A_F : Subgroup F := A.subgroupOf F
      have : A_F.Normal := Subgroup.Normal.subgroupOf hAn F
      have : IsMulCommutative A_F :=
        ⟨⟨fun x y => Subtype.ext (Subtype.ext (congr_arg (Subtype.val : A → G) (hAc.is_comm.comm ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩)))⟩⟩
      have h1 := derivedLength_extension_le A_F
      have h2 : derivedLength A_F ≤ 1 := derivedLength_le_one_of_comm
      have h3 : derivedLength (F ⧸ A_F) ≤ Nat.log 2 (Nat.card (F ⧸ A_F)) :=
        derivedLength_le_log2_card
      have hcard : Nat.card (F ⧸ A_F) ≤ g (maxCharZeros G) := by
        rw [← Subgroup.index_eq_card]
        have hmul := Subgroup.relIndex_mul_index hA_le_F
        have hpos : 0 < F.index := subgroup_index_pos F
        have hle : A_F.index ≤ A.index := by change A.relIndex F ≤ A.index; nlinarith
        exact le_trans hle hAidx
      have hlog := Nat.log_mono_right (b := 2) hcard
      dsimp only; omega
  · constructor
    · rintro ⟨f, hf⟩
      refine ⟨f, fun G _ _ hsolv => ?_⟩
      have : Group.IsSolvable G := hsolv
      exact le_trans (derivedLength_le_of_injective (fittingSubgroup G).subtype Subtype.val_injective) (hf G hsolv)
    · rintro ⟨f, hf⟩
      obtain ⟨f₁, hf₁⟩ := thm_1_1_part1_proved hP1 hP2 hP3
      refine ⟨fun m => f m + (Nat.log 2 (f₁ m) + 1), fun G _ _ hsolv => ?_⟩
      have : Group.IsSolvable G := hsolv
      have : Group.IsNilpotent (fittingSubgroup G) := fittingSubgroup_isNilpotent
      have : Group.IsSolvable (fittingSubgroup G) := inferInstance
      have : Group.IsSolvable (G ⧸ fittingSubgroup G) := inferInstance
      have h1 := derivedLength_extension_le (fittingSubgroup G)
      have h2 := hf G hsolv
      have h3 : derivedLength (G ⧸ fittingSubgroup G) ≤
          Nat.log 2 (Nat.card (G ⧸ fittingSubgroup G)) := derivedLength_le_log2_card
      have hcard : Nat.card (G ⧸ fittingSubgroup G) ≤ f₁ (maxCharZeros G) := by
        rw [← Subgroup.index_eq_card]; exact hf₁ G
      have hlog := Nat.log_mono_right (b := 2) hcard
      dsimp only; omega

end MoretoZeros.Proofs




