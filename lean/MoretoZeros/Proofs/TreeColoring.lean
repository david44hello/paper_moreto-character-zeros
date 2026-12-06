module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Defs.TreeWreath
public import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# Proof of Lemma 3.1 (`p`-Ary Tree 2-Coloring and Sylow Maximality)

Establishes:
1. Bijection `TreeSylow p k ≃ (j : Fin k) → (Fin j → Fin p) → ZMod p`, giving
   `|TreeSylow p k| = p ^ (∑ j ∈ range k, p ^ j) = p ^ v_p((p^k)!)`, hence `TreeSylow p k`
   is a Sylow `p`-subgroup of `Equiv.Perm (TreeLeaves p k)`.
2. For `p = 2` and `k ≥ 2`, `LeafSwapSubgroup k ◁ TreeSylow 2 k` is elementary abelian of
   order `2 ^ (2 ^ (k - 1))`.
3. `lem_3_1_tree_odd_proved` (`p ≥ 3` odd, `k ≥ 1`): two unequal-size subsets with trivial
   stabilizer in `TreeSylow p k`.
4. `lem_3_1_tree_two_proved` (`p = 2`, `k ≥ 2`): three strictly increasing subsets with
   stabilizers contained in `LeafSwapSubgroup k`.
-/

namespace MoretoZeros.Proofs

open MoretoZeros

/-- Shift-table parameterization of elements of `TreeSylow p k`:
for each depth `j : Fin k` and each `< j`-prefix `Fin j → Fin p`, a shift in `ZMod p`. -/
abbrev TreeShifts (p k : ℕ) : Type :=
  (j : Fin k) → (Fin j → Fin p) → ZMod p

private def leafPrefix {p k : ℕ} (j : Fin k) (x : TreeLeaves p k) : Fin j → Fin p :=
  fun i => x ⟨i.val, lt_trans i.isLt j.isLt⟩

private def extendPrefix {p k : ℕ} [NeZero p] (j : Fin k) (pref : Fin j → Fin p) :
    TreeLeaves p k :=
  fun i => if h : i.val < j.val then pref ⟨i.val, h⟩ else ⟨0, NeZero.pos p⟩

private lemma leafPrefix_extendPrefix {p k : ℕ} [NeZero p] (j : Fin k)
    (pref : Fin j → Fin p) :
    leafPrefix j (extendPrefix j pref) = pref := by
  ext i
  simp [leafPrefix, extendPrefix, i.isLt]

private lemma zmod_natCast_fin_eq {p : ℕ} [NeZero p] {a b : Fin p}
    (h : ((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p)) : a = b := by
  have h1 := congr_arg ZMod.val h
  rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at h1
  exact Fin.ext h1

private def ofShiftsFun {p k : ℕ} [NeZero p] (f : TreeShifts p k) (x : TreeLeaves p k) :
    TreeLeaves p k :=
  fun j => ⟨(((x j : ℕ) : ZMod p) + f j (leafPrefix j x)).val,
    ZMod.val_lt _⟩

private lemma ofShiftsFun_zmod {p k : ℕ} [NeZero p] (f : TreeShifts p k) (x : TreeLeaves p k)
    (j : Fin k) :
    ((ofShiftsFun f x j : ℕ) : ZMod p) = ((x j : ℕ) : ZMod p) + f j (leafPrefix j x) := by
  simp [ofShiftsFun]

private lemma ofShiftsFun_injective {p k : ℕ} [NeZero p] (f : TreeShifts p k) :
    Function.Injective (ofShiftsFun f) := by
  intro x y hxy
  have hcoord : ∀ n (hn : n < k), x ⟨n, hn⟩ = y ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hpre : leafPrefix ⟨n, hn⟩ x = leafPrefix ⟨n, hn⟩ y := by
        funext i
        exact ih i.val i.isLt (lt_trans i.isLt hn)
      have hj := congr_arg (fun z : TreeLeaves p k => ((z ⟨n, hn⟩ : ℕ) : ZMod p)) hxy
      rw [ofShiftsFun_zmod, ofShiftsFun_zmod, hpre] at hj
      exact zmod_natCast_fin_eq (add_right_cancel hj)
  ext j
  exact congr_arg Fin.val (hcoord j.val j.isLt)

private noncomputable def ofShiftsPerm {p k : ℕ} [NeZero p] (f : TreeShifts p k) :
    Equiv.Perm (TreeLeaves p k) :=
  Equiv.ofBijective (ofShiftsFun f)
    ((Finite.injective_iff_bijective).mp (ofShiftsFun_injective f))

private lemma ofShiftsPerm_mem {p k : ℕ} [NeZero p] (f : TreeShifts p k) :
    ofShiftsPerm f ∈ TreeSylow p k := by
  intro j
  constructor
  · intro x y hxy i hi
    have hpre : leafPrefix i x = leafPrefix i y := by
      funext l
      exact hxy ⟨l.val, lt_trans l.isLt i.isLt⟩ (lt_trans l.isLt hi)
    have hxi : x i = y i := hxy i hi
    apply zmod_natCast_fin_eq
    change ((ofShiftsFun f x i : ℕ) : ZMod p) = ((ofShiftsFun f y i : ℕ) : ZMod p)
    rw [ofShiftsFun_zmod, ofShiftsFun_zmod, hxi, hpre]
  · intro x
    refine ⟨f j (leafPrefix j x), fun y hy => ?_⟩
    have hpre : leafPrefix j y = leafPrefix j x := by
      funext l
      exact hy ⟨l.val, lt_trans l.isLt j.isLt⟩ l.isLt
    change ((ofShiftsFun f y j : ℕ) : ZMod p) = ((y j : ℕ) : ZMod p) + f j (leafPrefix j x)
    rw [ofShiftsFun_zmod, hpre]

private def toShifts {p k : ℕ} [NeZero p] (σ : TreeSylow p k) : TreeShifts p k :=
  fun j pref =>
    let x := extendPrefix j pref
    ((σ.1 x j : ℕ) : ZMod p) - ((x j : ℕ) : ZMod p)

private lemma treeSylow_shift_eq {p k : ℕ} [NeZero p] (σ : TreeSylow p k) (j : Fin k)
    (y : TreeLeaves p k) :
    ((σ.1 y j : ℕ) : ZMod p) = ((y j : ℕ) : ZMod p) + toShifts σ j (leafPrefix j y) := by
  set x := extendPrefix j (leafPrefix j y)
  obtain ⟨s, hs⟩ := (σ.2 j).2 x
  have hxy : ∀ i : Fin k, i < j → y i = x i := by
    intro i hi
    simp [x, extendPrefix, leafPrefix, hi]
  have hy := hs y hxy
  have hx := hs x (fun _ _ => rfl)
  have hs_eq : s = toShifts σ j (leafPrefix j y) := by
    change s = ((σ.1 x j : ℕ) : ZMod p) - ((x j : ℕ) : ZMod p)
    rw [hx, add_sub_cancel_left]
  rw [← hs_eq]
  exact hy

private noncomputable def treeSylowEquivShifts (p k : ℕ) [NeZero p] :
    TreeSylow p k ≃ TreeShifts p k where
  toFun := toShifts
  invFun f := ⟨ofShiftsPerm f, ofShiftsPerm_mem f⟩
  left_inv σ := by
    apply Subtype.ext
    ext y j
    have h1 : ((ofShiftsPerm (toShifts σ) y j : ℕ) : ZMod p) = ((σ.1 y j : ℕ) : ZMod p) := by
      change ((ofShiftsFun (toShifts σ) y j : ℕ) : ZMod p) = ((σ.1 y j : ℕ) : ZMod p)
      rw [ofShiftsFun_zmod, treeSylow_shift_eq]
    exact congr_arg Fin.val (zmod_natCast_fin_eq h1)
  right_inv f := by
    funext j pref
    change ((ofShiftsFun f (extendPrefix j pref) j : ℕ) : ZMod p) -
      ((extendPrefix j pref j : ℕ) : ZMod p) = f j pref
    rw [ofShiftsFun_zmod, leafPrefix_extendPrefix, add_sub_cancel_left]

/-- Exact cardinality of `TreeSylow p k`: `p ^ (∑ j ∈ range k, p ^ j)`. -/
theorem treeSylow_card (p k : ℕ) [NeZero p] :
    Nat.card (TreeSylow p k) = p ^ (∑ j ∈ Finset.range k, p ^ j) := by
  rw [Nat.card_congr (treeSylowEquivShifts p k), Nat.card_eq_fintype_card]
  rw [Fintype.card_pi]
  have hterm : ∀ j : Fin k, Fintype.card ((Fin j → Fin p) → ZMod p) = p ^ (p ^ j.val) := by
    intro j
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp_rw [hterm]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun j => p ^ j) k

private lemma padicValNat_factorial_prime_pow (p k : ℕ) [Fact p.Prime] :
    padicValNat p (p ^ k).factorial = ∑ j ∈ Finset.range k, p ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', padicValNat_factorial_mul, ih, Finset.sum_range_succ, add_comm]

/-- `TreeSylow p k` is a Sylow `p`-subgroup (maximal `p`-subgroup) of `Equiv.Perm (TreeLeaves p k)`. -/
theorem treeSylow_isSylow (p k : ℕ) [Fact p.Prime] :
    IsPGroup p (TreeSylow p k) ∧
    (∀ Q : Subgroup (Equiv.Perm (TreeLeaves p k)),
      IsPGroup p Q → TreeSylow p k ≤ Q → TreeSylow p k = Q) := by
  have hcard := treeSylow_card p k
  refine ⟨IsPGroup.of_card hcard, ?_⟩
  intro Q hQ hle
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hQ
  have hdvd : p ^ m ∣ (p ^ k).factorial := by
    have h1 := Subgroup.card_subgroup_dvd_card Q
    rw [hm] at h1
    have hperm : Nat.card (Equiv.Perm (TreeLeaves p k)) = (p ^ k).factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    rwa [hperm] at h1
  have hm_le : m ≤ padicValNat p (p ^ k).factorial :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp hdvd
  rw [padicValNat_factorial_prime_pow] at hm_le
  have hcard_le : Nat.card Q ≤ Nat.card (TreeSylow p k) := by
    rw [hm, hcard]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hm_le
  exact Subgroup.eq_of_le_of_card_ge hle hcard_le

/-! ### Structure of `LeafSwapSubgroup k ◁ TreeSylow 2 k` (`p = 2`, `k ≥ 2`) -/

theorem leafSwapSubgroup_normal (k : ℕ) : (LeafSwapSubgroup k).Normal where
  conj_mem τ hτ g := by
    intro x i hi
    change (g.1 * τ.1 * g.1⁻¹) x i = x i
    change g.1 (τ.1 (g.1⁻¹ x)) i = x i
    have hpre : ∀ l : Fin k, l < ⟨k - 1, by omega⟩ → τ.1 (g.1⁻¹ x) l = g.1⁻¹ x l := by
      intro l hl
      exact hτ (g.1⁻¹ x) l (by omega)
    have hg := (g.2 ⟨k - 1, by omega⟩).1 (τ.1 (g.1⁻¹ x)) (g.1⁻¹ x) hpre i (by exact (show i.val < k - 1 by omega))
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hg
    exact hg

private lemma leafSwap_apply_last (k : ℕ) (hk : 1 ≤ k) (σ : LeafSwapSubgroup k)
    (x : TreeLeaves 2 k) :
    ((σ.1.1 x ⟨k - 1, by omega⟩ : ℕ) : ZMod 2) =
      ((x ⟨k - 1, by omega⟩ : ℕ) : ZMod 2) +
        toShifts σ.1 ⟨k - 1, by omega⟩ (leafPrefix ⟨k - 1, by omega⟩ x) :=
  treeSylow_shift_eq σ.1 ⟨k - 1, by omega⟩ x

private lemma leafSwap_leafPrefix_last (k : ℕ) (hk : 1 ≤ k) (σ : LeafSwapSubgroup k)
    (x : TreeLeaves 2 k) :
    leafPrefix ⟨k - 1, by omega⟩ (σ.1.1 x) = leafPrefix ⟨k - 1, by omega⟩ x := by
  funext l
  have hl : l.val < k - 1 := l.isLt
  exact σ.2 x ⟨l.val, by omega⟩ (by show l.val + 1 < k; omega)

theorem leafSwapSubgroup_comm (k : ℕ) : IsMulCommutative (LeafSwapSubgroup k) := by
  constructor
  constructor
  intro σ τ
  apply Subtype.ext
  apply Subtype.ext
  ext x j
  by_cases hj : j.val + 1 < k
  · change ((σ.1.1 (τ.1.1 x) j : ℕ)) = ((τ.1.1 (σ.1.1 x) j : ℕ))
    rw [σ.2 (τ.1.1 x) j hj, τ.2 x j hj, τ.2 (σ.1.1 x) j hj, σ.2 x j hj]
  · have hjlt := j.isLt
    have hk : 1 ≤ k := by omega
    have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext (by show j.val = k - 1; omega)
    rw [hj_eq]
    apply congr_arg Fin.val
    apply zmod_natCast_fin_eq
    change ((σ.1.1 (τ.1.1 x) ⟨k - 1, by omega⟩ : ℕ) : ZMod 2) =
      ((τ.1.1 (σ.1.1 x) ⟨k - 1, by omega⟩ : ℕ) : ZMod 2)
    rw [leafSwap_apply_last k hk σ (τ.1.1 x), leafSwap_apply_last k hk τ x,
      leafSwap_leafPrefix_last k hk τ x,
      leafSwap_apply_last k hk τ (σ.1.1 x), leafSwap_apply_last k hk σ x,
      leafSwap_leafPrefix_last k hk σ x]
    ring

theorem leafSwapSubgroup_sq_eq_one (k : ℕ) (σ : LeafSwapSubgroup k) : σ ^ 2 = 1 := by
  rw [sq]
  apply Subtype.ext
  apply Subtype.ext
  ext x j
  by_cases hj : j.val + 1 < k
  · change (σ.1.1 (σ.1.1 x) j : ℕ) = (x j : ℕ)
    rw [σ.2 (σ.1.1 x) j hj, σ.2 x j hj]
  · have hjlt := j.isLt
    have hk : 1 ≤ k := by omega
    have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext (by show j.val = k - 1; omega)
    rw [hj_eq]
    apply congr_arg Fin.val
    apply zmod_natCast_fin_eq
    change ((σ.1.1 (σ.1.1 x) ⟨k - 1, by omega⟩ : ℕ) : ZMod 2) =
      ((x ⟨k - 1, by omega⟩ : ℕ) : ZMod 2)
    rw [leafSwap_apply_last k hk σ (σ.1.1 x), leafSwap_apply_last k hk σ x,
      leafSwap_leafPrefix_last k hk σ x, add_assoc]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [h2, add_zero]

theorem leafSwapSubgroup_card (k : ℕ) (hk : 1 ≤ k) :
    Nat.card (LeafSwapSubgroup k) = 2 ^ (2 ^ (k - 1)) := by
  let jlast : Fin k := ⟨k - 1, by omega⟩
  let e : LeafSwapSubgroup k ≃ ((Fin jlast → Fin 2) → ZMod 2) :=
    { toFun := fun σ => toShifts σ.1 jlast
      invFun := fun g =>
        let f : TreeShifts 2 k := fun j pref =>
          if h : j = jlast then g (h ▸ pref) else 0
        ⟨⟨ofShiftsPerm f, ofShiftsPerm_mem f⟩, by
          intro x i hi
          have hne : i ≠ jlast := by
            intro heq; have := congr_arg Fin.val heq; simp [jlast] at this; omega
          apply zmod_natCast_fin_eq
          change ((ofShiftsFun f x i : ℕ) : ZMod 2) = ((x i : ℕ) : ZMod 2)
          rw [ofShiftsFun_zmod]
          simp [f, hne]⟩
      left_inv := fun σ => by
        apply Subtype.ext
        apply (treeSylowEquivShifts 2 k).injective
        funext j pref
        have hstep : toShifts ⟨ofShiftsPerm (fun j pref => if h : j = jlast then toShifts σ.1 jlast (h ▸ pref) else 0),
            ofShiftsPerm_mem _⟩ j pref =
            if h : j = jlast then toShifts σ.1 jlast (h ▸ pref) else 0 := by
          change ((ofShiftsFun _ (extendPrefix j pref) j : ℕ) : ZMod 2) -
            ((extendPrefix j pref j : ℕ) : ZMod 2) = _
          rw [ofShiftsFun_zmod, leafPrefix_extendPrefix, add_sub_cancel_left]
        change toShifts ⟨ofShiftsPerm (fun j pref => if h : j = jlast then toShifts σ.1 jlast (h ▸ pref) else 0),
          ofShiftsPerm_mem _⟩ j pref = toShifts σ.1 j pref
        rw [hstep]
        by_cases h : j = jlast
        · subst h; simp
        · simp only [h, ↓reduceDIte]
          have hlt : j.val + 1 < k := by
            have := j.isLt
            have hne : j.val ≠ k - 1 := fun hv => h (Fin.ext hv)
            omega
          symm
          change ((σ.1.1 (extendPrefix j pref) j : ℕ) : ZMod 2) -
            ((extendPrefix j pref j : ℕ) : ZMod 2) = 0
          rw [σ.2 (extendPrefix j pref) j hlt, sub_self]
      right_inv := fun g => by
        funext pref
        change ((ofShiftsFun (fun j pref => if h : j = jlast then g (h ▸ pref) else 0)
          (extendPrefix jlast pref) jlast : ℕ) : ZMod 2) -
          ((extendPrefix jlast pref jlast : ℕ) : ZMod 2) = g pref
        rw [ofShiftsFun_zmod, leafPrefix_extendPrefix, add_sub_cancel_left]
        simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-! ### Top-Coordinate Splitting of `TreeSylow p (k + 1)` -/

private def headShift {p k : ℕ} [NeZero p] (σ : TreeSylow p (k + 1)) : ZMod p :=
  toShifts σ 0 (Fin.elim0)

private lemma headShift_spec {p k : ℕ} [NeZero p] (σ : TreeSylow p (k + 1))
    (x : TreeLeaves p (k + 1)) :
    ((σ.1 x 0 : ℕ) : ZMod p) = ((x 0 : ℕ) : ZMod p) + headShift σ := by
  have h := treeSylow_shift_eq σ 0 x
  have hpre : leafPrefix (0 : Fin (k + 1)) x = Fin.elim0 := by
    ext i; exact Fin.elim0 i
  rwa [hpre] at h

private def shiftFin {p : ℕ} [NeZero p] (s : ZMod p) (c : Fin p) : Fin p :=
  ⟨(((c : ℕ) : ZMod p) + s).val, ZMod.val_lt _⟩

private lemma shiftFin_apply {p k : ℕ} [NeZero p] (σ : TreeSylow p (k + 1))
    (x : TreeLeaves p (k + 1)) :
    σ.1 x 0 = shiftFin (headShift σ) (x 0) := by
  apply zmod_natCast_fin_eq
  rw [headShift_spec]
  simp [shiftFin]

private def fiberBuild {p k : ℕ} (F : Fin p → Finset (TreeLeaves p k)) :
    Finset (TreeLeaves p (k + 1)) :=
  Finset.univ.filter fun x => Fin.tail x ∈ F (x 0)

private lemma mem_fiberBuild {p k : ℕ} (F : Fin p → Finset (TreeLeaves p k))
    (x : TreeLeaves p (k + 1)) :
    x ∈ fiberBuild F ↔ Fin.tail x ∈ F (x 0) := by
  simp [fiberBuild]

private lemma card_fiberBuild {p k : ℕ} (F : Fin p → Finset (TreeLeaves p k)) :
    (fiberBuild F).card = ∑ c : Fin p, (F c).card := by
  have hbij : (fiberBuild F).card =
      ((Finset.univ : Finset (Fin p)).sigma F).card := by
    refine Finset.card_bij (fun x _ => ⟨x 0, Fin.tail x⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and]
      exact (mem_fiberBuild F x).mp hx
    · intro x₁ _ x₂ _ h
      have h0 : x₁ 0 = x₂ 0 := congr_arg Sigma.fst h
      have ht : Fin.tail x₁ = Fin.tail x₂ := by
        simpa using congr_arg Sigma.snd h
      ext j
      refine Fin.cases ?_ ?_ j
      · exact congr_arg Fin.val h0
      · intro i; exact congr_arg (fun f => (f i).val) ht
    · intro ⟨c, t⟩ hct
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at hct
      refine ⟨Fin.cons c t, ?_, ?_⟩
      · rw [mem_fiberBuild]; simpa using hct
      · simp
  rw [hbij, Finset.card_sigma]

private lemma stab_fiberBuild_card_eq {p k : ℕ} [NeZero p]
    (F : Fin p → Finset (TreeLeaves p k))
    (σ : TreeSylow p (k + 1)) (hσ : σ ∈ treeStab p (k + 1) (fiberBuild F))
    (c : Fin p) :
    (F (shiftFin (headShift σ) c)).card = (F c).card := by
  symm
  refine Finset.card_bij (fun t _ => Fin.tail (σ.1 (Fin.cons c t))) ?_ ?_ ?_
  · intro t ht
    have hmem : Fin.cons c t ∈ fiberBuild F := by
      rw [mem_fiberBuild]; simpa using ht
    have hmem' : σ.1 (Fin.cons c t) ∈ fiberBuild F := (hσ (Fin.cons c t)).mpr hmem
    rw [mem_fiberBuild] at hmem'
    have h0 : σ.1 (Fin.cons c t) 0 = shiftFin (headShift σ) c := by
      simpa using shiftFin_apply σ (Fin.cons c t)
    rwa [h0] at hmem'
  · intro t₁ _ t₂ _ heq
    have hfull : σ.1 (Fin.cons c t₁) = σ.1 (Fin.cons c t₂) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · have h1 := shiftFin_apply σ (Fin.cons c t₁)
        have h2 := shiftFin_apply σ (Fin.cons c t₂)
        simp only [Fin.cons_zero] at h1 h2
        rw [h1, h2]
      · intro i
        exact congr_arg (fun f => (f i).val) heq
    have hinj := σ.1.injective hfull
    ext i
    exact congr_arg (fun f => (Fin.tail f i).val) hinj
  · intro t' ht'
    let y : TreeLeaves p (k + 1) := Fin.cons (shiftFin (headShift σ) c) t'
    let x : TreeLeaves p (k + 1) := σ.1⁻¹ y
    have hy : y ∈ fiberBuild F := by
      rw [mem_fiberBuild]; simpa [y] using ht'
    have hx : x ∈ fiberBuild F := by
      have := (hσ x).mp
      simp only [x, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
      exact this hy
    have hx0 : x 0 = c := by
      have h0 := shiftFin_apply σ x
      simp only [x, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h0
      have hy0 : y 0 = shiftFin (headShift σ) c := rfl
      rw [hy0] at h0
      apply zmod_natCast_fin_eq
      have hz := congr_arg (fun a : Fin p => ((a : ℕ) : ZMod p)) h0
      simp only [shiftFin, ZMod.natCast_zmod_val] at hz
      exact add_right_cancel hz.symm
    refine ⟨Fin.tail x, ?_, ?_⟩
    · rw [mem_fiberBuild, hx0] at hx
      exact hx
    · have hcons : Fin.cons c (Fin.tail x) = x := by
        rw [← hx0]; exact Fin.cons_self_tail x
      rw [hcons]
      simp [x, y]

private def restrictFiber {p k : ℕ} [NeZero p] (σ : TreeSylow p (k + 1))
    (hhead : headShift σ = 0) (c : Fin p) : TreeSylow p k := by
  have hfix : ∀ x : TreeLeaves p (k + 1), σ.1 x 0 = x 0 := by
    intro x
    apply zmod_natCast_fin_eq
    rw [headShift_spec, hhead, add_zero]
  have hfix_inv : ∀ x : TreeLeaves p (k + 1), σ.1⁻¹ x 0 = x 0 := by
    intro x
    have := hfix (σ.1⁻¹ x)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨{
    toFun := fun t => Fin.tail (σ.1 (Fin.cons c t))
    invFun := fun t => Fin.tail (σ.1⁻¹ (Fin.cons c t))
    left_inv := fun t => by
      dsimp only
      have h0 : σ.1 (Fin.cons c t) 0 = c := by simpa using hfix (Fin.cons c t)
      have hcons : Fin.cons c (Fin.tail (σ.1 (Fin.cons c t))) = σ.1 (Fin.cons c t) := by
        simpa [h0] using Fin.cons_self_tail (σ.1 (Fin.cons c t))
      rw [hcons]
      simp
    right_inv := fun t => by
      dsimp only
      have h0 : σ.1⁻¹ (Fin.cons c t) 0 = c := by simpa using hfix_inv (Fin.cons c t)
      have hcons : Fin.cons c (Fin.tail (σ.1⁻¹ (Fin.cons c t))) = σ.1⁻¹ (Fin.cons c t) := by
        simpa [h0] using Fin.cons_self_tail (σ.1⁻¹ (Fin.cons c t))
      rw [hcons]
      simp }, ?_⟩
  intro j
  constructor
  · intro x y hxy i hi
    have hxy' : ∀ l : Fin (k + 1), l < j.succ →
        Fin.cons (α := fun _ => Fin p) c x l = Fin.cons (α := fun _ => Fin p) c y l := by
      intro l hl
      cases l using Fin.cases with
      | zero => rfl
      | succ l' => exact hxy l' (Fin.succ_lt_succ_iff.mp hl)
    have hres := (σ.2 j.succ).1 (Fin.cons c x) (Fin.cons c y) hxy' i.succ
      (Fin.succ_lt_succ_iff.mpr hi)
    exact hres
  · intro x
    obtain ⟨s, hs⟩ := (σ.2 j.succ).2 (Fin.cons c x)
    refine ⟨s, fun y hy => ?_⟩
    have hy' : ∀ l : Fin (k + 1), l < j.succ →
        Fin.cons (α := fun _ => Fin p) c y l = Fin.cons (α := fun _ => Fin p) c x l := by
      intro l hl
      cases l using Fin.cases with
      | zero => rfl
      | succ l' => exact hy l' (Fin.succ_lt_succ_iff.mp hl)
    exact hs (Fin.cons c y) hy'

private lemma restrictFiber_mem_stab {p k : ℕ} [NeZero p]
    (F : Fin p → Finset (TreeLeaves p k))
    (σ : TreeSylow p (k + 1)) (hσ : σ ∈ treeStab p (k + 1) (fiberBuild F))
    (hhead : headShift σ = 0) (c : Fin p) :
    restrictFiber σ hhead c ∈ treeStab p k (F c) := by
  intro t
  have hfix : σ.1 (Fin.cons c t) 0 = c := by
    apply zmod_natCast_fin_eq
    rw [headShift_spec, hhead, add_zero]
    simp
  have h1 := hσ (Fin.cons c t)
  rw [mem_fiberBuild, mem_fiberBuild, hfix] at h1
  simpa [restrictFiber] using h1

/-! ### Lemma 3.1(1): Odd `p ≥ 3` -/

private lemma odd_tree_coloring_aux (p : ℕ) [Fact p.Prime] (hodd : 3 ≤ p) :
    ∀ k : ℕ, 1 ≤ k →
      ∃ S₁ S₂ : Finset (TreeLeaves p k),
        S₁.card < S₂.card ∧ treeStab p k S₁ = ⊥ ∧ treeStab p k S₂ = ⊥ := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _
    by_cases hk0 : k = 0
    · subst hk0
      let c0 : Fin p := ⟨0, by omega⟩
      let c1 : Fin p := ⟨1, by omega⟩
      let S₁ : Finset (TreeLeaves p 1) := {fun _ => c0}
      let S₂ : Finset (TreeLeaves p 1) := {fun _ => c0, fun _ => c1}
      have hne01 : (fun _ : Fin 1 => c0) ≠ (fun _ : Fin 1 => c1) := by
        intro h; have := congr_arg (fun f => (f 0).val) h; simp [c0, c1] at this
      have hcard1 : S₁.card = 1 := Finset.card_singleton _
      have hcard2 : S₂.card = 2 := Finset.card_pair hne01
      refine ⟨S₁, S₂, by omega, ?_, ?_⟩
      · rw [eq_bot_iff]
        intro σ hσ
        have hmem : σ.1 (fun _ => c0) ∈ S₁ := (hσ _).mpr (Finset.mem_singleton_self _)
        rw [Finset.mem_singleton] at hmem
        have hs : headShift σ = 0 := by
          have h0 := headShift_spec σ (fun _ => c0)
          rw [hmem] at h0
          simpa using h0.symm
        apply Subtype.ext; ext x j
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        apply congr_arg Fin.val
        apply zmod_natCast_fin_eq
        rw [headShift_spec, hs, add_zero]
        rfl
      · rw [eq_bot_iff]
        intro σ hσ
        have hmem0 : σ.1 (fun _ => c0) ∈ S₂ := (hσ _).mpr (by simp [S₂])
        have hmem1 : σ.1 (fun _ => c1) ∈ S₂ := (hσ _).mpr (by simp [S₂])
        have hs0 : ((σ.1 (fun _ => c0) 0 : ℕ) : ZMod p) = headShift σ := by
          have := headShift_spec σ (fun _ => c0)
          simpa [c0] using this
        have hs1 : ((σ.1 (fun _ => c1) 0 : ℕ) : ZMod p) = (1 : ZMod p) + headShift σ := by
          have := headShift_spec σ (fun _ => c1)
          simpa [c1] using this
        have hs : headShift σ = 0 := by
          simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
          rcases hmem0 with h0 | h0
          · rw [h0] at hs0; simpa [c0] using hs0.symm
          · rw [h0] at hs0
            have hs_eq1 : headShift σ = 1 := by simpa [c1] using hs0.symm
            rw [hs_eq1] at hs1
            rcases hmem1 with h1 | h1
            · rw [h1] at hs1
              have h2z : (2 : ZMod p) = 0 := by
                have : ((c0 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := hs1
                simpa [c0, one_add_one_eq_two] using this.symm
              have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
              have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
              omega
            · rw [h1] at hs1
              have h1z : (1 : ZMod p) = 0 := by
                simp only [c1, Nat.cast_one] at hs1
                have hsub := congr_arg (fun z : ZMod p => z - 1) hs1
                simp only [add_sub_cancel_right, sub_self] at hsub
                exact hsub.symm
              have hdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by rw [Nat.cast_one]; exact h1z)
              have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
              omega
        apply Subtype.ext; ext x j
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        apply congr_arg Fin.val
        apply zmod_natCast_fin_eq
        rw [headShift_spec, hs, add_zero]
        rfl
    · obtain ⟨A, B, hAB, hA, hB⟩ := ih (by omega)
      let c0 : Fin p := ⟨0, by omega⟩
      let c1 : Fin p := ⟨1, by omega⟩
      let F₁ : Fin p → Finset (TreeLeaves p k) := fun c => if c = c0 then B else A
      let F₂ : Fin p → Finset (TreeLeaves p k) := fun c => if c = c0 ∨ c = c1 then B else A
      let S₁ := fiberBuild F₁
      let S₂ := fiberBuild F₂
      have hcard_lt : S₁.card < S₂.card := by
        rw [card_fiberBuild, card_fiberBuild]
        refine Finset.sum_lt_sum ?_ ?_
        · intro c _
          by_cases hc0 : c = c0
          · simp [F₁, F₂, hc0]
          · by_cases hc1 : c = c1
            · simp [F₁, F₂, hc1]; exact le_of_lt hAB
            · simp [F₁, F₂, hc0, hc1]
        · refine ⟨c1, Finset.mem_univ _, ?_⟩
          have hne : c1 ≠ c0 := by intro h; have := congr_arg Fin.val h; simp [c0, c1] at this
          simp [F₁, F₂, hne, hAB]
      have hstab1 : treeStab p (k + 1) S₁ = ⊥ := by
        rw [eq_bot_iff]
        intro σ hσ
        have hhead : headShift σ = 0 := by
          have hc := stab_fiberBuild_card_eq F₁ σ hσ c0
          by_cases h0 : shiftFin (headShift σ) c0 = c0
          · have hz := congr_arg (fun a : Fin p => ((a : ℕ) : ZMod p)) h0
            simpa [shiftFin, c0, ZMod.natCast_zmod_val] using hz
          · simp [F₁, h0] at hc
            omega
        apply Subtype.ext; ext x j
        refine Fin.cases ?_ ?_ j
        · apply congr_arg Fin.val
          apply zmod_natCast_fin_eq
          rw [headShift_spec, hhead, add_zero]
          rfl
        · intro i
          have hfib := restrictFiber_mem_stab F₁ σ hσ hhead (x 0)
          have htriv : restrictFiber σ hhead (x 0) = 1 := by
            by_cases hc : x 0 = c0
            · have hfc : F₁ (x 0) = B := by simp [F₁, hc]
              rw [hfc, hB] at hfib; exact hfib
            · have hfc : F₁ (x 0) = A := by simp [F₁, hc]
              rw [hfc, hA] at hfib; exact hfib
          have happ := congr_arg (fun (τ : TreeSylow p k) => (τ.1 (Fin.tail x) i).val) htriv
          have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
          change (Fin.tail (σ.1 (Fin.cons (x 0) (Fin.tail x))) i).val = (Fin.tail x i).val at happ
          rw [hcons] at happ
          exact happ
      have hstab2 : treeStab p (k + 1) S₂ = ⊥ := by
        rw [eq_bot_iff]
        intro σ hσ
        have hhead : headShift σ = 0 := by
          have hc0 := stab_fiberBuild_card_eq F₂ σ hσ c0
          have hc1 := stab_fiberBuild_card_eq F₂ σ hσ c1
          have h0_mem : shiftFin (headShift σ) c0 = c0 ∨ shiftFin (headShift σ) c0 = c1 := by
            by_contra h
            simp [F₂, h] at hc0
            omega
          have h1_mem : shiftFin (headShift σ) c1 = c0 ∨ shiftFin (headShift σ) c1 = c1 := by
            by_contra h
            simp [F₂, h] at hc1
            omega
          rcases h0_mem with h0 | h0
          · have hz := congr_arg (fun a : Fin p => ((a : ℕ) : ZMod p)) h0
            simpa [shiftFin, c0, ZMod.natCast_zmod_val] using hz
          · have hz0 := congr_arg (fun a : Fin p => ((a : ℕ) : ZMod p)) h0
            have hs1 : headShift σ = 1 := by
              simpa [shiftFin, c0, c1, ZMod.natCast_zmod_val] using hz0
            rcases h1_mem with h1 | h1
            · have hz1 := congr_arg (fun a : Fin p => ((a : ℕ) : ZMod p)) h1
              simp only [shiftFin, c0, c1, hs1, ZMod.natCast_zmod_val, Nat.cast_one,
                Nat.cast_zero, one_add_one_eq_two] at hz1
              have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz1
              have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
              omega
            · have hz1 := congr_arg (fun a : Fin p => ((a : ℕ) : ZMod p)) h1
              simp only [shiftFin, c1, hs1, ZMod.natCast_zmod_val, Nat.cast_one] at hz1
              have h1z : (1 : ZMod p) = 0 := by
                have hsub := congr_arg (fun z : ZMod p => z - 1) hz1
                simp only [add_sub_cancel_right, sub_self] at hsub
                exact hsub
              have hdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by rw [Nat.cast_one]; exact h1z)
              have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
              omega
        apply Subtype.ext; ext x j
        refine Fin.cases ?_ ?_ j
        · apply congr_arg Fin.val
          apply zmod_natCast_fin_eq
          rw [headShift_spec, hhead, add_zero]
          rfl
        · intro i
          have hfib := restrictFiber_mem_stab F₂ σ hσ hhead (x 0)
          have htriv : restrictFiber σ hhead (x 0) = 1 := by
            by_cases hc : x 0 = c0 ∨ x 0 = c1
            · have hfc : F₂ (x 0) = B := by simp [F₂, hc]
              rw [hfc, hB] at hfib; exact hfib
            · have hfc : F₂ (x 0) = A := by simp [F₂, hc]
              rw [hfc, hA] at hfib; exact hfib
          have happ := congr_arg (fun (τ : TreeSylow p k) => (τ.1 (Fin.tail x) i).val) htriv
          have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
          change (Fin.tail (σ.1 (Fin.cons (x 0) (Fin.tail x))) i).val = (Fin.tail x i).val at happ
          rw [hcons] at happ
          exact happ
      exact ⟨S₁, S₂, hcard_lt, hstab1, hstab2⟩

/-- Proof of Lemma 3.1(1) (`p`-ary tree 2-coloring for odd primes `p ≥ 3`). -/
theorem lem_3_1_tree_odd_proved (p k : ℕ) [Fact p.Prime] (hodd : 3 ≤ p) (hk : 1 ≤ k) :
    IsPGroup p (TreeSylow p k) ∧
    (∀ Q : Subgroup (Equiv.Perm (TreeLeaves p k)),
      IsPGroup p Q → TreeSylow p k ≤ Q → TreeSylow p k = Q) ∧
    ∃ S₁ S₂ : Finset (TreeLeaves p k),
      S₁.card < S₂.card ∧ treeStab p k S₁ = ⊥ ∧ treeStab p k S₂ = ⊥ :=
  ⟨(treeSylow_isSylow p k).1, (treeSylow_isSylow p k).2, odd_tree_coloring_aux p hodd k hk⟩

/-! ### Lemma 3.1(2): Binary Tree (`p = 2`, `k ≥ 2`) -/

private lemma binary_headShift_zero_of_unequal {k : ℕ}
    (A B : Finset (TreeLeaves 2 k)) (hne : A.card ≠ B.card)
    (σ : TreeSylow 2 (k + 1))
    (hσ : σ ∈ treeStab 2 (k + 1) (fiberBuild (fun c : Fin 2 => if c = 0 then A else B))) :
    headShift σ = 0 := by
  let F : Fin 2 → Finset (TreeLeaves 2 k) := fun c => if c = 0 then A else B
  have hc := stab_fiberBuild_card_eq F σ hσ 0
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hcases (headShift σ) with h0 | h1
  · exact h0
  · exfalso
    have hshift : shiftFin (1 : ZMod 2) (0 : Fin 2) = 1 := by decide
    rw [h1, hshift] at hc
    simp [F] at hc
    exact hne hc.symm

private lemma binary_tree_coloring_aux :
    ∀ k : ℕ, 2 ≤ k →
      ∃ S₁ S₂ S₃ : Finset (TreeLeaves 2 k),
        S₁.card < S₂.card ∧ S₂.card < S₃.card ∧
        treeStab 2 k S₁ ≤ LeafSwapSubgroup k ∧
        treeStab 2 k S₂ ≤ LeafSwapSubgroup k ∧
        treeStab 2 k S₃ ≤ LeafSwapSubgroup k := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1
      let e0 : Finset (TreeLeaves 2 1) := ∅
      let e1 : Finset (TreeLeaves 2 1) := {fun _ => 0}
      let e2 : Finset (TreeLeaves 2 1) := Finset.univ
      have he0 : e0.card = 0 := rfl
      have he1 : e1.card = 1 := Finset.card_singleton _
      have he2 : e2.card = 2 := by
        simp [e2]
      let S₁ := fiberBuild (fun c : Fin 2 => if c = 0 then e1 else e0)
      let S₂ := fiberBuild (fun c : Fin 2 => if c = 0 then e2 else e0)
      let S₃ := fiberBuild (fun c : Fin 2 => if c = 0 then e2 else e1)
      have hcard1 : S₁.card = 1 := by
        rw [card_fiberBuild, Fin.sum_univ_two]; simp [he0, he1]
      have hcard2 : S₂.card = 2 := by
        rw [card_fiberBuild, Fin.sum_univ_two]; simp [he0, he2]
      have hcard3 : S₃.card = 3 := by
        rw [card_fiberBuild, Fin.sum_univ_two]; simp [he1, he2]
      have hbase_stab : ∀ A B : Finset (TreeLeaves 2 1), A.card ≠ B.card →
          treeStab 2 2 (fiberBuild (fun c : Fin 2 => if c = 0 then A else B)) ≤
            LeafSwapSubgroup 2 := by
        intro A B hne σ hσ x i hi
        have hi0 : i = 0 := Fin.ext (by omega)
        subst hi0
        have hhead := binary_headShift_zero_of_unequal A B hne σ hσ
        apply zmod_natCast_fin_eq
        rw [headShift_spec, hhead, add_zero]
      exact ⟨S₁, S₂, S₃, by omega, by omega,
        hbase_stab e1 e0 (by omega),
        hbase_stab e2 e0 (by omega),
        hbase_stab e2 e1 (by omega)⟩
    · obtain ⟨A, B, C, hAB, hBC, hA, hB, hC⟩ := ih (by omega)
      let S₁ := fiberBuild (fun c : Fin 2 => if c = 0 then A else B)
      let S₂ := fiberBuild (fun c : Fin 2 => if c = 0 then A else C)
      let S₃ := fiberBuild (fun c : Fin 2 => if c = 0 then B else C)
      have hcard1 : S₁.card = A.card + B.card := by
        rw [card_fiberBuild, Fin.sum_univ_two]; simp
      have hcard2 : S₂.card = A.card + C.card := by
        rw [card_fiberBuild, Fin.sum_univ_two]; simp
      have hcard3 : S₃.card = B.card + C.card := by
        rw [card_fiberBuild, Fin.sum_univ_two]; simp
      have hstep_stab : ∀ X Y : Finset (TreeLeaves 2 k),
          X.card ≠ Y.card →
          treeStab 2 k X ≤ LeafSwapSubgroup k →
          treeStab 2 k Y ≤ LeafSwapSubgroup k →
          treeStab 2 (k + 1) (fiberBuild (fun c : Fin 2 => if c = 0 then X else Y)) ≤
            LeafSwapSubgroup (k + 1) := by
        intro X Y hne hX hY σ hσ x i hi
        have hhead := binary_headShift_zero_of_unequal X Y hne σ hσ
        cases i using Fin.cases with
        | zero =>
          apply zmod_natCast_fin_eq
          rw [headShift_spec, hhead, add_zero]
        | succ j =>
          have hj : j.val + 1 < k := by
            have := Fin.val_succ j; omega
          let F : Fin 2 → Finset (TreeLeaves 2 k) := fun c => if c = 0 then X else Y
          have hfib := restrictFiber_mem_stab F σ hσ hhead (x 0)
          have hmem : restrictFiber σ hhead (x 0) ∈ LeafSwapSubgroup k := by
            by_cases hc : x 0 = 0
            · have hfc : F (x 0) = X := by simp [F, hc]
              rw [hfc] at hfib; exact hX hfib
            · have hfc : F (x 0) = Y := by simp [F, hc]
              rw [hfc] at hfib; exact hY hfib
          have hfix := hmem (Fin.tail x) j hj
          have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
          change Fin.tail (σ.1 (Fin.cons (x 0) (Fin.tail x))) j = Fin.tail x j at hfix
          rw [hcons] at hfix
          exact hfix
      exact ⟨S₁, S₂, S₃, by omega, by omega,
        hstep_stab A B (by omega) hA hB,
        hstep_stab A C (by omega) hA hC,
        hstep_stab B C (by omega) hB hC⟩

/-- Proof of Lemma 3.1(2) (binary tree 2-coloring for `p = 2`). -/
theorem lem_3_1_tree_two_proved (k : ℕ) (hk : 2 ≤ k) :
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
  ⟨(treeSylow_isSylow 2 k).1,
   (treeSylow_isSylow 2 k).2,
   leafSwapSubgroup_normal k,
   leafSwapSubgroup_comm k,
   leafSwapSubgroup_sq_eq_one k,
   leafSwapSubgroup_card k (by omega),
   binary_tree_coloring_aux k hk⟩

end MoretoZeros.Proofs
