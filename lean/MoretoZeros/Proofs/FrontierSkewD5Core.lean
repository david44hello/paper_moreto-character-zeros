module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Defs.CharacterZeros
public import MoretoZeros.Defs.Families
public import MoretoZeros.Proofs.QuadSum
public import MoretoZeros.Proofs.FrobeniusChars
public import MoretoZeros.Proofs.Part2aSuzuki
public import MoretoZeros.Proofs.FrontierSkewGen
public import MoretoZeros.Proofs.CharacterCore
public import MoretoZeros.Proofs.CharacterBridge
public import Mathlib.Tactic

@[expose] public section

/-!
# Core Infrastructure for the `d = 5` Skew-Power-Series Benchmark (`C07`)

Provides:
1. `gf2_5_kerTr`: the 16-element trace-zero hyperplane `V₀ = ker(Tr_{𝔽_{32}/𝔽_2})`, quadratic
   character sums `gf2_5_quad1_sum_ne_zero` (`Q₁(a) = Tr(a^6 + a^5)`) and
   `gf2_5_quad2_sum_ne_zero` (`Q₂(a) = Tr(a^9 + a^12)`), and trace-sign helpers.
2. `indRep_character_of_normal` and `clifford_normal_induced_char`: exact induced-character
   formula for Clifford induction from a normal inertia subgroup.
3. Explicit `mkQ5` coordinates on `SkewPowerGroup 5`, conjugation identities, `skew5SubgroupH`,
   `skew5QuotHEquiv`, `skew5_nilpotencyClass` (`= 4`), and `dvd_finrank_of_forall_irr_subrep_finrank`.
-/

namespace MoretoZeros.Proofs

open MoretoZeros
open scoped commutatorElement

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Part 1: `𝔽_{32}` Trace Calculus and Quadratic Sums on `V₀ = ker(Tr)` -/

/-- The 16-element trace-zero hyperplane `V₀ = ker(Tr_{𝔽_{32}/𝔽_2}) ⊆ 𝔽_{32}`,
which serves as canonical coset representatives for `𝔽_{32} / {0, 1}`. -/
noncomputable def gf2_5_kerTr : AddSubgroup (GF2 5) where
  carrier := {x : GF2 5 | gf2Trace 5 x = 0}
  add_mem' {x y} hx hy := by
    change gf2Trace 5 (x + y) = 0
    rw [gf2Trace_add, hx, hy, add_zero]
  zero_mem' := gf2Trace_zero 5
  neg_mem' {x} hx := by
    change gf2Trace 5 (-x) = 0
    rw [gf2_neg_eq]; exact hx

noncomputable instance instFintypeGf25KerTr : Fintype gf2_5_kerTr :=
  Fintype.ofFinite gf2_5_kerTr

lemma gf2_5_pow_32_eq (x : GF2 5) : x ^ 32 = x :=
  gf2_pow_card (d := 5) (by norm_num) x

lemma gf2_5_trace_sq (x : GF2 5) : gf2Trace 5 (x ^ 2) = gf2Trace 5 x :=
  gf2Trace_sq (d := 5) (by norm_num) x

lemma gf2_5_trace_pow4 (x : GF2 5) : gf2Trace 5 (x ^ 4) = gf2Trace 5 x := by
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, gf2_5_trace_sq, gf2_5_trace_sq]

lemma gf2_5_trace_pow8 (x : GF2 5) : gf2Trace 5 (x ^ 8) = gf2Trace 5 x := by
  rw [show x ^ 8 = (x ^ 4) ^ 2 by ring, gf2_5_trace_sq, gf2_5_trace_pow4]

lemma gf2_5_trace_pow16 (x : GF2 5) : gf2Trace 5 (x ^ 16) = gf2Trace 5 x := by
  rw [show x ^ 16 = (x ^ 8) ^ 2 by ring, gf2_5_trace_sq, gf2_5_trace_pow8]

lemma gf2_5_trace_one : gf2Trace 5 1 = 1 := by
  simp only [gf2Trace, Fin.sum_univ_five, one_pow]
  have h2 : (1 : GF2 5) + 1 = 0 := gf2_add_self 1
  calc (1 : GF2 5) + 1 + 1 + 1 + 1 = (1 + 1) + (1 + 1) + 1 := by ring
    _ = 1 := by rw [h2, add_zero, zero_add]

lemma gf2_5_trace_expand (x : GF2 5) :
    gf2Trace 5 x = x + x ^ 2 + x ^ 4 + x ^ 8 + x ^ 16 := by
  simp only [gf2Trace, Fin.sum_univ_five]
  norm_num

lemma gf2_5_kerTr_card : Fintype.card gf2_5_kerTr = 16 := by
  classical
  let e : gf2_5_kerTr × Bool ≃ GF2 5 :=
    { toFun := fun p => if p.2 then p.1.1 + 1 else p.1.1
      invFun := fun x =>
        if h : gf2Trace 5 x = 0 then (⟨x, h⟩, false)
        else (⟨x + 1, by
          change gf2Trace 5 (x + 1) = 0
          rw [gf2Trace_add, gf2_5_trace_one]
          have h1 : gf2Trace 5 x = 1 := (gf2Trace_eq_zero_or_one (d := 5) (by norm_num) x).resolve_left h
          rw [h1]; exact gf2_add_self 1⟩, true)
      left_inv := fun ⟨⟨x, hx⟩, b⟩ => by
        cases b
        · have hx' : gf2Trace 5 x = 0 := hx
          change (if h : gf2Trace 5 x = 0 then ((⟨x, h⟩ : gf2_5_kerTr), false) else _) =
            ((⟨x, hx⟩ : gf2_5_kerTr), false)
          simp only [hx', ↓reduceDIte]
        · have hne : gf2Trace 5 (x + 1) ≠ 0 := by
            rw [gf2Trace_add, hx, zero_add, gf2_5_trace_one]; exact one_ne_zero
          simp only [↓reduceIte, hne, ↓reduceDIte, Prod.mk.injEq, and_true]
          apply Subtype.ext
          change x + 1 + 1 = x
          rw [add_assoc, gf2_add_self 1, add_zero]
      right_inv := fun x => by
        by_cases h : gf2Trace 5 x = 0
        · simp [h]
        · simp only [h, ↓reduceDIte, ↓reduceIte]
          rw [add_assoc, gf2_add_self 1, add_zero] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_bool, gf2_fintype_card (d := 5) (by norm_num)] at hcard
  omega

lemma gf2_5_trace_nondeg {a : GF2 5} (ha : ∀ b : GF2 5, gf2Trace 5 (a * b) = 0) : a = 0 := by
  by_contra hne
  obtain ⟨c, hc⟩ := exists_gf2Trace_ne_zero (d := 5) (by norm_num)
  have h0 := ha (a⁻¹ * c)
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at h0
  exact hc h0

lemma gf2_5_traceZ2_eq_zero_iff (x : GF2 5) :
    gf2TraceZ2 5 (by norm_num) x = 0 ↔ gf2Trace 5 x = 0 := by
  change (if gf2Trace 5 x = 0 then (0 : ZMod 2) else 1) = 0 ↔ _
  by_cases h : gf2Trace 5 x = 0 <;> simp [h]

lemma gf2_5_trace_eq_zero_of_mul_kerTr {a : gf2_5_kerTr}
    (h : ∀ b : gf2_5_kerTr, gf2Trace 5 (a.1 * b.1) = 0) : a = 0 := by
  apply Subtype.ext
  apply gf2_5_trace_nondeg
  intro x
  by_cases hx : gf2Trace 5 x = 0
  · exact h ⟨x, hx⟩
  · have hx1 : gf2Trace 5 (x + 1) = 0 := by
      rw [gf2Trace_add, gf2_5_trace_one, (gf2Trace_eq_zero_or_one (d := 5) (by norm_num) x).resolve_left hx]
      exact gf2_add_self 1
    have h0 := h ⟨x + 1, hx1⟩
    rw [mul_add, mul_one, gf2Trace_add, a.2, add_zero] at h0
    exact h0

lemma gf2_5_sq_add_self_ker (x : GF2 5) : x ^ 2 + x = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    have hfac : x * (x - 1) = 0 := by
      have h1 : x * (x - 1) = x ^ 2 - x := by ring
      rw [h1, gf2_sub_eq_add]; exact h
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl)
    · simp
    · simpa using gf2_add_self (1 : GF2 5)

lemma gf2_5_pow4_add_pow8_ker (x : GF2 5) : x ^ 8 + x ^ 4 = 0 ↔ x = 0 ∨ x = 1 := by
  have h1 : x ^ 8 + x ^ 4 = (x ^ 2 + x) ^ 4 := by
    rw [show (x ^ 2 + x) ^ 4 = ((x ^ 2 + x) ^ 2) ^ 2 by ring, gf2_add_sq, gf2_add_sq]
    ring
  rw [h1]
  constructor
  · intro h
    exact (gf2_5_sq_add_self_ker x).mp (eq_zero_of_pow_eq_zero h)
  · intro h
    rw [(gf2_5_sq_add_self_ker x).mpr h, zero_pow (by norm_num)]

lemma gf2_5_sq_add_self_bijective_kerTr :
    Function.Bijective (fun a : gf2_5_kerTr =>
      (⟨a.1 ^ 2 + a.1, by
        change gf2Trace 5 (a.1 ^ 2 + a.1) = 0
        rw [gf2Trace_add, gf2_5_trace_sq, gf2_add_self]⟩ : gf2_5_kerTr)) := by
  have hinj : Function.Injective (fun a : gf2_5_kerTr =>
      (⟨a.1 ^ 2 + a.1, by
        change gf2Trace 5 (a.1 ^ 2 + a.1) = 0
        rw [gf2Trace_add, gf2_5_trace_sq, gf2_add_self]⟩ : gf2_5_kerTr)) := by
    intro a b hab
    have hval : a.1 ^ 2 + a.1 = b.1 ^ 2 + b.1 := congr_arg Subtype.val hab
    have hdiff : (a.1 + b.1) ^ 2 + (a.1 + b.1) = 0 := by
      rw [gf2_add_sq]
      calc a.1 ^ 2 + b.1 ^ 2 + (a.1 + b.1)
          = (a.1 ^ 2 + a.1) + (b.1 ^ 2 + b.1) := by ring
        _ = (b.1 ^ 2 + b.1) + (b.1 ^ 2 + b.1) := by rw [hval]
        _ = 0 := gf2_add_self _
    rcases (gf2_5_sq_add_self_ker (a.1 + b.1)).mp hdiff with h0 | h1
    · apply Subtype.ext
      have := congr_arg (· + b.1) h0
      rw [add_assoc, gf2_add_self, add_zero, zero_add] at this
      exact this
    · exfalso
      have htr := congr_arg (gf2Trace 5) h1
      rw [gf2Trace_add, a.2, b.2, add_zero, gf2_5_trace_one] at htr
      exact zero_ne_one htr
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

lemma gf2_5_quad1_sum_ne_zero (L : gf2_5_kerTr →+ ZMod 2) :
    (∑ a : gf2_5_kerTr,
      (zmod2Sign (gf2TraceZ2 5 (by norm_num) (a.1 ^ 6 + a.1 ^ 5) + L a) : ℂ)) ≠ 0 := by
  let Q : gf2_5_kerTr → ZMod 2 := fun a => gf2TraceZ2 5 (by norm_num) (a.1 ^ 6 + a.1 ^ 5)
  have hpolar : ∀ a b : gf2_5_kerTr, Q (a + b) + Q a + Q b = gf2TraceZ2 5 (by norm_num) (a.1 * b.1) := by
    intro a b
    simp only [Q, ← map_add]
    have htr6 : ∀ x : GF2 5, gf2Trace 5 (x ^ 6) = gf2Trace 5 (x ^ 3) := by
      intro x
      rw [show x ^ 6 = (x ^ 3) ^ 2 by ring, gf2_5_trace_sq]
    have htr_eq : gf2Trace 5 (((a.1 + b.1) ^ 6 + (a.1 + b.1) ^ 5) + (a.1 ^ 6 + a.1 ^ 5) + (b.1 ^ 6 + b.1 ^ 5)) =
        gf2Trace 5 (a.1 * b.1) := by
      have h3 : (a.1 + b.1) ^ 3 + a.1 ^ 3 + b.1 ^ 3 = a.1 * b.1 ^ 2 + b.1 * a.1 ^ 2 := by
        have hsq : (a.1 + b.1) ^ 2 = a.1 ^ 2 + b.1 ^ 2 := gf2_add_sq a.1 b.1
        calc (a.1 + b.1) ^ 3 + a.1 ^ 3 + b.1 ^ 3
            = (a.1 + b.1) * (a.1 + b.1) ^ 2 + a.1 ^ 3 + b.1 ^ 3 := by ring
          _ = (a.1 + b.1) * (a.1 ^ 2 + b.1 ^ 2) + a.1 ^ 3 + b.1 ^ 3 := by rw [hsq]
          _ = (a.1 ^ 3 + a.1 ^ 3) + (b.1 ^ 3 + b.1 ^ 3) + (a.1 * b.1 ^ 2 + b.1 * a.1 ^ 2) := by ring
          _ = a.1 * b.1 ^ 2 + b.1 * a.1 ^ 2 := by rw [gf2_add_self, gf2_add_self, add_zero, zero_add]
      have h5 : (a.1 + b.1) ^ 5 + a.1 ^ 5 + b.1 ^ 5 = a.1 * b.1 ^ 4 + b.1 * a.1 ^ 4 := by
        have h4 : (a.1 + b.1) ^ 4 = a.1 ^ 4 + b.1 ^ 4 := by
          rw [show (a.1 + b.1) ^ 4 = ((a.1 + b.1) ^ 2) ^ 2 by ring, gf2_add_sq, gf2_add_sq]
          ring
        calc (a.1 + b.1) ^ 5 + a.1 ^ 5 + b.1 ^ 5
            = (a.1 + b.1) * (a.1 + b.1) ^ 4 + a.1 ^ 5 + b.1 ^ 5 := by ring
          _ = (a.1 + b.1) * (a.1 ^ 4 + b.1 ^ 4) + a.1 ^ 5 + b.1 ^ 5 := by rw [h4]
          _ = (a.1 ^ 5 + a.1 ^ 5) + (b.1 ^ 5 + b.1 ^ 5) + (a.1 * b.1 ^ 4 + b.1 * a.1 ^ 4) := by ring
          _ = a.1 * b.1 ^ 4 + b.1 * a.1 ^ 4 := by rw [gf2_add_self, gf2_add_self, add_zero, zero_add]
      have hrearr : ((a.1 + b.1) ^ 6 + (a.1 + b.1) ^ 5) + (a.1 ^ 6 + a.1 ^ 5) + (b.1 ^ 6 + b.1 ^ 5) =
          ((a.1 + b.1) ^ 6 + a.1 ^ 6 + b.1 ^ 6) + ((a.1 + b.1) ^ 5 + a.1 ^ 5 + b.1 ^ 5) := by ring
      rw [hrearr, gf2Trace_add, gf2Trace_add, gf2Trace_add, htr6, htr6, htr6, ← gf2Trace_add, ← gf2Trace_add,
        h3, h5, gf2Trace_add, gf2Trace_add]
      have h16 : gf2Trace 5 (a.1 * b.1 ^ 2) = gf2Trace 5 (a.1 ^ 16 * b.1) := by
        rw [← gf2_5_trace_pow16 (a.1 * b.1 ^ 2), show (a.1 * b.1 ^ 2) ^ 16 = a.1 ^ 16 * b.1 ^ 32 by ring,
          gf2_5_pow_32_eq]
      have h8 : gf2Trace 5 (a.1 * b.1 ^ 4) = gf2Trace 5 (a.1 ^ 8 * b.1) := by
        rw [← gf2_5_trace_pow8 (a.1 * b.1 ^ 4), show (a.1 * b.1 ^ 4) ^ 8 = a.1 ^ 8 * b.1 ^ 32 by ring,
          gf2_5_pow_32_eq]
      rw [h16, h8, ← gf2Trace_add, ← gf2Trace_add, ← gf2Trace_add]
      have hsum_a : a.1 ^ 2 + a.1 ^ 4 + a.1 ^ 8 + a.1 ^ 16 = a.1 := by
        have ht := gf2_5_trace_expand a.1
        rw [a.2] at ht
        have h1 := congr_arg (· + a.1) ht.symm
        rw [zero_add] at h1
        calc a.1 ^ 2 + a.1 ^ 4 + a.1 ^ 8 + a.1 ^ 16
            = (a.1 + a.1 ^ 2 + a.1 ^ 4 + a.1 ^ 8 + a.1 ^ 16) + a.1 := by
              rw [show (a.1 + a.1 ^ 2 + a.1 ^ 4 + a.1 ^ 8 + a.1 ^ 16) + a.1 =
                (a.1 + a.1) + (a.1 ^ 2 + a.1 ^ 4 + a.1 ^ 8 + a.1 ^ 16) by ring,
                gf2_add_self, zero_add]
          _ = a.1 := h1
      have hfac : a.1 ^ 16 * b.1 + b.1 * a.1 ^ 2 + (a.1 ^ 8 * b.1 + b.1 * a.1 ^ 4) =
          (a.1 ^ 2 + a.1 ^ 4 + a.1 ^ 8 + a.1 ^ 16) * b.1 := by ring
      rw [hfac, hsum_a]
    change (if gf2Trace 5 (((a.1 + b.1) ^ 6 + (a.1 + b.1) ^ 5) + (a.1 ^ 6 + a.1 ^ 5) + (b.1 ^ 6 + b.1 ^ 5)) = 0
      then (0 : ZMod 2) else 1) = (if gf2Trace 5 (a.1 * b.1) = 0 then 0 else 1)
    rw [htr_eq]
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hbilin : ∀ x y z : gf2_5_kerTr,
      Q (x + y + z) + Q (x + y) + Q (x + z) + Q (y + z) + Q x + Q y + Q z = 0 := by
    intro x y z
    have h1 := hpolar (x + y) z
    have h2 := hpolar x z
    have h3 := hpolar y z
    have hadd : gf2TraceZ2 5 (by norm_num) ((x.1 + y.1) * z.1) =
        gf2TraceZ2 5 (by norm_num) (x.1 * z.1) + gf2TraceZ2 5 (by norm_num) (y.1 * z.1) := by
      rw [add_mul, map_add]
    have hcomb : (Q (x + y + z) + Q (x + y) + Q z) + (Q (x + z) + Q x + Q z) + (Q (y + z) + Q y + Q z) = 0 := by
      rw [h1, h2, h3]
      change gf2TraceZ2 5 (by norm_num) ((x.1 + y.1) * z.1) + _ + _ = 0
      rw [hadd]
      set u := gf2TraceZ2 5 (by norm_num) (x.1 * z.1)
      set v := gf2TraceZ2 5 (by norm_num) (y.1 * z.1)
      calc (u + v) + u + v = (u + u) + (v + v) := by ring
        _ = 0 := by rw [zmod2_add_self u, zmod2_add_self v, add_zero]
    have hqz : Q z + Q z = 0 := zmod2_add_self (Q z)
    calc Q (x + y + z) + Q (x + y) + Q (x + z) + Q (y + z) + Q x + Q y + Q z
        = (Q (x + y + z) + Q (x + y) + Q (x + z) + Q (y + z) + Q x + Q y + Q z) + (Q z + Q z) := by
            rw [hqz, add_zero]
      _ = (Q (x + y + z) + Q (x + y) + Q z) + (Q (x + z) + Q x + Q z) + (Q (y + z) + Q y + Q z) := by ring
      _ = 0 := hcomb
  have hnondeg : ∀ z : gf2_5_kerTr, (∀ x : gf2_5_kerTr, Q (x + z) + Q x + Q z = 0) → z = 0 := by
    intro z hz
    apply gf2_5_trace_eq_zero_of_mul_kerTr
    intro b
    have h0 := hz b
    rw [hpolar, gf2_5_traceZ2_eq_zero_iff, mul_comm] at h0
    exact h0
  have hsq := quad_sum_sq_general Q hQ0 hbilin hnondeg L
  rw [gf2_5_kerTr_card] at hsq
  intro hzero
  have hint : (∑ a : gf2_5_kerTr, zmod2Sign (Q a + L a)) = 0 := by
    have hc : ((∑ a : gf2_5_kerTr, zmod2Sign (Q a + L a) : ℤ) : ℂ) = 0 := by
      simpa only [Int.cast_sum] using hzero
    exact_mod_cast hc
  rw [hint] at hsq
  norm_num at hsq

lemma gf2_5_quad2_sum_ne_zero (L : gf2_5_kerTr →+ ZMod 2) :
    (∑ a : gf2_5_kerTr,
      (zmod2Sign (gf2TraceZ2 5 (by norm_num) (a.1 ^ 9 + a.1 ^ 12) + L a) : ℂ)) ≠ 0 := by
  let Q : gf2_5_kerTr → ZMod 2 := fun a => gf2TraceZ2 5 (by norm_num) (a.1 ^ 9 + a.1 ^ 12)
  have hpolar : ∀ a b : gf2_5_kerTr, Q (a + b) + Q a + Q b = gf2TraceZ2 5 (by norm_num) (a.1 * b.1) := by
    intro a b
    simp only [Q, ← map_add]
    have htr12 : ∀ x : GF2 5, gf2Trace 5 (x ^ 12) = gf2Trace 5 (x ^ 3) := by
      intro x
      rw [show x ^ 12 = (x ^ 3) ^ 4 by ring, gf2_5_trace_pow4]
    have htr_eq : gf2Trace 5 (((a.1 + b.1) ^ 9 + (a.1 + b.1) ^ 12) + (a.1 ^ 9 + a.1 ^ 12) + (b.1 ^ 9 + b.1 ^ 12)) =
        gf2Trace 5 (a.1 * b.1) := by
      have h3 : (a.1 + b.1) ^ 3 + a.1 ^ 3 + b.1 ^ 3 = a.1 * b.1 ^ 2 + b.1 * a.1 ^ 2 := by
        have hsq : (a.1 + b.1) ^ 2 = a.1 ^ 2 + b.1 ^ 2 := gf2_add_sq a.1 b.1
        calc (a.1 + b.1) ^ 3 + a.1 ^ 3 + b.1 ^ 3
            = (a.1 + b.1) * (a.1 + b.1) ^ 2 + a.1 ^ 3 + b.1 ^ 3 := by ring
          _ = (a.1 + b.1) * (a.1 ^ 2 + b.1 ^ 2) + a.1 ^ 3 + b.1 ^ 3 := by rw [hsq]
          _ = (a.1 ^ 3 + a.1 ^ 3) + (b.1 ^ 3 + b.1 ^ 3) + (a.1 * b.1 ^ 2 + b.1 * a.1 ^ 2) := by ring
          _ = a.1 * b.1 ^ 2 + b.1 * a.1 ^ 2 := by rw [gf2_add_self, gf2_add_self, add_zero, zero_add]
      have h9 : (a.1 + b.1) ^ 9 + a.1 ^ 9 + b.1 ^ 9 = a.1 * b.1 ^ 8 + b.1 * a.1 ^ 8 := by
        have h8 : (a.1 + b.1) ^ 8 = a.1 ^ 8 + b.1 ^ 8 := by
          rw [show (a.1 + b.1) ^ 8 = (((a.1 + b.1) ^ 2) ^ 2) ^ 2 by ring, gf2_add_sq, gf2_add_sq, gf2_add_sq]
          ring
        calc (a.1 + b.1) ^ 9 + a.1 ^ 9 + b.1 ^ 9
            = (a.1 + b.1) * (a.1 + b.1) ^ 8 + a.1 ^ 9 + b.1 ^ 9 := by ring
          _ = (a.1 + b.1) * (a.1 ^ 8 + b.1 ^ 8) + a.1 ^ 9 + b.1 ^ 9 := by rw [h8]
          _ = (a.1 ^ 9 + a.1 ^ 9) + (b.1 ^ 9 + b.1 ^ 9) + (a.1 * b.1 ^ 8 + b.1 * a.1 ^ 8) := by ring
          _ = a.1 * b.1 ^ 8 + b.1 * a.1 ^ 8 := by rw [gf2_add_self, gf2_add_self, add_zero, zero_add]
      have hrearr : ((a.1 + b.1) ^ 9 + (a.1 + b.1) ^ 12) + (a.1 ^ 9 + a.1 ^ 12) + (b.1 ^ 9 + b.1 ^ 12) =
          ((a.1 + b.1) ^ 9 + a.1 ^ 9 + b.1 ^ 9) + ((a.1 + b.1) ^ 12 + a.1 ^ 12 + b.1 ^ 12) := by ring
      have h12 : gf2Trace 5 ((a.1 + b.1) ^ 12 + a.1 ^ 12 + b.1 ^ 12) =
          gf2Trace 5 ((a.1 + b.1) ^ 3 + a.1 ^ 3 + b.1 ^ 3) := by
        rw [gf2Trace_add, gf2Trace_add, htr12, htr12, htr12, ← gf2Trace_add, ← gf2Trace_add]
      rw [hrearr, gf2Trace_add, h9, h12, h3, gf2Trace_add, gf2Trace_add]
      have h16 : gf2Trace 5 (a.1 * b.1 ^ 2) = gf2Trace 5 (a.1 ^ 16 * b.1) := by
        rw [← gf2_5_trace_pow16 (a.1 * b.1 ^ 2), show (a.1 * b.1 ^ 2) ^ 16 = a.1 ^ 16 * b.1 ^ 32 by ring,
          gf2_5_pow_32_eq]
      have h4 : gf2Trace 5 (a.1 * b.1 ^ 8) = gf2Trace 5 (a.1 ^ 4 * b.1) := by
        rw [← gf2_5_trace_pow4 (a.1 * b.1 ^ 8), show (a.1 * b.1 ^ 8) ^ 4 = a.1 ^ 4 * b.1 ^ 32 by ring,
          gf2_5_pow_32_eq]
      rw [h16, h4, ← gf2Trace_add, ← gf2Trace_add, ← gf2Trace_add]
      have hsum_a : a.1 ^ 2 + a.1 ^ 4 + a.1 ^ 8 + a.1 ^ 16 = a.1 := by
        have ht := gf2_5_trace_expand a.1
        rw [a.2] at ht
        have h1 := congr_arg (· + a.1) ht.symm
        rw [zero_add] at h1
        calc a.1 ^ 2 + a.1 ^ 4 + a.1 ^ 8 + a.1 ^ 16
            = (a.1 + a.1 ^ 2 + a.1 ^ 4 + a.1 ^ 8 + a.1 ^ 16) + a.1 := by
              rw [show (a.1 + a.1 ^ 2 + a.1 ^ 4 + a.1 ^ 8 + a.1 ^ 16) + a.1 =
                (a.1 + a.1) + (a.1 ^ 2 + a.1 ^ 4 + a.1 ^ 8 + a.1 ^ 16) by ring,
                gf2_add_self, zero_add]
          _ = a.1 := h1
      have hfac : a.1 ^ 4 * b.1 + b.1 * a.1 ^ 8 + (a.1 ^ 16 * b.1 + b.1 * a.1 ^ 2) =
          (a.1 ^ 2 + a.1 ^ 4 + a.1 ^ 8 + a.1 ^ 16) * b.1 := by ring
      rw [hfac, hsum_a]
    change (if gf2Trace 5 (((a.1 + b.1) ^ 9 + (a.1 + b.1) ^ 12) + (a.1 ^ 9 + a.1 ^ 12) + (b.1 ^ 9 + b.1 ^ 12)) = 0
      then (0 : ZMod 2) else 1) = (if gf2Trace 5 (a.1 * b.1) = 0 then 0 else 1)
    rw [htr_eq]
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hbilin : ∀ x y z : gf2_5_kerTr,
      Q (x + y + z) + Q (x + y) + Q (x + z) + Q (y + z) + Q x + Q y + Q z = 0 := by
    intro x y z
    have h1 := hpolar (x + y) z
    have h2 := hpolar x z
    have h3 := hpolar y z
    have hadd : gf2TraceZ2 5 (by norm_num) ((x.1 + y.1) * z.1) =
        gf2TraceZ2 5 (by norm_num) (x.1 * z.1) + gf2TraceZ2 5 (by norm_num) (y.1 * z.1) := by
      rw [add_mul, map_add]
    have hcomb : (Q (x + y + z) + Q (x + y) + Q z) + (Q (x + z) + Q x + Q z) + (Q (y + z) + Q y + Q z) = 0 := by
      rw [h1, h2, h3]
      change gf2TraceZ2 5 (by norm_num) ((x.1 + y.1) * z.1) + _ + _ = 0
      rw [hadd]
      set u := gf2TraceZ2 5 (by norm_num) (x.1 * z.1)
      set v := gf2TraceZ2 5 (by norm_num) (y.1 * z.1)
      calc (u + v) + u + v = (u + u) + (v + v) := by ring
        _ = 0 := by rw [zmod2_add_self u, zmod2_add_self v, add_zero]
    have hqz : Q z + Q z = 0 := zmod2_add_self (Q z)
    calc Q (x + y + z) + Q (x + y) + Q (x + z) + Q (y + z) + Q x + Q y + Q z
        = (Q (x + y + z) + Q (x + y) + Q (x + z) + Q (y + z) + Q x + Q y + Q z) + (Q z + Q z) := by
            rw [hqz, add_zero]
      _ = (Q (x + y + z) + Q (x + y) + Q z) + (Q (x + z) + Q x + Q z) + (Q (y + z) + Q y + Q z) := by ring
      _ = 0 := hcomb
  have hnondeg : ∀ z : gf2_5_kerTr, (∀ x : gf2_5_kerTr, Q (x + z) + Q x + Q z = 0) → z = 0 := by
    intro z hz
    apply gf2_5_trace_eq_zero_of_mul_kerTr
    intro b
    have h0 := hz b
    rw [hpolar, gf2_5_traceZ2_eq_zero_iff, mul_comm] at h0
    exact h0
  have hsq := quad_sum_sq_general Q hQ0 hbilin hnondeg L
  rw [gf2_5_kerTr_card] at hsq
  intro hzero
  have hint : (∑ a : gf2_5_kerTr, zmod2Sign (Q a + L a)) = 0 := by
    have hc : ((∑ a : gf2_5_kerTr, zmod2Sign (Q a + L a) : ℤ) : ℂ) = 0 := by
      simpa only [Int.cast_sum] using hzero
    exact_mod_cast hc
  rw [hint] at hsq
  norm_num at hsq

/-- Convenience helper: a `GF2 5`-valued trace character `x ↦ zmod2Sign (Tr(x))` on `ℂ`. -/
noncomputable def gf2_5_trSign (x : GF2 5) : ℂ :=
  (zmod2Sign (gf2TraceZ2 5 (by norm_num) x) : ℂ)

lemma gf2_5_trSign_zero : gf2_5_trSign 0 = 1 := by
  simp [gf2_5_trSign, zmod2Sign_zero]

lemma gf2_5_trSign_add (x y : GF2 5) : gf2_5_trSign (x + y) = gf2_5_trSign x * gf2_5_trSign y := by
  simp only [gf2_5_trSign, map_add, zmod2Sign_add, Int.cast_mul]

lemma gf2_5_trSign_pm (x : GF2 5) : gf2_5_trSign x = 1 ∨ gf2_5_trSign x = -1 := by
  simp only [gf2_5_trSign, zmod2Sign]
  split_ifs <;> simp

lemma gf2_5_trSign_ne_zero (x : GF2 5) : gf2_5_trSign x ≠ 0 := by
  rcases gf2_5_trSign_pm x with h | h <;> rw [h] <;> norm_num

lemma gf2_5_trSign_eq_one_iff (x : GF2 5) : gf2_5_trSign x = 1 ↔ gf2Trace 5 x = 0 := by
  simp only [gf2_5_trSign, zmod2Sign]
  by_cases h : gf2Trace 5 x = 0
  · have hz : gf2TraceZ2 5 (by norm_num) x = 0 := (gf2_5_traceZ2_eq_zero_iff x).mpr h
    simp [h, hz]
  · have hz : gf2TraceZ2 5 (by norm_num) x ≠ 0 := fun h0 => h ((gf2_5_traceZ2_eq_zero_iff x).mp h0)
    simp only [hz, ↓reduceIte, Int.cast_neg, Int.cast_one, h, iff_false]
    norm_num

lemma gf2_5_trSign_sum_kerTr_eq_zero {c : GF2 5} (hc_ne : c ≠ 0) (hc_tr : gf2Trace 5 c = 0) :
    (∑ a : gf2_5_kerTr, gf2_5_trSign (a.1 * c)) = 0 := by
  have hex : ∃ a₀ : gf2_5_kerTr, gf2Trace 5 (a₀.1 * c) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (⟨c, hc_tr⟩ : gf2_5_kerTr) = 0 :=
      gf2_5_trace_eq_zero_of_mul_kerTr fun b => by rw [mul_comm]; exact hall b
    exact hc_ne (congr_arg Subtype.val h0)
  obtain ⟨a₀, ha₀⟩ := hex
  have hneg : gf2_5_trSign (a₀.1 * c) = -1 := by
    rcases gf2_5_trSign_pm (a₀.1 * c) with h1 | hm1
    · exact absurd ((gf2_5_trSign_eq_one_iff _).mp h1) ha₀
    · exact hm1
  have hshift : (∑ a : gf2_5_kerTr, gf2_5_trSign (a.1 * c)) =
      -(∑ a : gf2_5_kerTr, gf2_5_trSign (a.1 * c)) := by
    calc (∑ a : gf2_5_kerTr, gf2_5_trSign (a.1 * c))
        = ∑ a : gf2_5_kerTr, gf2_5_trSign ((a₀ + a).1 * c) :=
          (Fintype.sum_equiv (Equiv.addLeft a₀) _ _ fun _ => rfl).symm
      _ = ∑ a : gf2_5_kerTr, gf2_5_trSign (a₀.1 * c) * gf2_5_trSign (a.1 * c) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          change gf2_5_trSign ((a₀.1 + a.1) * c) = _
          rw [add_mul, gf2_5_trSign_add]
      _ = -(∑ a : gf2_5_kerTr, gf2_5_trSign (a.1 * c)) := by
          simp_rw [hneg, neg_one_mul, Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * ∑ a : gf2_5_kerTr, gf2_5_trSign (a.1 * c) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### Part 2: Exact Normal-Subgroup Clifford Induction Formula -/

lemma isIrreducible_of_rep_equiv {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : V ≃ₗ[ℂ] W) (hcomm : ∀ g : G, ∀ v : V, e (ρ g v) = σ g (e v))
    (hρ : ρ.IsIrreducible) : σ.IsIrreducible := by
  let oiso : Subrepresentation σ ≃o Subrepresentation ρ :=
    { toFun := fun S =>
        { toSubmodule := S.toSubmodule.comap e.toLinearMap
          apply_mem_toSubmodule := fun g v hv => by
            change e (ρ g v) ∈ S.toSubmodule
            rw [hcomm g v]
            exact S.apply_mem_toSubmodule g hv }
      invFun := fun S =>
        { toSubmodule := S.toSubmodule.map e.toLinearMap
          apply_mem_toSubmodule := fun g w hw => by
            rcases hw with ⟨v, hv, rfl⟩
            exact ⟨ρ g v, S.apply_mem_toSubmodule g hv, hcomm g v⟩ }
      left_inv := fun S => by
        apply Subrepresentation.toSubmodule_injective
        ext w; simp only [Submodule.mem_map, Submodule.mem_comap]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hw; exact ⟨e.symm w, by simpa using hw, e.apply_symm_apply w⟩
      right_inv := fun S => by
        apply Subrepresentation.toSubmodule_injective
        ext v; simp only [Submodule.mem_comap, Submodule.mem_map]
        constructor
        · rintro ⟨v', hv', hv'e⟩; rwa [← e.injective hv'e]
        · intro hv; exact ⟨v, hv, rfl⟩
      map_rel_iff' := by
        intro S₁ S₂
        change S₁.toSubmodule.comap e.toLinearMap ≤ S₂.toSubmodule.comap e.toLinearMap ↔
          S₁.toSubmodule ≤ S₂.toSubmodule
        constructor
        · intro h w hw; exact h (x := e.symm w) (by simpa using hw) |> fun h' => by simpa using h'
        · intro h v hv; exact h hv }
  exact oiso.isSimpleOrder_iff.mpr hρ

/-- Exact character formula for an induced representation `indRep T η` from a normal subgroup `T ◁ G`. -/
lemma indRep_character_of_normal {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Subgroup G) [T.Normal] (η : Representation ℂ T V) :
    (∀ g : G, g ∉ T → (indRep T η).character g = 0) ∧
    (∀ (g : G) (hg : g ∈ T),
      (indRep T η).character g =
        letI : Fintype (G ⧸ T) := Fintype.ofFinite _
        ∑ q : G ⧸ T, η.character ⟨q.out⁻¹ * g * q.out, by
          simpa using Subgroup.Normal.conj_mem inferInstance g hg q.out⁻¹⟩) := by
  classical
  let _ : Fintype (G ⧸ T) := Fintype.ofFinite _
  let bV := Module.finBasis ℂ V
  let e := indSpaceEquiv T η
  let bProd : Module.Basis ((_ : G ⧸ T) × Fin (Module.finrank ℂ V)) ℂ (G ⧸ T → V) :=
    Pi.basis (fun _ : G ⧸ T => bV)
  let b : Module.Basis ((_ : G ⧸ T) × Fin (Module.finrank ℂ V)) ℂ (IndSpace T η) :=
    bProd.map e.symm
  have hbasis_apply : ∀ (q : G ⧸ T) (i : Fin (Module.finrank ℂ V)),
      b ⟨q, i⟩ = e.symm (Pi.single q (bV i)) := by
    intro q i
    simp only [b, bProd, Module.Basis.map_apply, Pi.basis_apply]
  constructor
  · intro g hg
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b (indRep T η g), Matrix.trace]
    refine Finset.sum_eq_zero fun qi _ => ?_
    rcases qi with ⟨q, i⟩
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hev : e (indRep T η g (b ⟨q, i⟩)) q = 0 := by
      rw [hbasis_apply]
      change (e.symm (Pi.single (M := fun _ : G ⧸ T => V) q (bV i))).1 (q.out⁻¹ * g) = 0
      have hq_ne : QuotientGroup.mk (g⁻¹ * q.out) ≠ q := by
        intro heq
        have h1 : (QuotientGroup.mk q.out : G ⧸ T) = q := QuotientGroup.out_eq' q
        conv_rhs at heq => rw [← h1]
        rw [QuotientGroup.eq] at heq
        have hinv : q.out⁻¹ * g * q.out ∈ T := by
          have : (g⁻¹ * q.out)⁻¹ * q.out = q.out⁻¹ * g * q.out := by group
          rwa [this] at heq
        have hg_in : g ∈ T := by
          have := Subgroup.Normal.conj_mem inferInstance _ hinv q.out
          have hsimp : q.out * (q.out⁻¹ * g * q.out) * q.out⁻¹ = g := by group
          rwa [hsimp] at this
        exact hg hg_in
      set q' : G ⧸ T := QuotientGroup.mk (g⁻¹ * q.out)
      have hmem' : (q.out⁻¹ * g) * q'.out ∈ T := by
        have hq' : (QuotientGroup.mk q'.out : G ⧸ T) = QuotientGroup.mk (g⁻¹ * q.out) :=
          QuotientGroup.out_eq' q'
        rw [QuotientGroup.eq] at hq'
        have h1 : (q'.out⁻¹ * (g⁻¹ * q.out))⁻¹ ∈ T := T.inv_mem hq'
        have h2 : (q'.out⁻¹ * (g⁻¹ * q.out))⁻¹ = (q.out⁻¹ * g) * q'.out := by group
        rwa [h2] at h1
      have hsplit : q.out⁻¹ * g = ((q.out⁻¹ * g) * q'.out) * q'.out⁻¹ := by group
      rw [hsplit, (e.symm (Pi.single (M := fun _ : G ⧸ T => V) q (bV i))).2 ⟨_, hmem'⟩ q'.out⁻¹]
      have heval' : (e.symm (Pi.single (M := fun _ : G ⧸ T => V) q (bV i))).1 q'.out⁻¹ =
          Pi.single (M := fun _ : G ⧸ T => V) q (bV i) q' :=
        congr_fun (e.apply_symm_apply (Pi.single (M := fun _ : G ⧸ T => V) q (bV i))) q'
      rw [heval', Pi.single_eq_of_ne hq_ne, map_zero]
    have hrepr : b.repr (indRep T η g (b ⟨q, i⟩)) ⟨q, i⟩ = bV.repr (e (indRep T η g (b ⟨q, i⟩)) q) i := by
      simp [b, bProd, Pi.basis_repr]
    rw [hrepr, hev, map_zero, Finsupp.zero_apply]
  · intro g hg
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b (indRep T η g), Matrix.trace,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hmem : q.out⁻¹ * g * q.out ∈ T := by
      simpa using Subgroup.Normal.conj_mem inferInstance g hg q.out⁻¹
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ bV (η ⟨q.out⁻¹ * g * q.out, hmem⟩),
      Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hrepr : b.repr (indRep T η g (b ⟨q, i⟩)) ⟨q, i⟩ = bV.repr (e (indRep T η g (b ⟨q, i⟩)) q) i := by
      simp [b, bProd, Pi.basis_repr]
    rw [hrepr]
    congr 2
    rw [hbasis_apply]
    change (e.symm (Pi.single (M := fun _ : G ⧸ T => V) q (bV i))).1 (q.out⁻¹ * g) =
      η ⟨q.out⁻¹ * g * q.out, hmem⟩ (bV i)
    have hsplit : q.out⁻¹ * g = (q.out⁻¹ * g * q.out) * q.out⁻¹ := by group
    nth_rw 1 [hsplit]
    rw [(e.symm (Pi.single (M := fun _ : G ⧸ T => V) q (bV i))).2 ⟨q.out⁻¹ * g * q.out, hmem⟩ q.out⁻¹]
    have heval : (e.symm (Pi.single (M := fun _ : G ⧸ T => V) q (bV i))).1 q.out⁻¹ =
        Pi.single (M := fun _ : G ⧸ T => V) q (bV i) q :=
      congr_fun (e.apply_symm_apply (Pi.single (M := fun _ : G ⧸ T => V) q (bV i))) q
    rw [heval, Pi.single_eq_same]

/-- Full Clifford induction from an abelian normal subgroup `A ◁ G` whose inertia subgroup
`T = inertiaSubgroup A lam` is normal in `G`: gives the exact induced character formula. -/
theorem clifford_normal_induced_char {G : Type} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A]
    {d : ℕ} (σ : Representation ℂ G (Fin d → ℂ)) (hσ : σ.IsIrreducible)
    (lam : A →* ℂˣ)
    (hlam_eig : ∃ v : Fin d → ℂ, v ≠ 0 ∧ ∀ a : A, σ a.1 v = (lam a : ℂ) • v)
    [hT_norm : (inertiaSubgroup A lam).Normal] :
    ∃ (d₀ : ℕ) (η : Representation ℂ (inertiaSubgroup A lam) (Fin d₀ → ℂ)),
      A ≤ inertiaSubgroup A lam ∧
      η.IsIrreducible ∧
      d = (inertiaSubgroup A lam).index * d₀ ∧
      (∀ (a : A) (ha : a.1 ∈ inertiaSubgroup A lam), η ⟨a.1, ha⟩ = (lam a : ℂ) • 1) ∧
      (∀ (t : inertiaSubgroup A lam) (a : A) (ha : a.1 ∈ inertiaSubgroup A lam),
        η.character (t * ⟨a.1, ha⟩) = (lam a : ℂ) * η.character t) ∧
      (∀ g : G, g ∉ inertiaSubgroup A lam → σ.character g = 0) ∧
      (∀ (g : G) (hg : g ∈ inertiaSubgroup A lam),
        σ.character g =
          letI : Fintype (G ⧸ inertiaSubgroup A lam) := Fintype.ofFinite _
          ∑ q : G ⧸ inertiaSubgroup A lam,
            η.character ⟨q.out⁻¹ * g * q.out, by
              simpa using Subgroup.Normal.conj_mem inferInstance g hg q.out⁻¹⟩) := by
  classical
  set T := inertiaSubgroup A lam
  have hAT : A ≤ T := by
    intro a ha b
    have hcomm : a⁻¹ * b.1 * a = b.1 := by
      have hc := (inferInstance : IsMulCommutative A).is_comm.comm ⟨a, ha⟩ b
      have hc' : a * b.1 = b.1 * a := congr_arg Subtype.val hc
      calc a⁻¹ * b.1 * a = a⁻¹ * (b.1 * a) := by group
        _ = a⁻¹ * (a * b.1) := by rw [hc']
        _ = b.1 := by group
    have heq : (⟨a⁻¹ * b.1 * a, by simpa using Subgroup.Normal.conj_mem inferInstance b.1 b.2 a⁻¹⟩ : A) = b :=
      Subtype.ext hcomm
    rw [heq]
  let Wsub : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {v | ∀ a : A, σ a.1 v = (lam a : ℂ) • v}
      add_mem' := fun {u v} hu hv a => by rw [map_add, hu a, hv a, smul_add]
      zero_mem' := fun a => by simp
      smul_mem' := fun c {v} hv a => by rw [map_smul, hv a, smul_comm] }
  let W : Subrepresentation (σ.comp T.subtype) :=
    { toSubmodule := Wsub
      apply_mem_toSubmodule := fun t v hv a => by
        change σ a.1 (σ t.1 v) = (lam a : ℂ) • σ t.1 v
        have hmem : t.1⁻¹ * a.1 * t.1 ∈ A := by
          simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 t.1⁻¹
        have hsplit : a.1 * t.1 = t.1 * (t.1⁻¹ * a.1 * t.1) := by group
        rw [← Module.End.mul_apply, ← map_mul, hsplit, map_mul, Module.End.mul_apply,
          hv ⟨t.1⁻¹ * a.1 * t.1, hmem⟩, map_smul, t.2 a] }
  have hW_nt : Nontrivial W.toSubmodule := by
    obtain ⟨v, hv0, hveig⟩ := hlam_eig
    exact ⟨⟨⟨v, hveig⟩, 0, fun h => hv0 (congr_arg Subtype.val h)⟩⟩
  obtain ⟨U, hU_irr⟩ := exists_irr_subrep_of_nontrivial W.toRepresentation hW_nt
  let _ : Module.Free ℂ U.toSubmodule := Module.Free.of_divisionRing ℂ U.toSubmodule
  let d₀ := Module.finrank ℂ U.toSubmodule
  let eU : U.toSubmodule ≃ₗ[ℂ] (Fin d₀ → ℂ) := (Module.finBasis ℂ U.toSubmodule).equivFun
  let η : Representation ℂ T (Fin d₀ → ℂ) :=
    { toFun := fun t => eU.toLinearMap ∘ₗ U.toRepresentation t ∘ₗ eU.symm.toLinearMap
      map_one' := by apply LinearMap.ext; intro x; simp
      map_mul' := fun t₁ t₂ => by apply LinearMap.ext; intro x; simp [map_mul] }
  have hη_irr : η.IsIrreducible :=
    isIrreducible_of_rep_equiv eU (fun t v => by simp [η]) hU_irr
  have hη_A : ∀ (a : A) (ha : a.1 ∈ T), η ⟨a.1, ha⟩ = (lam a : ℂ) • 1 := by
    intro a ha
    apply LinearMap.ext; intro x
    change eU (U.toRepresentation ⟨a.1, ha⟩ (eU.symm x)) = (lam a : ℂ) • x
    have hact : U.toRepresentation ⟨a.1, ha⟩ (eU.symm x) = (lam a : ℂ) • (eU.symm x) := by
      apply Subtype.ext; apply Subtype.ext
      exact (eU.symm x).1.2 a
    rw [hact, map_smul, eU.apply_symm_apply]
  have hη_mulA : ∀ (t : T) (a : A) (ha : a.1 ∈ T),
      η.character (t * ⟨a.1, ha⟩) = (lam a : ℂ) * η.character t := by
    intro t a ha
    rw [Representation.character, map_mul, hη_A a ha, Algebra.mul_smul_comm, mul_one,
      map_smul, smul_eq_mul, ← Representation.character]
  have hd₀_pos : 0 < d₀ := by
    by_contra h0
    have h0' : d₀ = 0 := by omega
    have hsub : Subsingleton (Fin d₀ → ℂ) := by rw [h0']; infer_instance
    have hne : (⊥ : Subrepresentation η) ≠ ⊤ := hη_irr.bot_ne_top
    apply hne
    exact le_antisymm bot_le (fun v _ => by rw [Subsingleton.elim v 0]; exact Submodule.zero_mem _)
  have hinert : ∀ g : G, (∀ t : T,
      η.character ⟨g * t.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance t.1 t.2 g⟩ =
        η.character t) → g ∈ T := by
    intro g hg a
    have hmemA : g⁻¹ * a.1 * g ∈ A := by
      simpa using Subgroup.Normal.conj_mem inferInstance a.1 a.2 g⁻¹
    have h1 := hg ⟨g⁻¹ * a.1 * g, hAT hmemA⟩
    have hconj : (⟨g * (g⁻¹ * a.1 * g) * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ (hAT hmemA) g⟩ : T) =
        ⟨a.1, hAT a.2⟩ := by apply Subtype.ext; change g * (g⁻¹ * a.1 * g) * g⁻¹ = a.1; group
    rw [hconj] at h1
    have hL : η.character ⟨a.1, hAT a.2⟩ = (lam a : ℂ) * (d₀ : ℂ) := by
      rw [Representation.character, hη_A a (hAT a.2), map_smul, LinearMap.trace_one,
        Module.finrank_fin_fun, smul_eq_mul]
    have hR : η.character ⟨g⁻¹ * a.1 * g, hAT hmemA⟩ = (lam ⟨g⁻¹ * a.1 * g, hmemA⟩ : ℂ) * (d₀ : ℂ) := by
      rw [Representation.character, hη_A ⟨g⁻¹ * a.1 * g, hmemA⟩ (hAT hmemA), map_smul,
        LinearMap.trace_one, Module.finrank_fin_fun, smul_eq_mul]
    rw [hL, hR] at h1
    have hc : (lam a : ℂ) = (lam ⟨g⁻¹ * a.1 * g, hmemA⟩ : ℂ) :=
      mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd₀_pos)) h1
    exact Units.ext hc.symm
  have hind_irr : (indRep T η).IsIrreducible :=
    indRep_isIrreducible_of_inertia_eq T η hη_irr hinert
  -- Push U into σ|_T as a T-subrepresentation, take Maschke complement, and project σ|_T → η
  let UG : Subrepresentation (σ.comp T.subtype) :=
    { toSubmodule := U.toSubmodule.map W.toSubmodule.subtype
      apply_mem_toSubmodule := fun t v hv => by
        rcases hv with ⟨x, hx, rfl⟩
        exact ⟨W.toRepresentation t x, U.apply_mem_toSubmodule t hx, rfl⟩ }
  obtain ⟨CG, hCG_sup, hCG_inf⟩ := exists_isCompl_subrepresentation (σ.comp T.subtype) UG
  let pUG := projOfCompl UG CG hCG_sup hCG_inf
  let eUG : UG.toSubmodule ≃ₗ[ℂ] U.toSubmodule :=
    { toFun := fun v => ⟨⟨v.1, by rcases v.2 with ⟨x, _, hxv⟩; exact hxv ▸ x.2⟩, by
        rcases v.2 with ⟨x, hx, hxv⟩
        have hxeq : (⟨v.1, by rcases v.2 with ⟨x', _, hxv'⟩; exact hxv' ▸ x'.2⟩ : W.toSubmodule) = x :=
          Subtype.ext hxv.symm
        rwa [hxeq]⟩
      invFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let π : Representation.IntertwiningMap (σ.comp T.subtype) η :=
    { toLinearMap := eU.toLinearMap ∘ₗ eUG.toLinearMap ∘ₗ pUG.toLinearMap
      isIntertwining' := fun t => by
        apply LinearMap.ext; intro v
        have hp := LinearMap.congr_fun (pUG.isIntertwining' t) v
        change pUG.toLinearMap (σ t.1 v) = UG.toRepresentation t (pUG.toLinearMap v) at hp
        change eU (eUG (pUG.toLinearMap (σ t.1 v))) =
          eU (U.toRepresentation t (eU.symm (eU (eUG (pUG.toLinearMap v)))))
        rw [hp, eU.symm_apply_apply]
        rfl }
  have hπ_ne : π ≠ 0 := by
    intro h0
    let u0 : U.toSubmodule := eU.symm (Pi.single ⟨0, hd₀_pos⟩ (1 : ℂ))
    have hval := LinearMap.congr_fun (congr_arg Representation.IntertwiningMap.toLinearMap h0) u0.1.1
    have hp_mem : pUG.toLinearMap u0.1.1 = ⟨u0.1.1, ⟨u0.1, u0.2, rfl⟩⟩ :=
      projOfCompl_apply_mem UG CG hCG_sup hCG_inf ⟨u0.1.1, ⟨u0.1, u0.2, rfl⟩⟩
    change eU (eUG (pUG.toLinearMap u0.1.1)) = 0 at hval
    rw [hp_mem] at hval
    have heUG_eq : eUG ⟨u0.1.1, ⟨u0.1, u0.2, rfl⟩⟩ = u0 := rfl
    rw [heUG_eq, eU.apply_symm_apply] at hval
    have h10 := congr_fun hval ⟨0, hd₀_pos⟩
    simp at h10
  let Φ : Representation.IntertwiningMap σ (indRep T η) :=
    (frobenius_reciprocity_equiv T η σ).symm π
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    apply hπ_ne
    have := congr_arg (frobenius_reciprocity_equiv T η σ) h0
    simpa [Φ] using this
  have hΦ_inj : Function.Injective Φ.toLinearMap := by
    let K : Subrepresentation σ :=
      { toSubmodule := LinearMap.ker Φ.toLinearMap
        apply_mem_toSubmodule := fun g v hv => by
          rw [LinearMap.mem_ker] at hv ⊢
          have h := LinearMap.congr_fun (Φ.isIntertwining' g) v
          change Φ.toLinearMap (σ g v) = indRep T η g (Φ.toLinearMap v) at h
          rw [h, hv, map_zero] }
    rcases hσ.eq_bot_or_eq_top K with hbot | htop
    · rw [← LinearMap.ker_eq_bot]
      exact congr_arg Subrepresentation.toSubmodule hbot
    · exfalso; apply hΦ_ne
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext; intro v
      have hv : v ∈ K.toSubmodule := (congr_arg Subrepresentation.toSubmodule htop) ▸ Submodule.mem_top
      exact hv
  have hΦ_surj : Function.Surjective Φ.toLinearMap := by
    let R : Subrepresentation (indRep T η) :=
      { toSubmodule := LinearMap.range Φ.toLinearMap
        apply_mem_toSubmodule := fun g v hv => by
          rcases hv with ⟨w, rfl⟩
          refine ⟨σ g w, ?_⟩
          exact LinearMap.congr_fun (Φ.isIntertwining' g) w }
    rcases hind_irr.eq_bot_or_eq_top R with hbot | htop
    · exfalso; apply hΦ_ne
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext; intro v
      have hv : Φ.toLinearMap v ∈ R.toSubmodule := ⟨v, rfl⟩
      rw [congr_arg Subrepresentation.toSubmodule hbot,
        show (⊥ : Subrepresentation (indRep T η)).toSubmodule = ⊥ from rfl, Submodule.mem_bot] at hv
      exact hv
    · rw [← LinearMap.range_eq_top]
      exact congr_arg Subrepresentation.toSubmodule htop
  let eΦ : (Fin d → ℂ) ≃ₗ[ℂ] IndSpace T η := LinearEquiv.ofBijective Φ.toLinearMap ⟨hΦ_inj, hΦ_surj⟩
  have hdim : d = T.index * d₀ := by
    let _ : Fintype (G ⧸ T) := Fintype.ofFinite _
    have h1 := eΦ.finrank_eq
    have h2 := (indSpaceEquiv T η).finrank_eq
    rw [Module.finrank_fin_fun] at h1
    rw [h2, Module.finrank_pi_fintype] at h1
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    rw [← Nat.card_eq_fintype_card] at h1
    exact h1
  have hchar_eq : ∀ g : G, σ.character g = (indRep T η).character g := by
    intro g
    have hconj : indRep T η g = eΦ.toLinearMap ∘ₗ σ g ∘ₗ eΦ.symm.toLinearMap := by
      apply LinearMap.ext; intro v
      have h := LinearMap.congr_fun (Φ.isIntertwining' g) (eΦ.symm v)
      change Φ.toLinearMap (σ g (eΦ.symm v)) = indRep T η g (eΦ (eΦ.symm v)) at h
      rw [eΦ.apply_symm_apply] at h
      exact h.symm
    rw [Representation.character, Representation.character, hconj]
    exact (LinearMap.trace_conj' (σ g) eΦ).symm
  obtain ⟨hout, hin⟩ := indRep_character_of_normal T η
  refine ⟨d₀, η, hAT, hη_irr, hdim, hη_A, hη_mulA, ?_, ?_⟩
  · intro g hg; rw [hchar_eq g, hout g hg]
  · intro g hg; rw [hchar_eq g, hin g hg]

/-! ### Part 3: Explicit `SkewPowerGroup 5` Coordinates, `skew5SubgroupH`, and Nilpotency Class 4 -/

/-- Explicit constructor `(x, y, z, w) ↦ 1 + x F + y F² + z F³ + w F⁴` in `SkewPowerGroup 5`. -/
noncomputable def mkQ5 (x y z w : GF2 5) : SkewPowerGroup 5 :=
  ⟨![x, y, z, w]⟩

lemma mkQ5_coeff_0 (x y z w : GF2 5) : (mkQ5 x y z w).coeff 0 = x := rfl
lemma mkQ5_coeff_1 (x y z w : GF2 5) : (mkQ5 x y z w).coeff 1 = y := rfl
lemma mkQ5_coeff_2 (x y z w : GF2 5) : (mkQ5 x y z w).coeff 2 = z := rfl
lemma mkQ5_coeff_3 (x y z w : GF2 5) : (mkQ5 x y z w).coeff 3 = w := rfl

lemma skew5_eta (g : SkewPowerGroup 5) :
    g = mkQ5 (g.coeff 0) (g.coeff 1) (g.coeff 2) (g.coeff 3) := by
  ext i; fin_cases i <;> rfl

lemma mkQ5_one : (1 : SkewPowerGroup 5) = mkQ5 0 0 0 0 := by
  ext i; fin_cases i <;> rfl

private lemma fin4_sum_ite {α : Type*} [AddCommMonoid α] (f : Fin 4 → Fin 4 → α) (m : Fin 4) :
    (∑ i : Fin 4, ∑ j : Fin 4, if i.val + j.val + 1 = m.val then f i j else 0) =
    match m with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => f 0 0
    | ⟨2, _⟩ => f 0 1 + f 1 0
    | ⟨3, _⟩ => f 0 2 + f 1 1 + f 2 0 := by
  fin_cases m <;>
  · simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    have h3 : (3 : Fin 4).val = 3 := rfl
    simp only [h3]
    norm_num

lemma mkQ5_mul (x₁ y₁ z₁ w₁ x₂ y₂ z₂ w₂ : GF2 5) :
    mkQ5 x₁ y₁ z₁ w₁ * mkQ5 x₂ y₂ z₂ w₂ =
      mkQ5 (x₁ + x₂)
           (y₁ + y₂ + x₁ * x₂ ^ 2)
           (z₁ + z₂ + x₁ * y₂ ^ 2 + y₁ * x₂ ^ 4)
           (w₁ + w₂ + x₁ * z₂ ^ 2 + y₁ * y₂ ^ 4 + z₁ * x₂ ^ 8) := by
  ext i
  change skewMulCoeff (d := 5) ![x₁, y₁, z₁, w₁] ![x₂, y₂, z₂, w₂] i = _
  unfold skewMulCoeff
  rw [fin4_sum_ite (fun a b => ![x₁, y₁, z₁, w₁] a * ![x₂, y₂, z₂, w₂] b ^ 2 ^ (a.val + 1)) i]
  fin_cases i
  · change x₁ + x₂ + 0 = x₁ + x₂; rw [add_zero]
  · change y₁ + y₂ + x₁ * x₂ ^ (2 ^ (0 + 1)) = y₁ + y₂ + x₁ * x₂ ^ 2; norm_num
  · change z₁ + z₂ + (x₁ * y₂ ^ (2 ^ (0 + 1)) + y₁ * x₂ ^ (2 ^ (1 + 1))) =
      z₁ + z₂ + x₁ * y₂ ^ 2 + y₁ * x₂ ^ 4
    rw [show 2 ^ (0 + 1) = 2 by decide, show 2 ^ (1 + 1) = 4 by decide]; ring
  · change w₁ + w₂ + (x₁ * z₂ ^ (2 ^ (0 + 1)) + y₁ * y₂ ^ (2 ^ (1 + 1)) + z₁ * x₂ ^ (2 ^ (2 + 1))) =
      w₁ + w₂ + x₁ * z₂ ^ 2 + y₁ * y₂ ^ 4 + z₁ * x₂ ^ 8
    rw [show 2 ^ (0 + 1) = 2 by decide, show 2 ^ (1 + 1) = 4 by decide, show 2 ^ (2 + 1) = 8 by decide]; ring

lemma mkQ5_inv_x (a : GF2 5) : (mkQ5 a 0 0 0)⁻¹ = mkQ5 a (a ^ 3) (a ^ 7) (a ^ 15) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mkQ5_mul, mkQ5_one]
  congr 1
  · exact gf2_add_self a
  · calc 0 + a ^ 3 + a * a ^ 2 = a ^ 3 + a ^ 3 := by ring
      _ = 0 := gf2_add_self _
  · calc 0 + a ^ 7 + a * (a ^ 3) ^ 2 + 0 * a ^ 4 = a ^ 7 + a ^ 7 := by ring
      _ = 0 := gf2_add_self _
  · calc 0 + a ^ 15 + a * (a ^ 7) ^ 2 + 0 * (a ^ 3) ^ 4 + 0 * a ^ 8 = a ^ 15 + a ^ 15 := by ring
      _ = 0 := gf2_add_self _

lemma mkQ5_inv_y (b : GF2 5) : (mkQ5 0 b 0 0)⁻¹ = mkQ5 0 b 0 (b ^ 5) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mkQ5_mul, mkQ5_one]
  congr 1
  · simp
  · simpa using gf2_add_self b
  · simp
  · calc 0 + b ^ 5 + 0 * 0 ^ 2 + b * b ^ 4 + 0 * 0 ^ 8 = b ^ 5 + b ^ 5 := by ring
      _ = 0 := gf2_add_self _

lemma mkQ5_conj_x_0 (a y z w : GF2 5) :
    mkQ5 a 0 0 0 * mkQ5 0 y z w * (mkQ5 a 0 0 0)⁻¹ =
      mkQ5 0 y (z + a * y ^ 2 + y * a ^ 4)
           (w + a * z ^ 2 + y * a ^ 12 + z * a ^ 8 + y ^ 2 * a ^ 9) := by
  rw [mkQ5_inv_x, mkQ5_mul, mkQ5_mul]
  congr 1
  · simp [gf2_add_self]
  · calc 0 + y + a * 0 ^ 2 + a ^ 3 + (a + 0) * a ^ 2 = y + (a ^ 3 + a ^ 3) := by ring
      _ = y := by rw [gf2_add_self, add_zero]
  · calc 0 + z + a * y ^ 2 + 0 * 0 ^ 4 + a ^ 7 + (a + 0) * (a ^ 3) ^ 2 + (0 + y + a * 0 ^ 2) * a ^ 4
        = (z + a * y ^ 2 + y * a ^ 4) + (a ^ 7 + a ^ 7) := by ring
      _ = z + a * y ^ 2 + y * a ^ 4 := by rw [gf2_add_self, add_zero]
  · calc 0 + w + a * z ^ 2 + 0 * y ^ 4 + 0 * 0 ^ 8 + a ^ 15 + (a + 0) * (a ^ 7) ^ 2 +
          (0 + y + a * 0 ^ 2) * (a ^ 3) ^ 4 + (0 + z + a * y ^ 2 + 0 * 0 ^ 4) * a ^ 8
        = (w + a * z ^ 2 + y * a ^ 12 + z * a ^ 8 + y ^ 2 * a ^ 9) + (a ^ 15 + a ^ 15) := by ring
      _ = w + a * z ^ 2 + y * a ^ 12 + z * a ^ 8 + y ^ 2 * a ^ 9 := by rw [gf2_add_self, add_zero]

lemma mkQ5_conj_x_1 (a y z w : GF2 5) :
    (mkQ5 a 0 0 0 * mkQ5 1 y z w * (mkQ5 a 0 0 0)⁻¹).coeff 0 = 1 ∧
    (mkQ5 a 0 0 0 * mkQ5 1 y z w * (mkQ5 a 0 0 0)⁻¹).coeff 1 = y + a + a ^ 2 ∧
    (mkQ5 a 0 0 0 * mkQ5 1 y z w * (mkQ5 a 0 0 0)⁻¹).coeff 2 = z + a ^ 6 + a ^ 5 + a * y ^ 2 + y * a ^ 4 := by
  rw [mkQ5_inv_x, mkQ5_mul, mkQ5_mul]
  refine ⟨?_, ?_, ?_⟩
  · change a + 1 + a = 1
    calc a + 1 + a = (a + a) + 1 := by ring
      _ = 1 := by rw [gf2_add_self, zero_add]
  · change 0 + y + a * 1 ^ 2 + a ^ 3 + (a + 1) * a ^ 2 = y + a + a ^ 2
    calc 0 + y + a * 1 ^ 2 + a ^ 3 + (a + 1) * a ^ 2 = (y + a + a ^ 2) + (a ^ 3 + a ^ 3) := by ring
      _ = y + a + a ^ 2 := by rw [gf2_add_self, add_zero]
  · change 0 + z + a * y ^ 2 + 0 * 1 ^ 4 + a ^ 7 + (a + 1) * (a ^ 3) ^ 2 + (0 + y + a * 1 ^ 2) * a ^ 4 =
      z + a ^ 6 + a ^ 5 + a * y ^ 2 + y * a ^ 4
    calc 0 + z + a * y ^ 2 + 0 * 1 ^ 4 + a ^ 7 + (a + 1) * (a ^ 3) ^ 2 + (0 + y + a * 1 ^ 2) * a ^ 4
        = (z + a ^ 6 + a ^ 5 + a * y ^ 2 + y * a ^ 4) + (a ^ 7 + a ^ 7) := by ring
      _ = z + a ^ 6 + a ^ 5 + a * y ^ 2 + y * a ^ 4 := by rw [gf2_add_self, add_zero]

lemma mkQ5_conj_y_1 (b y z w : GF2 5) :
    mkQ5 0 b 0 0 * mkQ5 1 y z w * (mkQ5 0 b 0 0)⁻¹ =
      mkQ5 1 y z w * mkQ5 0 0 (b + b ^ 2) (b * y ^ 4 + y * b ^ 4 + b ^ 2 + b ^ 4) := by
  rw [mkQ5_inv_y, mkQ5_mul, mkQ5_mul, mkQ5_mul]
  congr 1
  · simp
  · calc b + y + 0 * 1 ^ 2 + b + (0 + 1) * 0 ^ 2 = y + (b + b) := by ring
      _ = y := by rw [gf2_add_self, add_zero]
      _ = y + 0 + 1 * 0 ^ 2 := by ring
  · ring
  · have hsq : (b + b ^ 2) ^ 2 = b ^ 2 + b ^ 4 := by rw [gf2_add_sq]; ring
    rw [hsq]
    calc 0 + w + 0 * z ^ 2 + b * y ^ 4 + 0 * 1 ^ 8 + b ^ 5 + (0 + 1) * 0 ^ 2 +
          (b + y + 0 * 1 ^ 2) * b ^ 4 + (0 + z + 0 * y ^ 2 + b * 1 ^ 4) * 0 ^ 8
        = w + (b * y ^ 4 + y * b ^ 4) + (b ^ 5 + b ^ 5) := by ring
      _ = w + (b * y ^ 4 + y * b ^ 4) := by rw [gf2_add_self, add_zero]
      _ = w + (b * y ^ 4 + y * b ^ 4 + b ^ 2 + b ^ 4) + 1 * (b ^ 2 + b ^ 4) + y * 0 ^ 4 + z * 0 ^ 8 := by
          calc w + (b * y ^ 4 + y * b ^ 4)
              = w + (b * y ^ 4 + y * b ^ 4) + ((b ^ 2 + b ^ 4) + (b ^ 2 + b ^ 4)) := by
                rw [gf2_add_self, add_zero]
            _ = w + (b * y ^ 4 + y * b ^ 4 + b ^ 2 + b ^ 4) + 1 * (b ^ 2 + b ^ 4) + y * 0 ^ 4 + z * 0 ^ 8 := by
                ring

lemma skew5_nilpotencyClass : Group.nilpotencyClass (SkewPowerGroup 5) = 4 := by
  have hle : ∀ r : ℕ, Subgroup.lowerCentralSeries (⊤ : Subgroup (SkewPowerGroup 5)) r ≤
      skewCongruenceSubgroup 5 (r + 1) := by
    intro r
    induction r with
    | zero => rw [Subgroup.lowerCentralSeries, skewCongruenceSubgroup_one]
    | succ r ih =>
      change ⁅Subgroup.lowerCentralSeries (⊤ : Subgroup (SkewPowerGroup 5)) r, ⊤⁆ ≤ _
      rw [Subgroup.commutator_le]
      intro x hx y _
      have hy1 : y ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
      exact skew_comm_mem_K (ih hx) hy1
  have h4 : Subgroup.lowerCentralSeries (⊤ : Subgroup (SkewPowerGroup 5)) 4 = ⊥ := by
    rw [eq_bot_iff]
    exact (hle 4).trans (by rw [skewCongruenceSubgroup_ge_d (show 5 ≤ 4 + 1 by omega)])
  have h3_ne : Subgroup.lowerCentralSeries (⊤ : Subgroup (SkewPowerGroup 5)) 3 ≠ ⊥ := by
    obtain ⟨a, ha⟩ := exists_gf2_pow_two_pow_ne (d := 5) (r := 1) (by norm_num) le_rfl (by norm_num)
    let x1 : SkewPowerGroup 5 := mkQ5 a 0 0 0
    let y1 : SkewPowerGroup 5 := mkQ5 1 0 0 0
    let c1 : SkewPowerGroup 5 := ⁅x1, y1⁆
    have hc1_lcs : c1 ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (SkewPowerGroup 5)) 1 :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hc1_K2 : c1 ∈ skewCongruenceSubgroup 5 2 := hle 1 hc1_lcs
    have hc1_c1 : c1.coeff 1 = a + a ^ 2 := by
      have hx1 : x1 ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
      have hy1 : y1 ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
      have h := skew_comm_coeff_eq (d := 5) (s := 1) (t := 1) le_rfl le_rfl hx1 hy1 1 rfl
      simpa [c1, x1, y1, mkQ5] using h
    have hc1_ne : c1.coeff 1 ≠ 0 := by rw [hc1_c1]; simpa using ha
    have hex_b2 : ∃ b : GF2 5, c1.coeff 1 * b ^ 4 + b * (c1.coeff 1) ^ 2 ≠ 0 := by
      by_cases h1 : c1.coeff 1 * 1 ^ 4 + 1 * (c1.coeff 1) ^ 2 ≠ 0
      · exact ⟨1, h1⟩
      · push Not at h1
        have h1' : (c1.coeff 1) ^ 2 + c1.coeff 1 = 0 := by linear_combination h1
        have hc1_one : c1.coeff 1 = 1 := ((gf2_5_sq_add_self_ker _).mp h1').resolve_left hc1_ne
        refine ⟨a, ?_⟩
        rw [hc1_one, one_mul, one_pow, mul_one]
        intro h0
        have hsq : (a ^ 2 + a) ^ 2 + (a ^ 2 + a) = a ^ 4 + a := by
          rw [gf2_add_sq]; calc (a ^ 2) ^ 2 + a ^ 2 + (a ^ 2 + a) = a ^ 4 + a + (a ^ 2 + a ^ 2) := by ring
            _ = a ^ 4 + a := by rw [gf2_add_self, add_zero]
        rw [← hsq] at h0
        rcases (gf2_5_sq_add_self_ker (a ^ 2 + a)).mp h0 with h2 | h2
        · exact ha (by linear_combination h2)
        · have htr := congr_arg (gf2Trace 5) h2
          rw [gf2Trace_add, gf2_5_trace_sq, gf2_add_self, gf2_5_trace_one] at htr
          exact zero_ne_one htr
    obtain ⟨b2, hb2⟩ := hex_b2
    let c2 : SkewPowerGroup 5 := ⁅c1, mkQ5 b2 0 0 0⁆
    have hc2_lcs : c2 ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (SkewPowerGroup 5)) 2 :=
      Subgroup.commutator_mem_commutator hc1_lcs (Subgroup.mem_top _)
    have hc2_K3 : c2 ∈ skewCongruenceSubgroup 5 3 := hle 2 hc2_lcs
    have hc2_c2 : c2.coeff 2 = c1.coeff 1 * b2 ^ 4 + b2 * (c1.coeff 1) ^ 2 := by
      have hb_K1 : mkQ5 b2 0 0 0 ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
      have h := skew_comm_coeff_eq (d := 5) (s := 2) (t := 1) (by omega) le_rfl hc1_K2 hb_K1 2 rfl
      simpa [c2, mkQ5] using h
    have hc2_ne : c2.coeff 2 ≠ 0 := by rw [hc2_c2]; exact hb2
    have hex_b3 : ∃ b : GF2 5, c2.coeff 2 * b ^ 8 + b * (c2.coeff 2) ^ 2 ≠ 0 := by
      by_cases h1 : c2.coeff 2 * 1 ^ 8 + 1 * (c2.coeff 2) ^ 2 ≠ 0
      · exact ⟨1, h1⟩
      · push Not at h1
        have h1' : (c2.coeff 2) ^ 2 + c2.coeff 2 = 0 := by linear_combination h1
        have hc2_one : c2.coeff 2 = 1 := ((gf2_5_sq_add_self_ker _).mp h1').resolve_left hc2_ne
        obtain ⟨b, hb⟩ := exists_gf2_pow_two_pow_ne (d := 5) (r := 3) (by norm_num) (by norm_num) (by norm_num)
        refine ⟨b, ?_⟩
        rw [hc2_one, one_mul, one_pow, mul_one, add_comm]
        exact hb
    obtain ⟨b3, hb3⟩ := hex_b3
    let c3 : SkewPowerGroup 5 := ⁅c2, mkQ5 b3 0 0 0⁆
    have hc3_lcs : c3 ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (SkewPowerGroup 5)) 3 :=
      Subgroup.commutator_mem_commutator hc2_lcs (Subgroup.mem_top _)
    have hc3_c3 : c3.coeff 3 = c2.coeff 2 * b3 ^ 8 + b3 * (c2.coeff 2) ^ 2 := by
      have hb_K1 : mkQ5 b3 0 0 0 ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
      have h := skew_comm_coeff_eq (d := 5) (s := 3) (t := 1) (by omega) le_rfl hc2_K3 hb_K1 3 rfl
      simpa [c3, mkQ5] using h
    intro hbot
    rw [hbot, Subgroup.mem_bot] at hc3_lcs
    have h0 := congr_arg (fun g : SkewPowerGroup 5 => g.coeff 3) hc3_lcs
    rw [hc3_c3] at h0
    exact hb3 h0
  have hnil : Group.IsNilpotent (SkewPowerGroup 5) :=
    (skewPowerGroup_isPGroup (d := 5) (by norm_num)).isNilpotent
  apply le_antisymm
  · exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp h4
  · by_contra hlt
    push Not at hlt
    have hle3 : Group.nilpotencyClass (SkewPowerGroup 5) ≤ 3 := by omega
    exact h3_ne (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hle3)

/-- Subgroup `H = {(x, y, z, w) : x ∈ {0, 1}} ◁ SkewPowerGroup 5` of index `16`. -/
def skew5SubgroupH : Subgroup (SkewPowerGroup 5) where
  carrier := {g : SkewPowerGroup 5 | g.coeff 0 = 0 ∨ g.coeff 0 = 1}
  mul_mem' {a b} ha hb := by
    have hc0 : (a * b).coeff 0 = a.coeff 0 + b.coeff 0 := by
      have ha1 : a ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
      have hb1 : b ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
      exact skew_mul_coeff_lt_add ha1 hb1 0 (by decide)
    change (a * b).coeff 0 = 0 ∨ (a * b).coeff 0 = 1
    rw [hc0]
    rcases ha with h1 | h1 <;> rcases hb with h2 | h2
    · exact Or.inl (by rw [h1, h2, add_zero])
    · exact Or.inr (by rw [h1, h2, zero_add])
    · exact Or.inr (by rw [h1, h2, add_zero])
    · exact Or.inl (by rw [h1, h2]; exact gf2_add_self 1)
  one_mem' := Or.inl rfl
  inv_mem' {a} ha := by
    have hc0 : a⁻¹.coeff 0 = a.coeff 0 := by
      have ha1 : a ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
      have hi1 : a⁻¹ ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
      have hmul := skew_mul_coeff_lt_add hi1 ha1 0 (by decide)
      rw [inv_mul_cancel] at hmul
      change (0 : GF2 5) = a⁻¹.coeff 0 + a.coeff 0 at hmul
      have hadd := congr_arg (· + a.coeff 0) hmul.symm
      rw [add_assoc, gf2_add_self, add_zero, zero_add] at hadd
      exact hadd
    change a⁻¹.coeff 0 = 0 ∨ a⁻¹.coeff 0 = 1
    rw [hc0]; exact ha

instance skew5SubgroupH_normal : skew5SubgroupH.Normal where
  conj_mem x hx g := by
    have hx1 : x ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
    have hcoeff := skew_conj_coeff_eq hx1 g 0 (by decide)
    change (g * x * g⁻¹).coeff 0 = 0 ∨ (g * x * g⁻¹).coeff 0 = 1
    rw [hcoeff]; exact hx

/-- Canonical bijection `gf2_5_kerTr ≃ (SkewPowerGroup 5 ⧸ skew5SubgroupH)` sending
`a ↦ QuotientGroup.mk (mkQ5 a 0 0 0)⁻¹`. -/
noncomputable def skew5QuotHEquiv : gf2_5_kerTr ≃ (SkewPowerGroup 5 ⧸ skew5SubgroupH) := by
  let f : gf2_5_kerTr → (SkewPowerGroup 5 ⧸ skew5SubgroupH) :=
    fun a => QuotientGroup.mk (mkQ5 a.1 0 0 0)⁻¹
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      rw [QuotientGroup.eq] at hab
      have hmul : ((mkQ5 a.1 0 0 0)⁻¹)⁻¹ * (mkQ5 b.1 0 0 0)⁻¹ ∈ skew5SubgroupH := hab
      rw [inv_inv, mkQ5_inv_x, mkQ5_mul] at hmul
      change a.1 + b.1 = 0 ∨ a.1 + b.1 = 1 at hmul
      rcases hmul with h0 | h1
      · apply Subtype.ext
        have := congr_arg (· + b.1) h0
        rw [add_assoc, gf2_add_self, add_zero, zero_add] at this
        exact this
      · exfalso
        have htr := congr_arg (gf2Trace 5) h1
        rw [gf2Trace_add, a.2, b.2, add_zero, gf2_5_trace_one] at htr
        exact zero_ne_one htr
    · intro q
      rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
      by_cases htr : gf2Trace 5 (g.coeff 0) = 0
      · refine ⟨⟨g.coeff 0, htr⟩, ?_⟩
        change QuotientGroup.mk (mkQ5 (g.coeff 0) 0 0 0)⁻¹ = QuotientGroup.mk g
        rw [QuotientGroup.eq, inv_inv]
        have h1 : (mkQ5 (g.coeff 0) 0 0 0 * g).coeff 0 = g.coeff 0 + g.coeff 0 := by
          have ha1 : mkQ5 (g.coeff 0) 0 0 0 ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
          have hg1 : g ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
          exact skew_mul_coeff_lt_add ha1 hg1 0 (by decide)
        exact Or.inl (by rw [h1, gf2_add_self])
      · have htr1 : gf2Trace 5 (g.coeff 0 + 1) = 0 := by
          rw [gf2Trace_add, gf2_5_trace_one, (gf2Trace_eq_zero_or_one (d := 5) (by norm_num) _).resolve_left htr]
          exact gf2_add_self 1
        refine ⟨⟨g.coeff 0 + 1, htr1⟩, ?_⟩
        change QuotientGroup.mk (mkQ5 (g.coeff 0 + 1) 0 0 0)⁻¹ = QuotientGroup.mk g
        rw [QuotientGroup.eq, inv_inv]
        have h1 : (mkQ5 (g.coeff 0 + 1) 0 0 0 * g).coeff 0 = (g.coeff 0 + 1) + g.coeff 0 := by
          have ha1 : mkQ5 (g.coeff 0 + 1) 0 0 0 ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
          have hg1 : g ∈ skewCongruenceSubgroup 5 1 := by rw [skewCongruenceSubgroup_one]; trivial
          exact skew_mul_coeff_lt_add ha1 hg1 0 (by decide)
        refine Or.inr ?_
        rw [h1]
        calc g.coeff 0 + 1 + g.coeff 0 = (g.coeff 0 + g.coeff 0) + 1 := by ring
          _ = 1 := by rw [gf2_add_self, zero_add]
  exact Equiv.ofBijective f hbij

lemma skew5SubgroupH_index : skew5SubgroupH.index = 16 := by
  change Nat.card (SkewPowerGroup 5 ⧸ skew5SubgroupH) = 16
  rw [← Nat.card_congr skew5QuotHEquiv, Nat.card_eq_fintype_card, gf2_5_kerTr_card]

lemma skew5SubgroupH_card : Nat.card skew5SubgroupH = 65536 := by
  have hmul := Subgroup.card_mul_index skew5SubgroupH
  rw [skew5SubgroupH_index, skewPowerGroup_card (d := 5) (by norm_num)] at hmul
  omega

lemma rep_char_conj {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (η : Representation ℂ G V) (t x : G) : η.character (t * x * t⁻¹) = η.character x := by
  rw [Representation.character, η.map_mul, η.map_mul]
  have htr := LinearMap.trace_mul_comm (R := ℂ) (η t * η x) (η t⁻¹)
  rw [htr, ← mul_assoc, ← η.map_mul, inv_mul_cancel, η.map_one, one_mul]
  rfl

/-- Reindexing sum over `SkewPowerGroup 5 ⧸ skew5SubgroupH` to sum over `gf2_5_kerTr`
for any class function on `skew5SubgroupH`. -/
lemma skew5_sum_quotH_eq {d₀ : ℕ} (η : Representation ℂ skew5SubgroupH (Fin d₀ → ℂ))
    (g : SkewPowerGroup 5) (hg : g ∈ skew5SubgroupH) :
    letI : Fintype (SkewPowerGroup 5 ⧸ skew5SubgroupH) := Fintype.ofFinite _
    (∑ q : SkewPowerGroup 5 ⧸ skew5SubgroupH,
      η.character ⟨q.out⁻¹ * g * q.out, by
        simpa using Subgroup.Normal.conj_mem inferInstance g hg q.out⁻¹⟩) =
    ∑ a : gf2_5_kerTr,
      η.character ⟨mkQ5 a.1 0 0 0 * g * (mkQ5 a.1 0 0 0)⁻¹,
        Subgroup.Normal.conj_mem inferInstance g hg (mkQ5 a.1 0 0 0)⟩ := by
  let _ : Fintype (SkewPowerGroup 5 ⧸ skew5SubgroupH) := Fintype.ofFinite _
  refine (Fintype.sum_equiv skew5QuotHEquiv _ _ fun a => ?_).symm
  set q := skew5QuotHEquiv a
  have hq_eq : (QuotientGroup.mk q.out : SkewPowerGroup 5 ⧸ skew5SubgroupH) =
      QuotientGroup.mk (mkQ5 a.1 0 0 0)⁻¹ := QuotientGroup.out_eq' q
  rw [QuotientGroup.eq] at hq_eq
  let t : skew5SubgroupH := ⟨q.out⁻¹ * (mkQ5 a.1 0 0 0)⁻¹, hq_eq⟩
  have hconj : (⟨q.out⁻¹ * g * q.out, by
      simpa using Subgroup.Normal.conj_mem inferInstance g hg q.out⁻¹⟩ : skew5SubgroupH) =
      t * ⟨mkQ5 a.1 0 0 0 * g * (mkQ5 a.1 0 0 0)⁻¹,
        Subgroup.Normal.conj_mem inferInstance g hg (mkQ5 a.1 0 0 0)⟩ * t⁻¹ := by
    apply Subtype.ext
    change q.out⁻¹ * g * q.out =
      (q.out⁻¹ * (mkQ5 a.1 0 0 0)⁻¹) * (mkQ5 a.1 0 0 0 * g * (mkQ5 a.1 0 0 0)⁻¹) *
        (q.out⁻¹ * (mkQ5 a.1 0 0 0)⁻¹)⁻¹
    group
  symm
  rw [hconj]
  exact rep_char_conj η t _

/-- Helper: if every irreducible subrepresentation of `η` has dimension `k`, then `k ∣ finrank V`. -/
lemma dvd_finrank_of_forall_irr_subrep_finrank {G : Type*} [Group G] [Finite G]
    (k : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (η : Representation ℂ G V)
    (hdiv : ∀ U : Subrepresentation η, U.toRepresentation.IsIrreducible →
      Module.finrank ℂ U.toSubmodule = k) :
    k ∣ Module.finrank ℂ V := by
  have hmain : ∀ n : ℕ, ∀ (W : Type _) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ G W), Module.finrank ℂ W = n →
      (∀ U : Subrepresentation τ, U.toRepresentation.IsIrreducible →
        Module.finrank ℂ U.toSubmodule = k) →
      k ∣ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ _ _ τ hdim hτ
      by_cases h0 : n = 0
      · subst h0; exact dvd_zero k
      · have hpos : 0 < Module.finrank ℂ W := by omega
        have hnt : Nontrivial W := Module.finrank_pos_iff.mp hpos
        obtain ⟨U, hU_irr⟩ := exists_irr_subrep_of_nontrivial τ hnt
        have hU_dim : Module.finrank ℂ U.toSubmodule = k := hτ U hU_irr
        obtain ⟨C, hC_sup, hC_inf⟩ := exists_isCompl_subrepresentation τ U
        have hsum_dim : Module.finrank ℂ U.toSubmodule + Module.finrank ℂ C.toSubmodule = n := by
          have := Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule C.toSubmodule
          rw [hC_sup, hC_inf, finrank_top, finrank_bot, add_zero, hdim] at this
          exact this.symm
        have hU_pos : 0 < k := by
          rw [← hU_dim]
          have hUnt : Nontrivial U.toSubmodule := by
            by_contra hsub
            rw [not_nontrivial_iff_subsingleton] at hsub
            have hne : (⊥ : Subrepresentation U.toRepresentation) ≠ ⊤ := hU_irr.bot_ne_top
            apply hne
            exact le_antisymm bot_le (fun v _ => by rw [Subsingleton.elim v 0]; exact Submodule.zero_mem _)
          exact Module.finrank_pos_iff.mpr hUnt
        have hC_lt : Module.finrank ℂ C.toSubmodule < n := by omega
        have hC_div : k ∣ Module.finrank ℂ C.toSubmodule := by
          refine ih (Module.finrank ℂ C.toSubmodule) hC_lt C.toSubmodule C.toRepresentation rfl ?_
          intro U' hU'_irr
          let U'W : Subrepresentation τ :=
            { toSubmodule := U'.toSubmodule.map C.toSubmodule.subtype
              apply_mem_toSubmodule := fun g v hv => by
                rcases hv with ⟨x, hx, rfl⟩
                exact ⟨C.toRepresentation g x, U'.apply_mem_toSubmodule g hx, rfl⟩ }
          let eU' : U'.toSubmodule ≃ₗ[ℂ] U'W.toSubmodule :=
            { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y => ⟨⟨y.1, by rcases y.2 with ⟨x, _, hxy⟩; exact hxy ▸ x.2⟩, by
                rcases y.2 with ⟨x, hx, hxy⟩
                have hx_eq : (⟨y.1, by rcases y.2 with ⟨x', _, hxy'⟩; exact hxy' ▸ x'.2⟩ : C.toSubmodule) = x :=
                  Subtype.ext hxy.symm
                rwa [hx_eq]⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hU'W_irr : U'W.toRepresentation.IsIrreducible :=
            isIrreducible_of_rep_equiv eU' (fun _ _ => rfl) hU'_irr
          rw [eU'.finrank_eq]
          exact hτ U'W hU'W_irr
        rw [← hsum_dim, hU_dim]
        exact dvd_add dvd_rfl hC_div
  exact hmain (Module.finrank ℂ V) V η rfl hdiv

end MoretoZeros.Proofs
