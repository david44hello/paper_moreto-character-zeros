module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

@[expose] public section

/-!
# Nondegenerate Quadratic-Form Character Sum over `𝔽_2^{2k}` (Equation (4.1))

Elementary self-contained proof of eq. (4.1): for any nondegenerate quadratic form
`Q : V → 𝔽_2` on a finite-dimensional `𝔽_2`-vector space `V` (in particular `𝔽_2^{2k}`)
and any linear functional `L : V →+ 𝔽_2`,
`(∑ x ∈ V, (-1)^{Q(x) + L(x)})^2 = |V|`.
-/

namespace MoretoZeros.Proofs

/-- Sign map `ZMod 2 → ℤ`: `0 ↦ 1`, `1 ↦ -1`. -/
def zmod2Sign (a : ZMod 2) : ℤ :=
  if a = 0 then 1 else -1

lemma zmod2Sign_zero : zmod2Sign 0 = 1 := rfl

lemma zmod2Sign_one : zmod2Sign 1 = -1 := by decide

lemma zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  fin_cases a <;> fin_cases b <;> decide

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

/-- General nondegenerate quadratic character sum identity over any finite `AddCommGroup` `V`
with `2 • x = 0` (such as `𝔽_2^m` or `ker(Tr) ⊆ 𝔽_{32}`). -/
theorem quad_sum_sq_general {V : Type*} [AddCommGroup V] [Fintype V]
    (Q : V → ZMod 2)
    (hQ0 : Q 0 = 0)
    (hbilin : ∀ x y z : V,
      Q (x + y + z) + Q (x + y) + Q (x + z) + Q (y + z) + Q x + Q y + Q z = 0)
    (hnondeg : ∀ z : V, (∀ x : V, Q (x + z) + Q x + Q z = 0) → z = 0)
    (L : V →+ ZMod 2) :
    (∑ x : V, zmod2Sign (Q x + L x)) ^ 2 = (Fintype.card V : ℤ) := by
  let B : V → V → ZMod 2 := fun x z => Q (x + z) + Q x + Q z
  have hB_add : ∀ x y z : V, B (x + y) z = B x z + B y z := by
    intro x y z
    have h := hbilin x y z
    have hself : ∀ a b : ZMod 2, a + b = 0 → a = b := by
      intro a b hab
      have := congr_arg (· + b) hab
      rw [add_assoc, zmod2_add_self, add_zero, zero_add] at this
      exact this
    apply hself
    dsimp only [B]
    have h2 : (Q (x + y + z) + Q (x + y) + Q z) + (Q (x + z) + Q x + Q z + (Q (y + z) + Q y + Q z)) =
        (Q (x + y + z) + Q (x + y) + Q (x + z) + Q (y + z) + Q x + Q y + Q z) + (Q z + Q z) := by ring
    rw [h2, h, zmod2_add_self, add_zero]
  have hB_zero : ∀ x : V, B x 0 = 0 := by
    intro x
    dsimp only [B]
    rw [add_zero, hQ0, add_zero, zmod2_add_self]
  have hsq : (∑ x : V, zmod2Sign (Q x + L x)) ^ 2 =
      ∑ z : V, zmod2Sign (Q z + L z) * ∑ x : V, zmod2Sign (B x z) := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hreindex : ∀ x : V,
        ∑ y : V, zmod2Sign (Q x + L x) * zmod2Sign (Q y + L y) =
        ∑ z : V, zmod2Sign (Q z + L z) * zmod2Sign (B x z) := by
      intro x
      refine (Fintype.sum_equiv (Equiv.addLeft x)
        (fun z => zmod2Sign (Q z + L z) * zmod2Sign (B x z))
        (fun y => zmod2Sign (Q x + L x) * zmod2Sign (Q y + L y))
        fun z => ?_).symm
      change zmod2Sign (Q z + L z) * zmod2Sign (Q (x + z) + Q x + Q z) =
        zmod2Sign (Q x + L x) * zmod2Sign (Q (x + z) + L (x + z))
      rw [← zmod2Sign_add, ← zmod2Sign_add, map_add]
      congr 1
      have hLx : L x + L x = 0 := zmod2_add_self (L x)
      have hQz : Q z + Q z = 0 := zmod2_add_self (Q z)
      calc (Q z + L z) + (Q (x + z) + Q x + Q z)
          = (Q x + Q (x + z) + L z) + (Q z + Q z) := by ring
        _ = (Q x + Q (x + z) + L z) + (L x + L x) := by rw [hQz, hLx]
        _ = (Q x + L x) + (Q (x + z) + (L x + L z)) := by ring
    simp_rw [hreindex]
    rw [Finset.sum_comm]
  rw [hsq]
  rw [Finset.sum_eq_single (0 : V)]
  · rw [hQ0, map_zero, add_zero, zmod2Sign_zero, one_mul]
    simp_rw [hB_zero, zmod2Sign_zero]
    simp
  · intro z _ hz
    have hex : ∃ x₀ : V, B x₀ z ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (hnondeg z h)
    obtain ⟨x₀, hx₀⟩ := hex
    have hx₀_one : B x₀ z = 1 := zmod2_eq_one_of_ne_zero hx₀
    have hinner : ∑ x : V, zmod2Sign (B x z) = 0 := by
      have hshift : ∑ x : V, zmod2Sign (B x z) =
          -(∑ x : V, zmod2Sign (B x z)) := by
        calc ∑ x : V, zmod2Sign (B x z)
            = ∑ x : V, zmod2Sign (B (x₀ + x) z) :=
              (Fintype.sum_equiv (Equiv.addLeft x₀) _ _ fun _ => rfl).symm
          _ = ∑ x : V, zmod2Sign (B x₀ z) * zmod2Sign (B x z) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [hB_add, zmod2Sign_add]
          _ = ∑ x : V, -(zmod2Sign (B x z)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [hx₀_one, zmod2Sign_one, neg_one_mul]
          _ = -(∑ x : V, zmod2Sign (B x z)) := by rw [Finset.sum_neg_distrib]
      omega
    rw [hinner, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ (0 : V)) h

/-- Equation (4.1): exact squared character sum `W² = 2^{2k}` on `𝔽_2^{2k}`. -/
theorem eq_4_1_quad_sum_proved (k : ℕ) (Q : (Fin (2 * k) → ZMod 2) → ZMod 2)
    (hQ0 : Q 0 = 0)
    (hbilin : ∀ x y z : Fin (2 * k) → ZMod 2,
      Q (x + y + z) + Q (x + y) + Q (x + z) + Q (y + z) + Q x + Q y + Q z = 0)
    (hnondeg : ∀ z : Fin (2 * k) → ZMod 2,
      (∀ x : Fin (2 * k) → ZMod 2, Q (x + z) + Q x + Q z = 0) → z = 0)
    (L : (Fin (2 * k) → ZMod 2) →+ ZMod 2) :
    (∑ x : Fin (2 * k) → ZMod 2,
      if Q x + L x = 0 then (1 : ℤ) else -1) ^ 2 = (2 : ℤ) ^ (2 * k) := by
  have h := quad_sum_sq_general Q hQ0 hbilin hnondeg L
  simpa [zmod2Sign, Fintype.card_pi, ZMod.card] using h

end MoretoZeros.Proofs
