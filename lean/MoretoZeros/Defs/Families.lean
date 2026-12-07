module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Int.Units

@[expose] public section

/-!
# Explicit Counterexample and Frontier Families (Theorems 1.2 and 1.3(b))

Concrete definitions matching Sections 1, 4, and 5 of the paper:
1. `Suzuki2Group d`, `Part2aKernel d n`, `Part2aGroup d n`: the Suzuki 2-group `A(d, τ)`
   and Frobenius family `G_n^{(d)} = (A(d, τ) × 𝔽_{2^d}^n) ⋊ C_{2^d - 1}` (Theorem 1.2(a)).
2. `RingR2 n`, `C62`, `Part2bGroup n`: the truncated Witt-vector ring `R / 2^n R`
   (`R = ℤ_2[ζ_{31}] = 𝕎(𝔽_{32})`) and semidirect product `H_n = (R / 2^n R) ⋊ C_{62}`
   (Theorem 1.2(b)).
3. `SkewPowerGroup d`, `SkewFrobeniusGroup d`, `skewCongruenceSubgroup d t`, `skewBinarySubgroup d`:
   the skew-power-series 2-group `ℱ_{d-1}(𝔽_{2^d}) ⊆ (𝔽_{2^d}[F]/(F^d))ˣ` (`F a = a^2 F`),
   its congruence filtration `K_t`, binary subgroup `H`, and Frobenius group
   `ℱ_{d-1}(𝔽_{2^d}) ⋊ C_{2^d - 1}` (Theorem 1.3(b)).
-/

namespace MoretoZeros

/-- Finite field `𝔽_{2^d}` via Mathlib's `GaloisField 2 d`. -/
abbrev GF2 (d : ℕ) : Type := GaloisField 2 d

private lemma add_self_gf2 {d : ℕ} (x : GF2 d) : x + x = 0 := by
  have h2 : (2 : GF2 d) = 0 := CharP.cast_eq_zero (GF2 d) 2
  calc x + x = (2 : GF2 d) * x := by ring
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

private lemma add_sq_gf2 {d : ℕ} (x y : GF2 d) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : (2 : GF2 d) = 0 := CharP.cast_eq_zero (GF2 d) 2
  calc (x + y) ^ 2 = x ^ 2 + (2 : GF2 d) * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + 0 * (x * y) + y ^ 2 := by rw [h2]
    _ = x ^ 2 + y ^ 2 := by ring

private lemma add_pow_two_pow_gf2 {d : ℕ} (k : ℕ) (x y : GF2 d) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_sq_gf2, ← pow_mul, ← pow_mul]

/-! ### Family 1: Suzuki 2-Group Frobenius Family `G_n^{(d)}` (Theorem 1.2(a)) -/

/-- The nonabelian Suzuki 2-group `A(d, τ)` on `𝔽_{2^d} × 𝔽_{2^d}` with multiplication
`(a₁, b₁)(a₂, b₂) = (a₁ + a₂, b₁ + b₂ + a₁ a₂²)`. -/
@[ext]
structure Suzuki2Group (d : ℕ) where
  fst : GF2 d
  snd : GF2 d

instance (d : ℕ) : Finite (Suzuki2Group d) :=
  Finite.of_equiv (GF2 d × GF2 d)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun s => (s.fst, s.snd)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable instance (d : ℕ) : Group (Suzuki2Group d) where
  mul x y := ⟨x.fst + y.fst, x.snd + y.snd + x.fst * y.fst ^ 2⟩
  one := ⟨0, 0⟩
  inv x := ⟨x.fst, x.snd + x.fst ^ 3⟩
  mul_assoc x y z := by
    rcases x with ⟨a₁, b₁⟩
    rcases y with ⟨a₂, b₂⟩
    rcases z with ⟨a₃, b₃⟩
    ext
    · change (a₁ + a₂) + a₃ = a₁ + (a₂ + a₃); ring
    · change (b₁ + b₂ + a₁ * a₂ ^ 2) + b₃ + (a₁ + a₂) * a₃ ^ 2 =
        b₁ + (b₂ + b₃ + a₂ * a₃ ^ 2) + a₁ * (a₂ + a₃) ^ 2
      rw [add_sq_gf2]
      ring
  one_mul x := by
    cases x
    ext
    · exact zero_add _
    · change 0 + _ + 0 * _ ^ 2 = _; ring
  mul_one x := by
    cases x
    ext
    · exact add_zero _
    · change _ + 0 + _ * 0 ^ 2 = _; ring
  inv_mul_cancel x := by
    cases x with
    | mk a b =>
      ext
      · exact add_self_gf2 a
      · dsimp only
        have hb : b + b = 0 := add_self_gf2 b
        have ha : a ^ 3 + a ^ 3 = 0 := add_self_gf2 (a ^ 3)
        calc b + a ^ 3 + b + a * a ^ 2
            = (b + b) + (a ^ 3 + a ^ 3) := by ring
          _ = 0 := by rw [hb, ha, add_zero]

/-- Frobenius kernel `A(d, τ) × 𝔽_{2^d}^n` of `G_n^{(d)}` (using multiplicative structure on
`𝔽_{2^d}^n` via `Multiplicative`). -/
abbrev Part2aKernel (d n : ℕ) : Type :=
  Suzuki2Group d × Multiplicative (Fin n → GF2 d)

/-- Automorphism action of `C_{2^d - 1} = 𝔽_{2^d}ˣ` on `A(d, τ) × 𝔽_{2^d}^n`:
`u • ((a, b), v) = ((u a, u³ b), u v)`. -/
noncomputable def part2aAction (d n : ℕ) : (GF2 d)ˣ →* MulAut (Part2aKernel d n) where
  toFun u :=
    { toFun := fun p =>
        (⟨(u : GF2 d) * p.1.fst, (u : GF2 d) ^ 3 * p.1.snd⟩,
         Multiplicative.ofAdd (fun i => (u : GF2 d) * Multiplicative.toAdd p.2 i))
      invFun := fun p =>
        (⟨((u⁻¹ : (GF2 d)ˣ) : GF2 d) * p.1.fst, ((u⁻¹ : (GF2 d)ˣ) : GF2 d) ^ 3 * p.1.snd⟩,
         Multiplicative.ofAdd (fun i => ((u⁻¹ : (GF2 d)ˣ) : GF2 d) * Multiplicative.toAdd p.2 i))
      left_inv := fun ⟨⟨a, b⟩, v⟩ => by
        refine Prod.ext ?_ ?_
        · ext
          · dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
          · dsimp only; rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
        · apply Multiplicative.toAdd.injective
          ext i
          simp only [toAdd_ofAdd, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun ⟨⟨a, b⟩, v⟩ => by
        refine Prod.ext ?_ ?_
        · ext
          · dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
          · dsimp only; rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
        · apply Multiplicative.toAdd.injective
          ext i
          simp only [toAdd_ofAdd, ← mul_assoc, Units.mul_inv, one_mul]
      map_mul' := fun ⟨⟨a₁, b₁⟩, v₁⟩ ⟨⟨a₂, b₂⟩, v₂⟩ => by
        refine Prod.ext ?_ ?_
        · ext
          · change (u : GF2 d) * (a₁ + a₂) = (u : GF2 d) * a₁ + (u : GF2 d) * a₂
            ring
          · change (u : GF2 d) ^ 3 * (b₁ + b₂ + a₁ * a₂ ^ 2) =
              (u : GF2 d) ^ 3 * b₁ + (u : GF2 d) ^ 3 * b₂ +
                ((u : GF2 d) * a₁) * ((u : GF2 d) * a₂) ^ 2
            ring
        · apply Multiplicative.toAdd.injective
          ext i
          change (u : GF2 d) * (Multiplicative.toAdd v₁ i + Multiplicative.toAdd v₂ i) =
            (u : GF2 d) * Multiplicative.toAdd v₁ i + (u : GF2 d) * Multiplicative.toAdd v₂ i
          ring }
  map_one' := by
    ext ⟨⟨a, b⟩, v⟩ : 1
    refine Prod.ext ?_ ?_
    · ext <;> simp
    · apply Multiplicative.toAdd.injective; ext i; simp
  map_mul' u v := by
    ext ⟨⟨a, b⟩, w⟩ : 1
    refine Prod.ext ?_ ?_
    · ext
      · change ((u * v : (GF2 d)ˣ) : GF2 d) * a = (u : GF2 d) * ((v : GF2 d) * a)
        simp [mul_assoc]
      · change ((u * v : (GF2 d)ˣ) : GF2 d) ^ 3 * b =
          (u : GF2 d) ^ 3 * ((v : GF2 d) ^ 3 * b)
        simp [mul_pow, mul_assoc]
    · apply Multiplicative.toAdd.injective
      ext i
      change ((u * v : (GF2 d)ˣ) : GF2 d) * Multiplicative.toAdd w i =
        (u : GF2 d) * ((v : GF2 d) * Multiplicative.toAdd w i)
      simp [mul_assoc]

/-- The finite solvable Frobenius group `G_n^{(d)} := (A(d, τ) × 𝔽_{2^d}^n) ⋊ C_{2^d - 1}`
of Theorem 1.2(a). -/
abbrev Part2aGroup (d n : ℕ) : Type :=
  Part2aKernel d n ⋊[part2aAction d n] (GF2 d)ˣ

/-! ### Family 2: 2-Adic Ring Extension Group `H_n` (Theorem 1.2(b)) -/

/-- The finite ring `R / 2^n R` where `R = ℤ_2[ζ_{31}] = 𝕎(𝔽_{32})`, realized canonically
as `TruncatedWittVector 2 n (GaloisField 2 5)`. -/
abbrev RingR2 (n : ℕ) : Type := TruncatedWittVector 2 n (GF2 5)

/-- The cyclic group `C_{62} ≅ ⟨-1⟩ × ⟨ζ_{31}⟩ = ℤˣ × 𝔽_{32}ˣ`. -/
abbrev C62 : Type := ℤˣ × (GF2 5)ˣ

/-- Teichmüller lift embedding `C_{62} →* (RingR2 n)ˣ` sending `(ε, u) ↦ ε · [u]`. -/
noncomputable def c62ToRingR2 (n : ℕ) : C62 →* RingR2 n where
  toFun p := ((p.1 : ℤ) : RingR2 n) * WittVector.truncate n (WittVector.teichmuller 2 (p.2 : GF2 5))
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Int.cast_mul, map_mul]
    ring

/-- Action of `C_{62}` on `A_n = Multiplicative (RingR2 n)` by ring multiplication. -/
noncomputable def part2bAction (n : ℕ) : C62 →* MulAut (Multiplicative (RingR2 n)) where
  toFun p :=
    { toFun := fun x => Multiplicative.ofAdd (c62ToRingR2 n p * Multiplicative.toAdd x)
      invFun := fun x => Multiplicative.ofAdd (c62ToRingR2 n p⁻¹ * Multiplicative.toAdd x)
      left_inv := fun x => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
      right_inv := fun x => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, toAdd_mul, mul_add] }
  map_one' := by
    ext x : 1
    apply Multiplicative.toAdd.injective
    change c62ToRingR2 n 1 * Multiplicative.toAdd x = Multiplicative.toAdd x
    rw [map_one, one_mul]
  map_mul' p q := by
    ext x : 1
    apply Multiplicative.toAdd.injective
    change c62ToRingR2 n (p * q) * Multiplicative.toAdd x =
      c62ToRingR2 n p * (c62ToRingR2 n q * Multiplicative.toAdd x)
    rw [map_mul, mul_assoc]

/-- The finite solvable group `H_n := (R / 2^n R) ⋊ C_{62}` of Theorem 1.2(b). -/
abbrev Part2bGroup (n : ℕ) : Type :=
  Multiplicative (RingR2 n) ⋊[part2bAction n] C62

/-! ### Family 3: Skew-Power-Series Frobenius Family `ℱ_{d-1}(𝔽_{2^d}) ⋊ C_{2^d - 1}` (Theorem 1.3(b)) -/

/-- The skew-power-series 2-group `ℱ_{d-1}(𝔽_{2^d}) = {1 + ∑_{k=1}^{d-1} a_k F^k}`
in `(𝔽_{2^d}[F]/(F^d))ˣ` with skew commutation `F a = a² F`.
Index `k : Fin (d - 1)` stores the coefficient `a_{k+1}` of `F^{k+1}`. -/
@[ext]
structure SkewPowerGroup (d : ℕ) where
  coeff : Fin (d - 1) → GF2 d

instance (d : ℕ) : Finite (SkewPowerGroup d) :=
  Finite.of_equiv (Fin (d - 1) → GF2 d)
    { toFun := SkewPowerGroup.mk
      invFun := SkewPowerGroup.coeff
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Multiplication in `SkewPowerGroup d`:
`(a * b)_m = a_m + b_m + ∑_{i + j + 1 = m} a_i · b_j^{2^{i + 1}}`. -/
noncomputable def skewMulCoeff {d : ℕ} (a b : Fin (d - 1) → GF2 d) (m : Fin (d - 1)) : GF2 d :=
  a m + b m +
    ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
      if i.val + j.val + 1 = m.val then a i * (b j) ^ (2 ^ (i.val + 1)) else 0

/-- Recursive left-inverse coefficients in `SkewPowerGroup d`. -/
noncomputable def skewInvAux {d : ℕ} (a : Fin (d - 1) → GF2 d) : (m : ℕ) → m < d - 1 → GF2 d
  | m, hm =>
    a ⟨m, hm⟩ +
      ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        if h : i.val + j.val + 1 = m then
          skewInvAux a i.val (lt_trans (by omega) hm) * (a j) ^ (2 ^ (i.val + 1))
        else 0
termination_by m => m

/-- Explicit inverse in `SkewPowerGroup d`. -/
noncomputable def skewInvCoeff {d : ℕ} (a : Fin (d - 1) → GF2 d) (m : Fin (d - 1)) : GF2 d :=
  skewInvAux a m.val m.isLt

private lemma skewMulCoeff_assoc {d : ℕ} (a b c : Fin (d - 1) → GF2 d) (m : Fin (d - 1)) :
    skewMulCoeff (skewMulCoeff a b) c m = skewMulCoeff a (skewMulCoeff b c) m := by
  simp only [skewMulCoeff]
  have hL :
      ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        (if i.val + j.val + 1 = m.val then
          (a i + b i + ∑ p : Fin (d - 1), ∑ q : Fin (d - 1),
            if p.val + q.val + 1 = i.val then a p * b q ^ 2 ^ (p.val + 1) else 0) *
          c j ^ 2 ^ (i.val + 1)
        else 0) =
      (∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        if i.val + j.val + 1 = m.val then a i * c j ^ 2 ^ (i.val + 1) else 0) +
      (∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        if i.val + j.val + 1 = m.val then b i * c j ^ 2 ^ (i.val + 1) else 0) +
      (∑ p : Fin (d - 1), ∑ q : Fin (d - 1), ∑ j : Fin (d - 1),
        if p.val + q.val + j.val + 2 = m.val then
          a p * b q ^ 2 ^ (p.val + 1) * c j ^ 2 ^ (p.val + q.val + 2)
        else 0) := by
    have hsplit : ∀ i j : Fin (d - 1),
        (if i.val + j.val + 1 = m.val then
          (a i + b i + ∑ p : Fin (d - 1), ∑ q : Fin (d - 1),
            if p.val + q.val + 1 = i.val then a p * b q ^ 2 ^ (p.val + 1) else 0) *
          c j ^ 2 ^ (i.val + 1)
        else 0) =
        (if i.val + j.val + 1 = m.val then a i * c j ^ 2 ^ (i.val + 1) else 0) +
        (if i.val + j.val + 1 = m.val then b i * c j ^ 2 ^ (i.val + 1) else 0) +
        (if i.val + j.val + 1 = m.val then
          ∑ p : Fin (d - 1), ∑ q : Fin (d - 1),
            if p.val + q.val + 1 = i.val then
              a p * b q ^ 2 ^ (p.val + 1) * c j ^ 2 ^ (i.val + 1)
            else 0
        else 0) := by
      intro i j
      split_ifs
      · simp only [add_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> simp
      · simp
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    trans ∑ j : Fin (d - 1), ∑ p : Fin (d - 1), ∑ q : Fin (d - 1),
      if p.val + q.val + j.val + 2 = m.val then
        a p * b q ^ 2 ^ (p.val + 1) * c j ^ 2 ^ (p.val + q.val + 2)
      else 0
    · refine Finset.sum_congr rfl fun j _ => ?_
      trans ∑ i : Fin (d - 1), ∑ p : Fin (d - 1), ∑ q : Fin (d - 1),
        if i.val + j.val + 1 = m.val ∧ p.val + q.val + 1 = i.val then
          a p * b q ^ 2 ^ (p.val + 1) * c j ^ 2 ^ (i.val + 1)
        else 0
      · refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : i.val + j.val + 1 = m.val
        · simp [h1]
        · simp [h1]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hsum : p.val + q.val + j.val + 2 = m.val
        · have hlt : p.val + q.val + 1 < d - 1 := by omega
          rw [Finset.sum_eq_single ⟨p.val + q.val + 1, hlt⟩]
          · simp only [hsum, ↓reduceIte, show p.val + q.val + 1 + j.val + 1 = m.val by omega,
              and_self, show p.val + q.val + 1 + 1 = p.val + q.val + 2 by omega]
          · intro i _ hne
            have : ¬ (i.val + j.val + 1 = m.val ∧ p.val + q.val + 1 = i.val) := by
              rintro ⟨_, h2⟩; exact hne (Fin.ext h2.symm)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hsum)]
          refine Finset.sum_eq_zero fun i _ => ?_
          have : ¬ (i.val + j.val + 1 = m.val ∧ p.val + q.val + 1 = i.val) := by omega
          simp [this]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have hR :
      ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        (if i.val + j.val + 1 = m.val then
          a i * (b j + c j + ∑ p : Fin (d - 1), ∑ q : Fin (d - 1),
            if p.val + q.val + 1 = j.val then b p * c q ^ 2 ^ (p.val + 1) else 0) ^ 2 ^ (i.val + 1)
        else 0) =
      (∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        if i.val + j.val + 1 = m.val then a i * b j ^ 2 ^ (i.val + 1) else 0) +
      (∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        if i.val + j.val + 1 = m.val then a i * c j ^ 2 ^ (i.val + 1) else 0) +
      (∑ i : Fin (d - 1), ∑ p : Fin (d - 1), ∑ q : Fin (d - 1),
        if i.val + p.val + q.val + 2 = m.val then
          a i * b p ^ 2 ^ (i.val + 1) * c q ^ 2 ^ (i.val + p.val + 2)
        else 0) := by
    have hpow_sum : ∀ (k : ℕ) (s : Finset (Fin (d - 1))) (f : Fin (d - 1) → GF2 d),
        (∑ x ∈ s, f x) ^ (2 ^ k) = ∑ x ∈ s, (f x) ^ (2 ^ k) := by
      intro k s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [zero_pow (pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0))]
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, add_pow_two_pow_gf2, ih, Finset.sum_insert hx]
    have hsplit : ∀ i j : Fin (d - 1),
        (if i.val + j.val + 1 = m.val then
          a i * (b j + c j + ∑ p : Fin (d - 1), ∑ q : Fin (d - 1),
            if p.val + q.val + 1 = j.val then b p * c q ^ 2 ^ (p.val + 1) else 0) ^ 2 ^ (i.val + 1)
        else 0) =
        (if i.val + j.val + 1 = m.val then a i * b j ^ 2 ^ (i.val + 1) else 0) +
        (if i.val + j.val + 1 = m.val then a i * c j ^ 2 ^ (i.val + 1) else 0) +
        (if i.val + j.val + 1 = m.val then
          ∑ p : Fin (d - 1), ∑ q : Fin (d - 1),
            if p.val + q.val + 1 = j.val then
              a i * b p ^ 2 ^ (i.val + 1) * c q ^ 2 ^ (i.val + p.val + 2)
            else 0
        else 0) := by
      intro i j
      split_ifs
      · rw [add_pow_two_pow_gf2, add_pow_two_pow_gf2, mul_add, mul_add]
        congr 1
        rw [hpow_sum (i.val + 1) Finset.univ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hpow_sum (i.val + 1) Finset.univ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs
        · rw [mul_pow, ← pow_mul, ← pow_add, mul_assoc]
          congr 2; congr 1; ring
        · simp [zero_pow (pow_ne_zero (i.val + 1) (by norm_num : (2 : ℕ) ≠ 0))]
      · simp
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    trans ∑ j : Fin (d - 1), ∑ p : Fin (d - 1), ∑ q : Fin (d - 1),
      if i.val + j.val + 1 = m.val ∧ p.val + q.val + 1 = j.val then
        a i * b p ^ 2 ^ (i.val + 1) * c q ^ 2 ^ (i.val + p.val + 2)
      else 0
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : i.val + j.val + 1 = m.val
      · simp [h1]
      · simp [h1]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hsum : i.val + p.val + q.val + 2 = m.val
      · have hlt : p.val + q.val + 1 < d - 1 := by omega
        rw [Finset.sum_eq_single ⟨p.val + q.val + 1, hlt⟩]
        · simp only [hsum, ↓reduceIte, show i.val + (p.val + q.val + 1) + 1 = m.val by omega,
            and_self]
        · intro j _ hne
          have : ¬ (i.val + j.val + 1 = m.val ∧ p.val + q.val + 1 = j.val) := by
            rintro ⟨_, h2⟩; exact hne (Fin.ext h2.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hsum)]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : ¬ (i.val + j.val + 1 = m.val ∧ p.val + q.val + 1 = j.val) := by omega
        simp [this]
  rw [hL, hR]
  ring

private lemma skewMulCoeff_inv_left {d : ℕ} (a : Fin (d - 1) → GF2 d) (m : Fin (d - 1)) :
    skewMulCoeff (skewInvCoeff a) a m = 0 := by
  simp only [skewMulCoeff, skewInvCoeff]
  rw [skewInvAux.eq_1]
  have hsum :
      (∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        if h : i.val + j.val + 1 = m.val then
          skewInvAux a i.val (lt_trans (by omega) m.isLt) * a j ^ 2 ^ (i.val + 1)
        else 0) =
      (∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        if i.val + j.val + 1 = m.val then
          skewInvAux a i.val i.isLt * a j ^ 2 ^ (i.val + 1)
        else 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  rw [hsum]
  set S := ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
    if i.val + j.val + 1 = m.val then skewInvAux a i.val i.isLt * a j ^ 2 ^ (i.val + 1) else 0
  calc (a m + S) + a m + S = (a m + a m) + (S + S) := by ring
    _ = 0 := by rw [add_self_gf2 (a m), add_self_gf2 S, add_zero]

noncomputable instance (d : ℕ) : Group (SkewPowerGroup d) where
  mul x y := ⟨skewMulCoeff x.coeff y.coeff⟩
  one := ⟨fun _ => 0⟩
  inv x := ⟨skewInvCoeff x.coeff⟩
  mul_assoc x y z := by
    ext m
    exact skewMulCoeff_assoc x.coeff y.coeff z.coeff m
  one_mul x := by
    ext m
    change skewMulCoeff (fun _ => 0) x.coeff m = x.coeff m
    simp [skewMulCoeff]
  mul_one x := by
    ext m
    change skewMulCoeff x.coeff (fun _ => 0) m = x.coeff m
    simp [skewMulCoeff, zero_pow (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))]
  inv_mul_cancel x := by
    ext m
    exact skewMulCoeff_inv_left x.coeff m

/-- Conjugation action of `C_{2^d - 1} = 𝔽_{2^d}ˣ` on `SkewPowerGroup d`:
`(u • a)_k = u^{2^{k+1} - 1} a_k`. -/
noncomputable def skewAction (d : ℕ) : (GF2 d)ˣ →* MulAut (SkewPowerGroup d) where
  toFun u :=
    { toFun := fun x => ⟨fun k => (u : GF2 d) ^ (2 ^ (k.val + 1) - 1) * x.coeff k⟩
      invFun := fun x => ⟨fun k => ((u⁻¹ : (GF2 d)ˣ) : GF2 d) ^ (2 ^ (k.val + 1) - 1) * x.coeff k⟩
      left_inv := fun x => by
        ext k
        dsimp only
        rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
      right_inv := fun x => by
        ext k
        dsimp only
        rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
      map_mul' := fun x y => by
        ext m
        change (u : GF2 d) ^ (2 ^ (m.val + 1) - 1) * skewMulCoeff x.coeff y.coeff m =
          skewMulCoeff (fun k => (u : GF2 d) ^ (2 ^ (k.val + 1) - 1) * x.coeff k)
            (fun k => (u : GF2 d) ^ (2 ^ (k.val + 1) - 1) * y.coeff k) m
        simp only [skewMulCoeff, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · rw [mul_pow, ← pow_mul]
          have hexp :
              (2 ^ (i.val + 1) - 1) + (2 ^ (j.val + 1) - 1) * 2 ^ (i.val + 1) =
              2 ^ (m.val + 1) - 1 := by
            have hi : 1 ≤ 2 ^ (i.val + 1) := Nat.one_le_pow _ _ (by norm_num)
            have hj : 1 ≤ 2 ^ (j.val + 1) := Nat.one_le_pow _ _ (by norm_num)
            have hpow : 2 ^ (j.val + 1) * 2 ^ (i.val + 1) = 2 ^ (m.val + 1) := by
              rw [← pow_add]; congr 1; omega
            zify [hi, hj, Nat.one_le_pow (m.val + 1) 2 (by norm_num)]
            have hpowz : ((2 ^ (j.val + 1) : ℕ) : ℤ) * (2 ^ (i.val + 1) : ℕ) =
                (2 ^ (m.val + 1) : ℕ) := by exact_mod_cast hpow
            linarith
          calc (u : GF2 d) ^ (2 ^ (m.val + 1) - 1) * (x.coeff i * y.coeff j ^ 2 ^ (i.val + 1))
              = (u : GF2 d) ^ ((2 ^ (i.val + 1) - 1) + (2 ^ (j.val + 1) - 1) * 2 ^ (i.val + 1)) *
                  (x.coeff i * y.coeff j ^ 2 ^ (i.val + 1)) := by rw [hexp]
            _ = (u : GF2 d) ^ (2 ^ (i.val + 1) - 1) * x.coeff i *
                  ((u : GF2 d) ^ ((2 ^ (j.val + 1) - 1) * 2 ^ (i.val + 1)) *
                    y.coeff j ^ 2 ^ (i.val + 1)) := by rw [pow_add]; ring
        · simp }
  map_one' := by
    ext x k
    simp
  map_mul' u v := by
    ext x k
    change ((u * v : (GF2 d)ˣ) : GF2 d) ^ (2 ^ (k.val + 1) - 1) * x.coeff k =
      (u : GF2 d) ^ (2 ^ (k.val + 1) - 1) * ((v : GF2 d) ^ (2 ^ (k.val + 1) - 1) * x.coeff k)
    simp [mul_pow, mul_assoc]

/-- The skew-power-series Frobenius group `ℱ_{d-1}(𝔽_{2^d}) ⋊ C_{2^d - 1}` of Theorem 1.3(b). -/
abbrev SkewFrobeniusGroup (d : ℕ) : Type :=
  SkewPowerGroup d ⋊[skewAction d] (GF2 d)ˣ

/-- Normal congruence filtration subgroup `K_t := {1 + ∑_{k ≥ t} a_k F^k} ◁ ℱ_{d-1}(𝔽_{2^d})`. -/
def skewCongruenceSubgroup (d t : ℕ) : Subgroup (SkewPowerGroup d) where
  carrier := {x | ∀ k : Fin (d - 1), k.val + 1 < t → x.coeff k = 0}
  mul_mem' {x y} hx hy m hm := by
    change skewMulCoeff x.coeff y.coeff m = 0
    simp only [skewMulCoeff, hx m hm, hy m hm, zero_add]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · rw [hx i (by omega), zero_mul]
    · rfl
  one_mem' _ _ := rfl
  inv_mem' {x} hx m hm := by
    change skewInvCoeff x.coeff m = 0
    have haux : ∀ n (hn : n < d - 1), n + 1 < t → skewInvAux x.coeff n hn = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn hnt
        rw [skewInvAux.eq_1, hx ⟨n, hn⟩ hnt, zero_add]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h
        · rw [ih i.val (by omega) (lt_trans (by omega) hn) (by omega), zero_mul]
        · rfl
    exact haux m.val m.isLt hm

/-- Binary-coordinate subgroup `H := 1 + F 𝔽_2[F]/(F^d) ≤ ℱ_{d-1}(𝔽_{2^d})`. -/
def skewBinarySubgroup (d : ℕ) : Subgroup (SkewPowerGroup d) where
  carrier := {x | ∀ k : Fin (d - 1), x.coeff k = 0 ∨ x.coeff k = 1}
  mul_mem' {x y} hx hy m := by
    have hbin_add : ∀ a b : GF2 d, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → a + b = 0 ∨ a + b = 1 := by
      rintro a b (rfl | rfl) (rfl | rfl)
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
      · exact Or.inl (add_self_gf2 1)
    have hbin_mul : ∀ a b : GF2 d, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → a * b = 0 ∨ a * b = 1 := by
      rintro a b (rfl | rfl) (rfl | rfl) <;> simp
    have hbin_pow : ∀ (a : GF2 d) (k : ℕ), (a = 0 ∨ a = 1) → k ≠ 0 → a ^ k = 0 ∨ a ^ k = 1 := by
      rintro a k (rfl | rfl) hk
      · exact Or.inl (zero_pow hk)
      · exact Or.inr (one_pow k)
    have hbin_sum : ∀ (s : Finset (Fin (d - 1))) (f : Fin (d - 1) → GF2 d),
        (∀ i ∈ s, f i = 0 ∨ f i = 1) → (∑ i ∈ s, f i) = 0 ∨ (∑ i ∈ s, f i) = 1 := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => exact Or.inl rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hbin_add _ _ (hf a (Finset.mem_insert_self a s))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    change skewMulCoeff x.coeff y.coeff m = 0 ∨ skewMulCoeff x.coeff y.coeff m = 1
    simp only [skewMulCoeff]
    refine hbin_add _ _ (hbin_add _ _ (hx m) (hy m))
      (hbin_sum Finset.univ _ fun i _ => hbin_sum Finset.univ _ fun j _ => ?_)
    split_ifs
    · exact hbin_mul _ _ (hx i) (hbin_pow _ _ (hy j) (pow_ne_zero _ (by norm_num)))
    · exact Or.inl rfl
  one_mem' _ := Or.inl rfl
  inv_mem' {x} hx m := by
    have hbin_add : ∀ a b : GF2 d, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → a + b = 0 ∨ a + b = 1 := by
      rintro a b (rfl | rfl) (rfl | rfl)
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
      · exact Or.inl (add_self_gf2 1)
    have hbin_mul : ∀ a b : GF2 d, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → a * b = 0 ∨ a * b = 1 := by
      rintro a b (rfl | rfl) (rfl | rfl) <;> simp
    have hbin_pow : ∀ (a : GF2 d) (k : ℕ), (a = 0 ∨ a = 1) → k ≠ 0 → a ^ k = 0 ∨ a ^ k = 1 := by
      rintro a k (rfl | rfl) hk
      · exact Or.inl (zero_pow hk)
      · exact Or.inr (one_pow k)
    have hbin_sum : ∀ (s : Finset (Fin (d - 1))) (f : Fin (d - 1) → GF2 d),
        (∀ i ∈ s, f i = 0 ∨ f i = 1) → (∑ i ∈ s, f i) = 0 ∨ (∑ i ∈ s, f i) = 1 := by
      intro s f hf
      classical
      induction s using Finset.induction_on with
      | empty => exact Or.inl rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hbin_add _ _ (hf a (Finset.mem_insert_self a s))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    change skewInvCoeff x.coeff m = 0 ∨ skewInvCoeff x.coeff m = 1
    have haux : ∀ n (hn : n < d - 1), skewInvAux x.coeff n hn = 0 ∨ skewInvAux x.coeff n hn = 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        rw [skewInvAux.eq_1]
        refine hbin_add _ _ (hx ⟨n, hn⟩)
          (hbin_sum Finset.univ _ fun i _ => hbin_sum Finset.univ _ fun j _ => ?_)
        split_ifs with h
        · exact hbin_mul _ _ (ih i.val (by omega) (lt_trans (by omega) hn))
            (hbin_pow _ _ (hx j) (pow_ne_zero _ (by norm_num)))
        · exact Or.inl rfl
    exact haux m.val m.isLt

end MoretoZeros
