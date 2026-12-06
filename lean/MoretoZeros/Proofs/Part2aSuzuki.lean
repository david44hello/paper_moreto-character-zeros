module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Defs.Families
public import MoretoZeros.Proofs.FrobeniusChars
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-!
# Disproof of Part II via Suzuki 2-Group Frobenius Families (Theorem 1.2(a) & Section 6)

Self-contained proofs of:
- `thm_1_2a_disproof_part2_proved` (`C02`): full structural and character-zero analysis of
  `G_n^{(d)} = (A(d, τ) × 𝔽_{2^d}^n) ⋊ C_{2^d - 1}` for every odd `d ≥ 3` and `n : ℕ`.
- `thm_1_2a_part2_false_proved` (`C03`): refutation of Moretó's (2021) Conjecture 3.2 Part II
  at constant `m(G) = 6` (`d = 3`).
- `sec_6_anz_part2a_proved` (`C23`): every nonlinear irreducible character of `G_n^{(d)}`
  vanishes on precisely `2^d - 2` conjugacy classes.

Also exposes reusable `GF2 d` trace duality helpers (`gf2Trace`, `gf2TraceZ2`, `gf2_dual_trace`)
for `Part2bPadic.lean` and `FrontierSkew.lean`.
-/

namespace MoretoZeros.Proofs

open MoretoZeros

noncomputable instance instFintypeGF2 (d : ℕ) : Fintype (GF2 d) := Fintype.ofFinite _
noncomputable instance instDecidableEqGF2 (d : ℕ) : DecidableEq (GF2 d) := Classical.decEq _

/-! ### Part 1: Reusable `GF2 d` Arithmetic and Trace Duality -/

lemma gf2_card {d : ℕ} (hd : d ≠ 0) : Nat.card (GF2 d) = 2 ^ d :=
  GaloisField.card 2 d hd

lemma gf2_fintype_card {d : ℕ} (hd : d ≠ 0) : Fintype.card (GF2 d) = 2 ^ d := by
  rw [← Nat.card_eq_fintype_card]
  exact gf2_card hd

lemma gf2_units_card {d : ℕ} (hd : d ≠ 0) : Nat.card (GF2 d)ˣ = 2 ^ d - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_units, gf2_fintype_card hd]

lemma gf2_add_self {d : ℕ} (x : GF2 d) : x + x = 0 := by
  have h2 : (2 : GF2 d) = 0 := CharP.cast_eq_zero (GF2 d) 2
  calc x + x = (2 : GF2 d) * x := by ring
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

lemma gf2_neg_eq {d : ℕ} (x : GF2 d) : -x = x := by
  have h := gf2_add_self x
  exact neg_eq_iff_add_eq_zero.mpr h

lemma gf2_sub_eq_add {d : ℕ} (x y : GF2 d) : x - y = x + y := by
  rw [sub_eq_add_neg, gf2_neg_eq]

lemma gf2_add_sq {d : ℕ} (x y : GF2 d) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : (2 : GF2 d) = 0 := CharP.cast_eq_zero (GF2 d) 2
  calc (x + y) ^ 2 = x ^ 2 + (2 : GF2 d) * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + 0 * (x * y) + y ^ 2 := by rw [h2]
    _ = x ^ 2 + y ^ 2 := by ring

lemma gf2_add_pow_two_pow {d : ℕ} (k : ℕ) (x y : GF2 d) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, gf2_add_sq, ← pow_mul, ← pow_mul]

lemma gf2_pow_card {d : ℕ} (hd : d ≠ 0) (x : GF2 d) : x ^ (2 ^ d) = x := by
  have h := FiniteField.pow_card x
  rwa [gf2_fintype_card hd] at h

lemma gf2_sq_surjective {d : ℕ} : Function.Surjective (fun x : GF2 d => x ^ 2) := by
  refine Finite.surjective_of_injective fun x y hxy => ?_
  have h0 : (x + y) ^ 2 = 0 := by
    rw [gf2_add_sq, hxy, gf2_add_self]
  have hxy0 : x + y = 0 := eq_zero_of_pow_eq_zero h0
  rw [← gf2_sub_eq_add] at hxy0
  exact sub_eq_zero.mp hxy0

/-- Explicit Frobenius trace `Tr_{𝔽_{2^d}/𝔽_2}(x) = ∑_{i=0}^{d-1} x^{2^i}` inside `GF2 d`. -/
noncomputable def gf2Trace (d : ℕ) (x : GF2 d) : GF2 d :=
  ∑ i : Fin d, x ^ (2 ^ i.val)

lemma gf2Trace_zero (d : ℕ) : gf2Trace d 0 = 0 := by
  refine Finset.sum_eq_zero fun i _ => zero_pow (pow_ne_zero i.val (by norm_num))

lemma gf2Trace_add (d : ℕ) (x y : GF2 d) :
    gf2Trace d (x + y) = gf2Trace d x + gf2Trace d y := by
  simp only [gf2Trace, gf2_add_pow_two_pow, Finset.sum_add_distrib]

lemma gf2Trace_sq {d : ℕ} (hd : d ≠ 0) (x : GF2 d) :
    gf2Trace d (x ^ 2) = gf2Trace d x := by
  simp only [gf2Trace]
  have hterm : ∀ i : Fin d, (x ^ 2) ^ (2 ^ i.val) = x ^ (2 ^ (i.val + 1)) := fun i => by
    rw [← pow_mul, pow_succ']
  simp_rw [hterm]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  let shift : Fin d ≃ Fin d :=
    { toFun := fun i => ⟨(i.val + 1) % d, Nat.mod_lt _ hd_pos⟩
      invFun := fun i => ⟨(i.val + (d - 1)) % d, Nat.mod_lt _ hd_pos⟩
      left_inv := fun i => by
        apply Fin.ext
        dsimp only
        have hi := i.isLt
        by_cases hlast : i.val + 1 = d
        · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have hlt : i.val + 1 < d := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have : i.val + 1 + (d - 1) = d + i.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
      right_inv := fun i => by
        apply Fin.ext
        dsimp only
        have hi := i.isLt
        by_cases h0 : i.val = 0
        · have hlt : d - 1 < d := by omega
          rw [h0, zero_add, Nat.mod_eq_of_lt hlt]
          have : d - 1 + 1 = d := by omega
          rw [this, Nat.mod_self]
        · have h1 : i.val + (d - 1) = d + (i.val - 1) := by omega
          have h2 : i.val - 1 < d := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
          have h3 : i.val - 1 + 1 = i.val := by omega
          rw [h3, Nat.mod_eq_of_lt hi] }
  refine Fintype.sum_equiv shift _ _ fun i => ?_
  change x ^ 2 ^ (i.val + 1) = x ^ 2 ^ ((i.val + 1) % d)
  have hi := i.isLt
  by_cases hlast : i.val + 1 = d
  · rw [hlast, Nat.mod_self, pow_zero, pow_one, gf2_pow_card hd]
  · have hlt : i.val + 1 < d := by omega
    rw [Nat.mod_eq_of_lt hlt]

lemma gf2Trace_eq_zero_or_one {d : ℕ} (hd : d ≠ 0) (x : GF2 d) :
    gf2Trace d x = 0 ∨ gf2Trace d x = 1 := by
  have hsq : (gf2Trace d x) ^ 2 = gf2Trace d x := by
    have hsum_sq : ∀ (s : Finset (Fin d)) (f : Fin d → GF2 d),
        (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, gf2_add_sq, ih, Finset.sum_insert ha]
    calc (gf2Trace d x) ^ 2
        = ∑ i : Fin d, (x ^ (2 ^ i.val)) ^ 2 := hsum_sq Finset.univ _
      _ = ∑ i : Fin d, (x ^ 2) ^ (2 ^ i.val) := by
          refine Finset.sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = gf2Trace d (x ^ 2) := rfl
      _ = gf2Trace d x := gf2Trace_sq hd x
  have hfac : gf2Trace d x * (gf2Trace d x - 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

lemma exists_gf2Trace_ne_zero {d : ℕ} (hd : d ≠ 0) : ∃ x : GF2 d, gf2Trace d x ≠ 0 := by
  -- The trace polynomial P(X) = ∑_{i=0}^{d-1} X^{2^i} has degree 2^(d-1) < 2^d = |GF2 d|.
  let P : Polynomial (GF2 d) := ∑ i : Fin d, Polynomial.X ^ (2 ^ i.val)
  have hP_eval : ∀ x : GF2 d, P.eval x = gf2Trace d x := fun x => by
    simp [P, gf2Trace, Polynomial.eval_finsetSum]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congr_arg (fun q : Polynomial (GF2 d) => q.coeff (2 ^ (d - 1))) h0
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
    have hsum : (∑ b : Fin d, (Polynomial.X ^ 2 ^ b.val : Polynomial (GF2 d)).coeff (2 ^ (d - 1))) = 1 := by
      rw [Finset.sum_eq_single (⟨d - 1, by omega⟩ : Fin d)]
      · simp [Polynomial.coeff_X_pow]
      · intro i _ hne
        have hne_val : 2 ^ i.val ≠ 2 ^ (d - 1) := by
          intro heq
          have hi := Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq
          exact hne (Fin.ext hi)
        simp [Polynomial.coeff_X_pow, hne_val.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hc
    exact one_ne_zero hc
  have hP_deg : P.natDegree ≤ 2 ^ (d - 1) := by
    refine le_trans (Polynomial.natDegree_sum_le Finset.univ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    change (Polynomial.X ^ (2 ^ i.val) : Polynomial (GF2 d)).natDegree ≤ 2 ^ (d - 1)
    rw [Polynomial.natDegree_X_pow]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset (GF2 d)).val ⊆ P.roots := by
    intro x _
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval]
    exact hall x
  have hcard1 : Fintype.card (GF2 d) ≤ P.roots.card := by
    calc Fintype.card (GF2 d) = (Finset.univ : Finset (GF2 d)).val.card := rfl
      _ ≤ P.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hsub)
  have hcard2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  have h2d : 2 ^ (d - 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [gf2_fintype_card hd] at hcard1
  omega

/-- Trace map `GF2 d →+ ZMod 2`. -/
noncomputable def gf2TraceZ2 (d : ℕ) (hd : d ≠ 0) : GF2 d →+ ZMod 2 where
  toFun x := if gf2Trace d x = 0 then 0 else 1
  map_zero' := by simp [gf2Trace_zero]
  map_add' x y := by
    rw [gf2Trace_add]
    rcases gf2Trace_eq_zero_or_one hd x with hx | hx <;>
    rcases gf2Trace_eq_zero_or_one hd y with hy | hy
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy, gf2_add_self]
      decide

lemma gf2TraceZ2_sq {d : ℕ} (hd : d ≠ 0) (x : GF2 d) :
    gf2TraceZ2 d hd (x ^ 2) = gf2TraceZ2 d hd x := by
  simp [gf2TraceZ2, gf2Trace_sq hd]

/-- Trace duality: every additive homomorphism `f : GF2 d →+ ZMod 2` is of the form
`b ↦ gf2TraceZ2 d hd (u * b)` for a unique `u : GF2 d`. -/
lemma gf2_dual_trace {d : ℕ} (hd : d ≠ 0) (f : GF2 d →+ ZMod 2) :
    ∃! u : GF2 d, ∀ b : GF2 d, f b = gf2TraceZ2 d hd (u * b) := by
  let Φ : GF2 d →ₗ[ZMod 2] (GF2 d →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun u =>
        { toFun := fun b => gf2TraceZ2 d hd (u * b)
          map_add' := fun b₁ b₂ => by rw [mul_add, map_add]
          map_smul' := fun c b => by
            fin_cases c
            · change gf2TraceZ2 d hd (u * ((0 : ZMod 2) • b)) = (0 : ZMod 2) * gf2TraceZ2 d hd (u * b)
              simp [zero_smul]
            · change gf2TraceZ2 d hd (u * ((1 : ZMod 2) • b)) = (1 : ZMod 2) * gf2TraceZ2 d hd (u * b)
              simp [one_smul] }
      map_add' := fun u₁ u₂ => by
        ext b
        change gf2TraceZ2 d hd ((u₁ + u₂) * b) = gf2TraceZ2 d hd (u₁ * b) + gf2TraceZ2 d hd (u₂ * b)
        rw [add_mul, map_add]
      map_smul' := fun c u => by
        ext b
        fin_cases c
        · change gf2TraceZ2 d hd (((0 : ZMod 2) • u) * b) = (0 : ZMod 2) * gf2TraceZ2 d hd (u * b)
          simp [zero_smul]
        · change gf2TraceZ2 d hd (((1 : ZMod 2) • u) * b) = (1 : ZMod 2) * gf2TraceZ2 d hd (u * b)
          simp [one_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu0
    obtain ⟨x₀, hx₀⟩ := exists_gf2Trace_ne_zero hd
    have hev := LinearMap.congr_fun hu (u⁻¹ * x₀)
    change gf2TraceZ2 d hd (u * (u⁻¹ * x₀)) = 0 at hev
    rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul] at hev
    simp [gf2TraceZ2, hx₀] at hev
  have hfin : Module.finrank (ZMod 2) (GF2 d →ₗ[ZMod 2] ZMod 2) =
      Module.finrank (ZMod 2) (GF2 d) := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  have _ : Finite (GF2 d →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (GF2 d →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GF2 d) = Fintype.card (GF2 d →ₗ[ZMod 2] ZMod 2) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := GF2 d),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := GF2 d →ₗ[ZMod 2] ZMod 2), hfin]
  have hΦ_surj : Function.Surjective Φ :=
    ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard⟩).2
  let fl : GF2 d →ₗ[ZMod 2] ZMod 2 :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c b => by
        fin_cases c
        · change f ((0 : ZMod 2) • b) = (0 : ZMod 2) * f b
          simp [zero_smul]
        · change f ((1 : ZMod 2) • b) = (1 : ZMod 2) * f b
          simp [one_smul] }
  obtain ⟨u, hu⟩ := hΦ_surj fl
  refine ⟨u, fun b => (LinearMap.congr_fun hu b).symm, fun u' hu' => ?_⟩
  apply hΦ_inj
  ext b
  have h1 : gf2TraceZ2 d hd (u * b) = f b := LinearMap.congr_fun hu b
  change gf2TraceZ2 d hd (u' * b) = gf2TraceZ2 d hd (u * b)
  rw [← hu' b, h1]

/-! ### Part 2: Odd `d ≥ 3` Coprimality (`gcd(3, 2^d - 1) = 1`) and `Part2aGroup` Structure -/

lemma pow_two_odd_mod_three {d : ℕ} (hodd : Odd d) : 2 ^ d % 3 = 2 := by
  rcases hodd with ⟨k, rfl⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by ring
    rw [hpow, Nat.mul_mod, ih]

lemma coprime_three_two_pow_sub_one {d : ℕ} (hodd : Odd d) :
    Nat.Coprime 3 (2 ^ d - 1) := by
  have hmod := pow_two_odd_mod_three hodd
  have hge : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  have hsub : (2 ^ d - 1) % 3 = 1 := by omega
  have hndvd : ¬ (3 ∣ 2 ^ d - 1) := by
    rintro ⟨m, hm⟩
    omega
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hndvd

lemma gf2_cube_eq_one_iff {d : ℕ} (hd : d ≠ 0) (hodd : Odd d) (u : (GF2 d)ˣ) :
    u ^ 3 = 1 ↔ u = 1 := by
  constructor
  · intro h3
    have hdvd1 : orderOf u ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr h3
    have hdvd2 : orderOf u ∣ 2 ^ d - 1 := by
      rw [← gf2_units_card hd]
      exact orderOf_dvd_natCard u
    have h1 : orderOf u = 1 :=
      Nat.eq_one_of_dvd_coprimes (coprime_three_two_pow_sub_one hodd) hdvd1 hdvd2
    exact orderOf_eq_one_iff.mp h1
  · rintro rfl; simp

lemma gf2_cube_bijective {d : ℕ} (hd : d ≠ 0) (hodd : Odd d) :
    Function.Bijective (fun a : GF2 d => a ^ 3) := by
  have hinj : Function.Injective (fun a : GF2 d => a ^ 3) := by
    intro a b hab
    dsimp only at hab
    by_cases hb : b = 0
    · subst hb
      rw [zero_pow (by norm_num)] at hab
      exact eq_zero_of_pow_eq_zero hab
    · have ha : a ≠ 0 := by
        intro ha0
        subst ha0
        rw [zero_pow (by norm_num)] at hab
        exact hb (eq_zero_of_pow_eq_zero hab.symm)
      let u : (GF2 d)ˣ := Units.mk0 (a * b⁻¹) (mul_ne_zero ha (inv_ne_zero hb))
      have hu3 : u ^ 3 = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        change (a * b⁻¹) ^ 3 = 1
        rw [mul_pow, inv_pow, hab, mul_inv_cancel₀ (pow_ne_zero 3 hb)]
      have hu1 : u = 1 := (gf2_cube_eq_one_iff hd hodd u).mp hu3
      have hval : a * b⁻¹ = 1 := congr_arg Units.val hu1
      exact mul_inv_eq_one₀ hb |>.mp hval
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

lemma part2aAction_fpf {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (n : ℕ) :
    ∀ u : (GF2 d)ˣ, u ≠ 1 → ∀ x : Part2aKernel d n, part2aAction d n u x = x → x = 1 := by
  have hd0 : d ≠ 0 := by omega
  intro u hu ⟨⟨a, b⟩, v⟩ hfix
  have hu1 : (u : GF2 d) ≠ 1 := fun h => hu (Units.ext h)
  have hu3 : (u : GF2 d) ^ 3 ≠ 1 := fun h => by
    have : u ^ 3 = 1 := Units.ext (by simpa using h)
    exact hu ((gf2_cube_eq_one_iff hd0 hodd u).mp this)
  have h1 := congr_arg (fun p : Part2aKernel d n => p.1.fst) hfix
  have h2 := congr_arg (fun p : Part2aKernel d n => p.1.snd) hfix
  have h3 := congr_arg (fun p : Part2aKernel d n => Multiplicative.toAdd p.2) hfix
  change (u : GF2 d) * a = a at h1
  change (u : GF2 d) ^ 3 * b = b at h2
  have ha : a = 0 := by
    have : ((u : GF2 d) - 1) * a = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hu1)
  have hb : b = 0 := by
    have : ((u : GF2 d) ^ 3 - 1) * b = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hu3)
  have hv : v = 1 := by
    apply Multiplicative.toAdd.injective
    ext i
    have hi : (u : GF2 d) * Multiplicative.toAdd v i = Multiplicative.toAdd v i :=
      congr_fun h3 i
    have : ((u : GF2 d) - 1) * Multiplicative.toAdd v i = 0 := by linear_combination hi
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hu1)
  refine Prod.ext ?_ hv
  ext <;> simp [ha, hb]
  · rfl
  · rfl

lemma part2aKernel_card {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    Nat.card (Part2aKernel d n) = 2 ^ ((n + 2) * d) := by
  have hsuz : Nat.card (Suzuki2Group d) = 2 ^ (2 * d) := by
    let e : Suzuki2Group d ≃ GF2 d × GF2 d :=
      { toFun := fun s => (s.fst, s.snd)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, gf2_card hd, ← pow_add, two_mul]
  have hvec : Nat.card (Multiplicative (Fin n → GF2 d)) = 2 ^ (n * d) := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, gf2_fintype_card hd, ← pow_mul, mul_comm]
  rw [Nat.card_prod, hsuz, hvec, ← pow_add]
  congr 1
  ring

lemma part2aKernel_isPGroup {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    IsPGroup 2 (Part2aKernel d n) :=
  IsPGroup.iff_card.mpr ⟨(n + 2) * d, part2aKernel_card hd n⟩

lemma part2aKernel_mem_center_iff {d : ℕ} (hd : 3 ≤ d) (n : ℕ) (x : Part2aKernel d n) :
    x ∈ Subgroup.center (Part2aKernel d n) ↔ x.1.fst = 0 := by
  have hd0 : d ≠ 0 := by omega
  rcases x with ⟨⟨a, b⟩, v⟩
  constructor
  · intro hx
    by_contra ha
    -- Pick c ∈ GF2 d with c ≠ 0 and c ≠ a (since |GF2 d| = 2^d ≥ 8 > 2).
    have hcard : 2 < Fintype.card (GF2 d) := by
      rw [gf2_fintype_card hd0]
      have : 8 ≤ 2 ^ d := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      omega
    have hex_c : ∃ c : GF2 d, c ≠ 0 ∧ c ≠ a := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ : Finset (GF2 d)) ⊆ ({0, a} : Finset (GF2 d)) := by
        intro c _
        by_cases hc0 : c = 0
        · simp [hc0]
        · simp [hno c hc0]
      have hle := Finset.card_le_card hsub
      have h2 : ({0, a} : Finset (GF2 d)).card ≤ 2 := Finset.card_le_two
      have : Fintype.card (GF2 d) ≤ 2 := le_trans hle h2
      omega
    obtain ⟨c, hc0, hca⟩ := hex_c
    have hcomm := Subgroup.mem_center_iff.mp hx (⟨c, 0⟩, 1)
    have hsnd := congr_arg (fun p : Part2aKernel d n => p.1.snd) hcomm
    change 0 + b + c * a ^ 2 = b + 0 + a * c ^ 2 at hsnd
    have h0 : a * c * (c - a) = 0 := by linear_combination -hsnd
    rcases mul_eq_zero.mp h0 with hac | hsub
    · rcases mul_eq_zero.mp hac with ha0 | hc0'
      · exact ha ha0
      · exact hc0 hc0'
    · exact hca (sub_eq_zero.mp hsub)
  · intro ha
    dsimp only at ha
    subst ha
    rw [Subgroup.mem_center_iff]
    rintro ⟨⟨a₂, b₂⟩, v₂⟩
    refine Prod.ext ?_ ?_
    · ext
      · change a₂ + 0 = 0 + a₂; ring
      · change b₂ + b + a₂ * 0 ^ 2 = b + b₂ + 0 * a₂ ^ 2; ring
    · apply Multiplicative.toAdd.injective
      ext i
      change Multiplicative.toAdd v₂ i + Multiplicative.toAdd v i =
        Multiplicative.toAdd v i + Multiplicative.toAdd v₂ i
      ring

lemma part2aKernel_noncomm {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    ¬ IsMulCommutative (Part2aKernel d n) := by
  intro hcomm
  have hmem : ((⟨1, 0⟩, 1) : Part2aKernel d n) ∈ Subgroup.center (Part2aKernel d n) := by
    rw [Subgroup.mem_center_iff]
    intro y
    exact IsMulCommutative.is_comm.comm y _
  have h0 := (part2aKernel_mem_center_iff hd n _).mp hmem
  exact one_ne_zero h0

lemma part2aKernel_derivedLength {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    derivedLength (Part2aKernel d n) = 2 := by
  apply derivedLength_eq_of_derivedSeries (by norm_num)
  · -- derivedSeries 2 = ⊥ because derivedSeries 1 ≤ center!
    have hle : derivedSeries (Part2aKernel d n) 1 ≤ Subgroup.center (Part2aKernel d n) := by
      rw [derivedSeries_one, commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨⟨⟨a₁, b₁⟩, v₁⟩, ⟨⟨a₂, b₂⟩, v₂⟩, rfl⟩
      rw [SetLike.mem_coe, part2aKernel_mem_center_iff hd n]
      change (a₁ + a₂) + a₁ + a₂ = 0
      calc (a₁ + a₂) + a₁ + a₂ = (a₁ + a₁) + (a₂ + a₂) := by ring
        _ = 0 := by rw [gf2_add_self, gf2_add_self, add_zero]
    rw [derivedSeries_succ]
    refine le_bot_iff.mp (Subgroup.commutator_le.mpr fun x hx y _ => ?_)
    have hxc := hle hx
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
    exact (Subgroup.mem_center_iff.mp hxc y).symm
  · intro h1
    apply part2aKernel_noncomm hd n
    refine ⟨⟨fun x y => ?_⟩⟩
    have hmem : x * y * x⁻¹ * y⁻¹ ∈ derivedSeries (Part2aKernel d n) 1 := by
      rw [derivedSeries_one]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    rw [h1, Subgroup.mem_bot] at hmem
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = y * x := by rw [hmem, one_mul]

/-! ### Part 3: Character Non-Vanishing on `Part2aKernel d n` -/

lemma sum_pm_one_odd_ne_zero {α : Type*} (s : Finset α) (hodd : Odd s.card)
    (f : α → ℂ) (hf : ∀ a ∈ s, f a = 1 ∨ f a = -1) :
    ∑ a ∈ s, f a ≠ 0 := by
  classical
  have hint : ∀ (t : Finset α), (∀ a ∈ t, f a = 1 ∨ f a = -1) →
      ∃ m : ℤ, ∑ a ∈ t, f a = (m : ℂ) ∧ m % 2 = (t.card : ℤ) % 2 := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp, by simp⟩
    | insert a t ha ih =>
      intro ht
      obtain ⟨m, hm, hpar⟩ := ih fun b hb => ht b (Finset.mem_insert_of_mem hb)
      rw [Finset.sum_insert ha, hm, Finset.card_insert_of_notMem ha]
      rcases ht a (Finset.mem_insert_self a t) with ha1 | ham1
      · refine ⟨1 + m, by push_cast; rw [ha1], by push_cast; omega⟩
      · refine ⟨-1 + m, by push_cast; rw [ham1], by push_cast; omega⟩
  obtain ⟨m, hm, hpar⟩ := hint s hf
  rw [hm]
  intro h0
  have hm0 : m = 0 := Int.cast_injective (α := ℂ) (by simpa using h0)
  rcases hodd with ⟨k, hk⟩
  rw [hm0, hk] at hpar
  omega

/-- Main character non-vanishing theorem on `G_n^{(d)}`:
every nonlinear irreducible character `χ` of `Part2aGroup d n` is nonzero on every element
of the Frobenius kernel `Part2aKernel d n`. -/
theorem part2a_nonlinear_char_ne_zero_on_kernel (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) (n : ℕ)
    (χ : Part2aGroup d n → ℂ) (hχ : IsIrrChar χ) (hnl : χ 1 ≠ 1) (x : Part2aKernel d n) :
    χ (SemidirectProduct.inl x) ≠ 0 := by
  classical
  have hd0 : d ≠ 0 := by omega
  rcases clifford_semidirectProduct (part2aAction d n) hχ with ⟨h1, _⟩ |
    ⟨_, _, θ, e, O, hθ_irr, _, he_pos, hO_mem, hsum_O, hnorm_frob⟩
  · exact absurd h1 hnl
  · have hO_frob : e ^ 2 * O.card = 2 ^ d - 1 := by
      rw [hnorm_frob (part2aAction_fpf hd hodd n), gf2_units_card hd0]
    have h2d_odd : Odd (2 ^ d - 1) := by
      have h2ge : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2even : Even (2 ^ d) := by
        refine ⟨2 ^ (d - 1), ?_⟩
        rw [← two_mul, ← pow_succ']
        congr 1; omega
      rcases h2even with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    have hO_odd : Odd O.card := by
      by_contra hev
      rw [Nat.not_odd_iff_even] at hev
      rcases hev with ⟨m, hm⟩
      have h2e : Even (e ^ 2 * O.card) := ⟨e ^ 2 * m, by rw [hm]; ring⟩
      rw [hO_frob] at h2e
      exact Nat.not_even_iff_odd.mpr h2d_odd h2e
    -- Extract the irreducible representation ρθ realizing θ on Q = Part2aKernel d n.
    rcases hθ_irr with ⟨k, ρθ, hρθ_irr, rfl⟩
    have _ : ρθ.IsIrreducible := hρθ_irr
    have hkpos : 0 < k := by
      by_contra hk0
      have h0 : k = 0 := by omega
      subst h0
      have _ : Subsingleton (Subrepresentation ρθ) :=
        ⟨fun A B => Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)⟩
      exact bot_ne_top (Subsingleton.elim (⊥ : Subrepresentation ρθ) ⊤)
    have hθ1_ne : ρθ.character 1 ≠ 0 := by
      rw [ρθ.char_one, Module.finrank_fin_fun]
      exact Nat.cast_ne_zero.mpr hkpos.ne'
    -- Every central element z = ((0, b), v) acts as a ±1 scalar on ρθ!
    have hcent_sq : ∀ z : Part2aKernel d n, z.1.fst = 0 → z ^ 2 = 1 := by
      rintro ⟨⟨a, b⟩, v⟩ ha
      dsimp only at ha; subst ha
      rw [sq]
      refine Prod.ext ?_ ?_
      · ext
        · change (0 : GF2 d) + 0 = 0; simp
        · change b + b + 0 * 0 ^ 2 = 0; simp [gf2_add_self]
      · apply Multiplicative.toAdd.injective
        ext i
        change Multiplicative.toAdd v i + Multiplicative.toAdd v i = 0
        exact gf2_add_self _
    have hcent_scalar : ∀ z : Part2aKernel d n, z.1.fst = 0 →
        ∃ c : ℂ, ρθ z = c • (1 : Module.End ℂ (Fin k → ℂ)) ∧ (c = 1 ∨ c = -1) := by
      intro z hz
      have hzc : z ∈ Subgroup.center (Part2aKernel d n) :=
        (part2aKernel_mem_center_iff hd n z).mpr hz
      obtain ⟨c, hρz, hcpow, _⟩ := isIrreducible_central_scalar ρθ hzc
      have hdvd : orderOf z ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (hcent_sq z hz)
      have hc2 : c ^ 2 = 1 := by
        rcases hdvd with ⟨m, hm⟩
        rw [hm, pow_mul, hcpow, one_pow]
      have hpm : c = 1 ∨ c = -1 := by
        have : (c - 1) * (c + 1) = 0 := by linear_combination hc2
        rcases mul_eq_zero.mp this with h1 | hm1
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left hm1)
      exact ⟨c, hρz, hpm⟩
    -- Extract the scalar function on the center z = ((0, b), v).
    have hcent_char : ∀ z : Part2aKernel d n, z.1.fst = 0 →
        ρθ.character z = ρθ.character 1 ∨ ρθ.character z = -ρθ.character 1 := by
      intro z hz
      obtain ⟨c, hρz, hc⟩ := hcent_scalar z hz
      have hcz : ρθ.character z = c * ρθ.character 1 := by
        simp [Representation.character, hρz]
      rw [hcz]
      rcases hc with rfl | rfl <;> simp
    -- Split into Case 1 (trivial on Z(A(d, τ)) = {((0, b), 1)}) vs Case 2 (nontrivial on Z(A(d, τ))).
    by_cases hZA : ∀ b : GF2 d, ρθ ((⟨0, b⟩, 1) : Part2aKernel d n) = 1
    · -- Case 1: ρθ is trivial on [Q, Q] ≤ {((0, b), 1)}, so ρθ is 1-dimensional and takes values in {±1}!
      have hcomm_triv : ∀ g₁ g₂ : Part2aKernel d n, ρθ g₁ * ρθ g₂ = ρθ g₂ * ρθ g₁ := by
        intro g₁ g₂
        have hcomm_mem : ∃ b : GF2 d, g₁ * g₂ * g₁⁻¹ * g₂⁻¹ = (⟨0, b⟩, 1) := by
          rcases g₁ with ⟨⟨a₁, b₁⟩, v₁⟩
          rcases g₂ with ⟨⟨a₂, b₂⟩, v₂⟩
          refine ⟨(b₁ + b₂ + a₁ * a₂ ^ 2) + (b₁ + a₁ ^ 3) + (a₁ + a₂) * a₁ ^ 2 +
            (b₂ + a₂ ^ 3) + ((a₁ + a₂) + a₁) * a₂ ^ 2, ?_⟩
          refine Prod.ext ?_ ?_
          · ext
            · change (a₁ + a₂) + a₁ + a₂ = 0
              calc (a₁ + a₂) + a₁ + a₂ = (a₁ + a₁) + (a₂ + a₂) := by ring
                _ = 0 := by rw [gf2_add_self, gf2_add_self, add_zero]
            · rfl
          · apply Multiplicative.toAdd.injective
            ext i
            change Multiplicative.toAdd v₁ i + Multiplicative.toAdd v₂ i +
              (-Multiplicative.toAdd v₁ i) + (-Multiplicative.toAdd v₂ i) = 0
            ring
        obtain ⟨b, hb⟩ := hcomm_mem
        have h1 : ρθ (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = 1 := by rw [hb]; exact hZA b
        calc ρθ g₁ * ρθ g₂ = ρθ (g₁ * g₂) := (map_mul ρθ g₁ g₂).symm
          _ = ρθ ((g₁ * g₂ * g₁⁻¹ * g₂⁻¹) * (g₂ * g₁)) := by congr 1; group
          _ = ρθ (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) * ρθ (g₂ * g₁) := map_mul ρθ _ _
          _ = ρθ g₂ * ρθ g₁ := by rw [h1, one_mul, map_mul]
      -- By Schur's lemma, every ρθ g is a scalar, so k = 1!
      have hsc_all : ∀ g : Part2aKernel d n,
          ∃ c : ℂ, ρθ g = c • (1 : Module.End ℂ (Fin k → ℂ)) := by
        intro g
        let f : Representation.IntertwiningMap ρθ ρθ :=
          { toLinearMap := ρθ g
            isIntertwining' := fun y => by
              apply LinearMap.ext; intro v
              change (ρθ g * ρθ y) v = (ρθ y * ρθ g) v
              rw [hcomm_triv] }
        obtain ⟨c, hc⟩ :=
          (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
            (ρ := ρθ)).2 f
        refine ⟨c, ?_⟩
        apply LinearMap.ext; intro v
        have h1 := congr_arg (fun m : Representation.IntertwiningMap ρθ ρθ => m v) hc
        simpa [f, Algebra.algebraMap_eq_smul_one] using h1.symm
      have hk1 : k = 1 := by
        -- Any 1D subspace of Fin k → ℂ is a subrepresentation!
        let e0 : Fin k → ℂ := Pi.single ⟨0, hkpos⟩ 1
        have he0 : e0 ≠ 0 := by
          intro h0
          have := congr_fun h0 ⟨0, hkpos⟩
          simp [e0] at this
        let W : Subrepresentation ρθ :=
          { toSubmodule := Submodule.span ℂ {e0}
            apply_mem_toSubmodule := fun g v hv => by
              obtain ⟨c, hc⟩ := hsc_all g
              rw [hc]
              exact Submodule.smul_mem _ c hv }
        have hW_ne : W ≠ ⊥ := by
          intro hb
          have : e0 ∈ (⊥ : Subrepresentation ρθ) := hb ▸ Submodule.subset_span (Set.mem_singleton e0)
          exact he0 this
        have hW_top : W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top W).resolve_left hW_ne
        have hfin1 : Module.finrank ℂ W.toSubmodule = 1 := finrank_span_singleton he0
        have hfin_top : Module.finrank ℂ W.toSubmodule = k := by
          rw [show W.toSubmodule = ⊤ from congr_arg Subrepresentation.toSubmodule hW_top,
            finrank_top, Module.finrank_fin_fun]
        omega
      have hθ1 : ρθ.character 1 = 1 := by
        rw [ρθ.char_one, Module.finrank_fin_fun, hk1, Nat.cast_one]
      have hmul := (isIrrChar_linear_mul ⟨k, ρθ, hρθ_irr, rfl⟩ hθ1).1
      -- Every g ∈ Q has g^2 ∈ Z(A(d, τ)), so θ(g)^2 = θ(g^2) = 1, hence θ(g) = ±1!
      have hθ_pm : ∀ g : Part2aKernel d n, ρθ.character g = 1 ∨ ρθ.character g = -1 := by
        intro g
        have hg2 : ∃ b : GF2 d, g * g = (⟨0, b⟩, 1) := by
          rcases g with ⟨⟨a, b⟩, v⟩
          refine ⟨a ^ 3, ?_⟩
          refine Prod.ext ?_ ?_
          · ext
            · change a + a = 0; exact gf2_add_self a
            · change b + b + a * a ^ 2 = a ^ 3
              rw [gf2_add_self b, zero_add]; ring
          · apply Multiplicative.toAdd.injective
            ext i
            change Multiplicative.toAdd v i + Multiplicative.toAdd v i = 0
            exact gf2_add_self _
        obtain ⟨b, hb⟩ := hg2
        have hsq : ρθ.character g * ρθ.character g = 1 := by
          rw [← hmul, hb]
          change LinearMap.trace ℂ _ (ρθ (⟨0, b⟩, 1)) = 1
          rw [hZA b]
          simpa [Representation.character] using hθ1
        have : (ρθ.character g - 1) * (ρθ.character g + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp this with h1 | hm1
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left hm1)
      rw [hsum_O x]
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_
      refine sum_pm_one_odd_ne_zero O hO_odd (fun ψ => ψ x) fun ψ hψ => ?_
      rcases (hO_mem ψ).mp hψ with ⟨u, rfl⟩
      exact hθ_pm (part2aAction d n u x)
    · -- Case 2: ρθ is NONTRIVIAL on Z(A(d, τ)) = {((0, b), 1)}!
      push Not at hZA
      obtain ⟨b₀, hb₀⟩ := hZA
      -- Define additive homomorphism f : GF2 d →+ ZMod 2 via ρθ ((0, b), 1) = (-1)^{f b} • 1.
      have hZA_sc : ∀ b : GF2 d,
          ρθ ((⟨0, b⟩, 1) : Part2aKernel d n) = 1 ∨
          ρθ ((⟨0, b⟩, 1) : Part2aKernel d n) = (-1 : ℂ) • (1 : Module.End ℂ (Fin k → ℂ)) := by
        intro b
        obtain ⟨c, hc, hpm⟩ := hcent_scalar (⟨0, b⟩, 1) rfl
        rcases hpm with rfl | rfl
        · left; simpa using hc
        · right; exact hc
      have h1_ne_neg1 : (1 : Module.End ℂ (Fin k → ℂ)) ≠ (-1 : ℂ) • (1 : Module.End ℂ (Fin k → ℂ)) := by
        intro heq
        have hv := congr_arg (fun l : Module.End ℂ (Fin k → ℂ) => l (Pi.single ⟨0, hkpos⟩ 1) ⟨0, hkpos⟩) heq
        simp at hv
        norm_num at hv
      let f : GF2 d →+ ZMod 2 :=
        { toFun := fun b => if ρθ ((⟨0, b⟩, 1) : Part2aKernel d n) = 1 then 0 else 1
          map_zero' := by
            change (if ρθ 1 = 1 then (0 : ZMod 2) else 1) = 0
            simp
          map_add' := fun b₁ b₂ => by
            have hmul_b : ((⟨0, b₁ + b₂⟩, 1) : Part2aKernel d n) =
                ((⟨0, b₁⟩, 1) : Part2aKernel d n) * ((⟨0, b₂⟩, 1) : Part2aKernel d n) := by
              refine Prod.ext ?_ (by simp)
              ext
              · change (0 : GF2 d) = 0 + 0; simp
              · change b₁ + b₂ = b₁ + b₂ + 0 * 0 ^ 2; ring
            rw [hmul_b, map_mul]
            have hneg2 : ((-1 : ℂ) • (1 : Module.End ℂ (Fin k → ℂ))) *
                ((-1 : ℂ) • (1 : Module.End ℂ (Fin k → ℂ))) = 1 := by
              apply LinearMap.ext; intro v; simp
            rcases hZA_sc b₁ with h1 | h1 <;> rcases hZA_sc b₂ with h2 | h2
            · rw [h1, h2, mul_one]; simp
            · rw [h1, h2, one_mul]; simp [h1_ne_neg1.symm]
            · rw [h1, h2, mul_one]; simp [h1_ne_neg1.symm]
            · rw [h1, h2, hneg2]
              simp only [↓reduceIte, h1_ne_neg1.symm]
              decide }
      obtain ⟨u₀, hu₀_spec, hu₀_uniq⟩ := gf2_dual_trace hd0 f
      have hu₀_ne : u₀ ≠ 0 := by
        intro hu0
        have hf0 : f b₀ = 0 := by rw [hu₀_spec b₀, hu0, zero_mul, map_zero]
        have hf1 : f b₀ = 1 := by simp [f, hb₀]
        rw [hf1] at hf0
        exact one_ne_zero hf0
      -- Show O has full size 2^d - 1 (hence e = 1) because u ↦ u^3 acts faithfully on u₀!
      have hfree_O : ∀ u : (GF2 d)ˣ, u ≠ 1 →
          (fun q : Part2aKernel d n => ρθ.character (part2aAction d n u q)) ≠ ρθ.character := by
        intro u hu heq
        have hfb : ∀ b : GF2 d, f ((u : GF2 d) ^ 3 * b) = f b := by
          intro b
          have hev := congr_fun heq (⟨0, b⟩, 1)
          have hact : part2aAction d n u (⟨0, b⟩, 1) = (⟨0, (u : GF2 d) ^ 3 * b⟩, 1) := by
            refine Prod.ext ?_ ?_
            · ext
              · change (u : GF2 d) * 0 = 0; simp
              · rfl
            · apply Multiplicative.toAdd.injective
              ext i
              change (u : GF2 d) * 0 = 0; simp
          rw [hact] at hev
          dsimp only [f]
          rcases hZA_sc ((u : GF2 d) ^ 3 * b) with h1 | h1 <;>
          rcases hZA_sc b with h2 | h2
          · simp [h1, h2]
          · exfalso
            have hc1 : ρθ.character (⟨0, (u : GF2 d) ^ 3 * b⟩, 1) = ρθ.character 1 := by
              simp [Representation.character, h1]
            have hc2 : ρθ.character (⟨0, b⟩, 1) = -ρθ.character 1 := by
              simp [Representation.character, h2]
            rw [hc1, hc2] at hev
            have : (2 : ℂ) * ρθ.character 1 = 0 := by linear_combination hev
            exact hθ1_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
          · exfalso
            have hc1 : ρθ.character (⟨0, (u : GF2 d) ^ 3 * b⟩, 1) = -ρθ.character 1 := by
              simp [Representation.character, h1]
            have hc2 : ρθ.character (⟨0, b⟩, 1) = ρθ.character 1 := by
              simp [Representation.character, h2]
            rw [hc1, hc2] at hev
            have : (2 : ℂ) * ρθ.character 1 = 0 := by linear_combination -hev
            exact hθ1_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
          · simp [h1, h2, h1_ne_neg1.symm]
        have hu3_eq : u₀ * (u : GF2 d) ^ 3 = u₀ := by
          have h1 : ∀ b : GF2 d, f b = gf2TraceZ2 d hd0 (u₀ * (u : GF2 d) ^ 3 * b) := fun b => by
            rw [← hfb b, hu₀_spec, mul_assoc]
          exact hu₀_uniq (u₀ * (u : GF2 d) ^ 3) h1
        have hu3_1 : u ^ 3 = 1 := by
          apply Units.ext
          have : u₀ * ((u : GF2 d) ^ 3 - 1) = 0 := by linear_combination hu3_eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hu₀_ne)
        exact hu ((gf2_cube_eq_one_iff hd0 hodd u).mp hu3_1)
      have hO_eq_image : O = Finset.univ.image (fun u : (GF2 d)ˣ =>
          fun q : Part2aKernel d n => ρθ.character (part2aAction d n u q)) := by
        ext ψ
        rw [hO_mem, Finset.mem_image]
        simp [eq_comm]
      have hO_inj : Set.InjOn (fun u : (GF2 d)ˣ =>
          fun q : Part2aKernel d n => ρθ.character (part2aAction d n u q))
          (↑(Finset.univ : Finset (GF2 d)ˣ) : Set (GF2 d)ˣ) := by
        intro u₁ _ u₂ _ heq
        by_contra hne
        have hne' : u₁ * u₂⁻¹ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
        apply hfree_O (u₁ * u₂⁻¹) hne'
        ext q
        have h1 : part2aAction d n (u₁ * u₂⁻¹) q = part2aAction d n u₁ (part2aAction d n u₂⁻¹ q) := by
          rw [map_mul, MulAut.mul_apply]
        have h2 : part2aAction d n u₂ (part2aAction d n u₂⁻¹ q) = q := by
          rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
        change ρθ.character (part2aAction d n (u₁ * u₂⁻¹) q) = ρθ.character q
        calc ρθ.character (part2aAction d n (u₁ * u₂⁻¹) q)
            = ρθ.character (part2aAction d n u₁ (part2aAction d n u₂⁻¹ q)) := by rw [h1]
          _ = ρθ.character (part2aAction d n u₂ (part2aAction d n u₂⁻¹ q)) :=
              congr_fun heq (part2aAction d n u₂⁻¹ q)
          _ = ρθ.character q := by rw [h2]
      have hO_card : O.card = 2 ^ d - 1 := by
        rw [hO_eq_image, Finset.card_image_of_injOn hO_inj, Finset.card_univ,
          ← Nat.card_eq_fintype_card, gf2_units_card hd0]
      have he1 : e = 1 := by
        rw [hO_card] at hO_frob
        have hpos : 0 < 2 ^ d - 1 := by
          have : 8 ≤ 2 ^ d := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hd)
          omega
        have hesq : e ^ 2 = 1 := Nat.eq_of_mul_eq_mul_right hpos (by omega)
        nlinarith
      have hchi_sum : ∀ y : Part2aKernel d n,
          χ (SemidirectProduct.inl y) =
            ∑ u : (GF2 d)ˣ, ρθ.character (part2aAction d n u y) := by
        intro y
        rw [hsum_O y, he1, Nat.cast_one, one_mul, hO_eq_image,
          Finset.sum_image (fun u₁ hu₁ u₂ hu₂ h => hO_inj hu₁ hu₂ h)]
      -- Now split on x = ((a, b), v): a = 0 vs a ≠ 0!
      rcases x with ⟨⟨a, b⟩, v⟩
      rw [hchi_sum]
      by_cases ha0 : a = 0
      · -- Subcase 2a: x = ((0, b), v) ∈ Z(Q)!
        subst ha0
        have hterm_pm : ∀ u : (GF2 d)ˣ, ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
            ρθ.character (part2aAction d n u (⟨0, b⟩, v)) = s * ρθ.character 1 := by
          intro u
          have hz : (part2aAction d n u (⟨0, b⟩, v)).1.fst = 0 := by
            change (u : GF2 d) * 0 = 0; simp
          rcases hcent_char _ hz with h1 | hm1
          · exact ⟨1, Or.inl rfl, by simpa using h1⟩
          · exact ⟨-1, Or.inr rfl, by simpa using hm1⟩
        choose s hs_pm hs_eq using hterm_pm
        simp_rw [hs_eq, ← Finset.sum_mul]
        refine mul_ne_zero ?_ hθ1_ne
        refine sum_pm_one_odd_ne_zero Finset.univ ?_ s (fun u _ => hs_pm u)
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, gf2_units_card hd0]
        exact h2d_odd
      · -- Subcase 2b: a ≠ 0! Find unique a_u with u₀ * a_u^3 = 1.
        obtain ⟨a_u, ha_u_cube⟩ := (gf2_cube_bijective hd0 hodd).2 u₀⁻¹
        dsimp only at ha_u_cube
        have ha_u_eq : u₀ * a_u ^ 3 = 1 := by
          rw [ha_u_cube, mul_inv_cancel₀ hu₀_ne]
        have ha_u_ne : a_u ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by norm_num), mul_zero] at ha_u_eq
          exact zero_ne_one ha_u_eq
        -- Key commutator identity: f(a₁ a₂² + a₁² a₂) = Tr((u₀ a₁ + u₀² a₁⁴) a₂²)!
        have hf_comm : ∀ a₁ a₂ : GF2 d,
            f (a₁ * a₂ ^ 2 + a₁ ^ 2 * a₂) =
              gf2TraceZ2 d hd0 ((u₀ * a₁ + u₀ ^ 2 * a₁ ^ 4) * a₂ ^ 2) := by
          intro a₁ a₂
          rw [hu₀_spec, mul_add, map_add]
          have h2 : gf2TraceZ2 d hd0 (u₀ * (a₁ ^ 2 * a₂)) =
              gf2TraceZ2 d hd0 (u₀ ^ 2 * a₁ ^ 4 * a₂ ^ 2) := by
            rw [← gf2TraceZ2_sq hd0]
            congr 1; ring
          rw [h2, ← map_add]
          congr 1; ring
        -- Vanishing of ρθ.character on any ((a₁, b₁), v₁) with a₁ ≠ 0 and a₁ ≠ a_u!
        have hvan_off : ∀ (a₁ b₁ : GF2 d) (v₁ : Multiplicative (Fin n → GF2 d)),
            a₁ ≠ 0 → a₁ ≠ a_u → ρθ.character (⟨a₁, b₁⟩, v₁) = 0 := by
          intro a₁ b₁ v₁ ha1_0 ha1_u
          have hc_ne : u₀ * a₁ + u₀ ^ 2 * a₁ ^ 4 ≠ 0 := by
            intro h0
            have hfac : u₀ * a₁ * (1 + u₀ * a₁ ^ 3) = 0 := by linear_combination h0
            rcases mul_eq_zero.mp hfac with hua | h1u
            · rcases mul_eq_zero.mp hua with hu0' | ha1'
              · exact hu₀_ne hu0'
              · exact ha1_0 ha1'
            · have hcube : u₀ * a₁ ^ 3 = 1 := by
                have := eq_neg_of_add_eq_zero_right h1u
                rwa [gf2_neg_eq] at this
              have ha1_cube : a₁ ^ 3 = u₀⁻¹ := by
                calc a₁ ^ 3 = u₀⁻¹ * (u₀ * a₁ ^ 3) := by
                      rw [← mul_assoc, inv_mul_cancel₀ hu₀_ne, one_mul]
                  _ = u₀⁻¹ := by rw [hcube, mul_one]
              exact ha1_u ((gf2_cube_bijective hd0 hodd).1 (ha1_cube.trans ha_u_cube.symm))
          obtain ⟨x₀, hx₀⟩ := exists_gf2Trace_ne_zero hd0
          obtain ⟨a₂, ha₂⟩ := gf2_sq_surjective ((u₀ * a₁ + u₀ ^ 2 * a₁ ^ 4)⁻¹ * x₀)
          dsimp only at ha₂
          have hf_ne : f (a₁ * a₂ ^ 2 + a₁ ^ 2 * a₂) ≠ 0 := by
            rw [hf_comm, ha₂, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
            simp [gf2TraceZ2, hx₀]
          have hρz_neg : ρθ ((⟨0, a₁ * a₂ ^ 2 + a₁ ^ 2 * a₂⟩, 1) : Part2aKernel d n) =
              (-1 : ℂ) • (1 : Module.End ℂ (Fin k → ℂ)) := by
            rcases hZA_sc (a₁ * a₂ ^ 2 + a₁ ^ 2 * a₂) with h1 | hneg
            · exfalso; apply hf_ne; simp [f, h1]
            · exact hneg
          have hconj : ((⟨a₂, 0⟩, 1) : Part2aKernel d n) * (⟨a₁, b₁⟩, v₁) *
              ((⟨a₂, 0⟩, 1) : Part2aKernel d n)⁻¹ =
              (⟨a₁, b₁⟩, v₁) * (⟨0, a₁ * a₂ ^ 2 + a₁ ^ 2 * a₂⟩, 1) := by
            refine Prod.ext ?_ (by simp)
            ext
            · change (a₂ + a₁) + a₂ = a₁ + 0
              calc (a₂ + a₁) + a₂ = a₁ + (a₂ + a₂) := by ring
                _ = a₁ + 0 := by rw [gf2_add_self]
            · change (0 + b₁ + a₂ * a₁ ^ 2) + (0 + a₂ ^ 3) + (a₂ + a₁) * a₂ ^ 2 =
                b₁ + (a₁ * a₂ ^ 2 + a₁ ^ 2 * a₂) + a₁ * 0 ^ 2
              have ha23 : a₂ ^ 3 + a₂ ^ 3 = 0 := gf2_add_self (a₂ ^ 3)
              calc (0 + b₁ + a₂ * a₁ ^ 2) + (0 + a₂ ^ 3) + (a₂ + a₁) * a₂ ^ 2
                  = b₁ + (a₁ * a₂ ^ 2 + a₁ ^ 2 * a₂) + (a₂ ^ 3 + a₂ ^ 3) := by ring
                _ = b₁ + (a₁ * a₂ ^ 2 + a₁ ^ 2 * a₂) + a₁ * 0 ^ 2 := by rw [ha23]; ring
          exact char_eq_zero_of_conj_mul_scalar ρθ hconj hρz_neg (by norm_num)
        -- Non-vanishing of ρθ.character on ((a_u, b'), v') via Schur's lemma on g₀ = ((a_u, 0), 1)!
        have hnonvan_au : ∀ (b₁ : GF2 d) (v₁ : Multiplicative (Fin n → GF2 d)),
            ρθ.character (⟨a_u, b₁⟩, v₁) ≠ 0 := by
          intro b₁ v₁
          let g₀ : Part2aKernel d n := (⟨a_u, 0⟩, 1)
          have hcomm_g₀ : ∀ y : Part2aKernel d n, ρθ g₀ * ρθ y = ρθ y * ρθ g₀ := by
            rintro ⟨⟨a₂, b₂⟩, v₂⟩
            have hconj : g₀ * (⟨a₂, b₂⟩, v₂) * g₀⁻¹ * (⟨a₂, b₂⟩, v₂)⁻¹ =
                (⟨0, a_u * a₂ ^ 2 + a_u ^ 2 * a₂⟩, 1) := by
              refine Prod.ext ?_ ?_
              · ext
                · change ((a_u + a₂) + a_u) + a₂ = 0
                  calc ((a_u + a₂) + a_u) + a₂ = (a_u + a_u) + (a₂ + a₂) := by ring
                    _ = 0 := by rw [gf2_add_self, gf2_add_self, add_zero]
                · change ((0 + b₂ + a_u * a₂ ^ 2) + (0 + a_u ^ 3) + (a_u + a₂) * a_u ^ 2) +
                    (b₂ + a₂ ^ 3) + ((a_u + a₂) + a_u) * a₂ ^ 2 = a_u * a₂ ^ 2 + a_u ^ 2 * a₂
                  have hb2 : b₂ + b₂ = 0 := gf2_add_self b₂
                  have hau3 : a_u ^ 3 + a_u ^ 3 = 0 := gf2_add_self (a_u ^ 3)
                  have ha23 : a₂ ^ 3 + a₂ ^ 3 = 0 := gf2_add_self (a₂ ^ 3)
                  have hau2 : a_u * a₂ ^ 2 + a_u * a₂ ^ 2 = 0 := gf2_add_self _
                  calc ((0 + b₂ + a_u * a₂ ^ 2) + (0 + a_u ^ 3) + (a_u + a₂) * a_u ^ 2) +
                      (b₂ + a₂ ^ 3) + ((a_u + a₂) + a_u) * a₂ ^ 2
                      = (b₂ + b₂) + (a_u ^ 3 + a_u ^ 3) + (a₂ ^ 3 + a₂ ^ 3) +
                        (a_u * a₂ ^ 2 + a_u * a₂ ^ 2) + (a_u * a₂ ^ 2 + a_u ^ 2 * a₂) := by ring
                    _ = a_u * a₂ ^ 2 + a_u ^ 2 * a₂ := by rw [hb2, hau3, ha23, hau2]; ring
              · apply Multiplicative.toAdd.injective
                ext i
                change 0 + Multiplicative.toAdd v₂ i + (-0) + (-Multiplicative.toAdd v₂ i) = 0
                ring
            have hf0 : f (a_u * a₂ ^ 2 + a_u ^ 2 * a₂) = 0 := by
              rw [hf_comm]
              have hcoef : u₀ * a_u + u₀ ^ 2 * a_u ^ 4 = 0 := by
                calc u₀ * a_u + u₀ ^ 2 * a_u ^ 4
                    = u₀ * a_u + (u₀ * a_u) * (u₀ * a_u ^ 3) := by ring
                  _ = u₀ * a_u + u₀ * a_u := by rw [ha_u_eq, mul_one]
                  _ = 0 := gf2_add_self _
              rw [hcoef, zero_mul, map_zero]
            have hρ1 : ρθ (⟨0, a_u * a₂ ^ 2 + a_u ^ 2 * a₂⟩, 1) = 1 := by
              rcases hZA_sc (a_u * a₂ ^ 2 + a_u ^ 2 * a₂) with h1 | hneg
              · exact h1
              · exfalso
                have : f (a_u * a₂ ^ 2 + a_u ^ 2 * a₂) = 1 := by simp [f, hneg, h1_ne_neg1.symm]
                rw [hf0] at this
                exact zero_ne_one this
            have h1 : ρθ (g₀ * (⟨a₂, b₂⟩, v₂) * g₀⁻¹ * (⟨a₂, b₂⟩, v₂)⁻¹) = 1 := by
              rw [hconj]; exact hρ1
            calc ρθ g₀ * ρθ (⟨a₂, b₂⟩, v₂)
                = ρθ (g₀ * (⟨a₂, b₂⟩, v₂)) := (map_mul ρθ _ _).symm
              _ = ρθ ((g₀ * (⟨a₂, b₂⟩, v₂) * g₀⁻¹ * (⟨a₂, b₂⟩, v₂)⁻¹) *
                    ((⟨a₂, b₂⟩, v₂) * g₀)) := by congr 1; group
              _ = ρθ (g₀ * (⟨a₂, b₂⟩, v₂) * g₀⁻¹ * (⟨a₂, b₂⟩, v₂)⁻¹) *
                    ρθ ((⟨a₂, b₂⟩, v₂) * g₀) := map_mul ρθ _ _
              _ = ρθ (⟨a₂, b₂⟩, v₂) * ρθ g₀ := by rw [h1, one_mul, map_mul]
          let int_g₀ : Representation.IntertwiningMap ρθ ρθ :=
            { toLinearMap := ρθ g₀
              isIntertwining' := fun y => by
                apply LinearMap.ext; intro w
                change (ρθ g₀ * ρθ y) w = (ρθ y * ρθ g₀) w
                rw [hcomm_g₀ y] }
          obtain ⟨c₀, hc₀⟩ :=
            (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
              (ρ := ρθ)).2 int_g₀
          have hρg₀ : ρθ g₀ = c₀ • (1 : Module.End ℂ (Fin k → ℂ)) := by
            apply LinearMap.ext; intro w
            have h1 := congr_arg (fun m : Representation.IntertwiningMap ρθ ρθ => m w) hc₀
            simpa [int_g₀, Algebra.algebraMap_eq_smul_one] using h1.symm
          have hc₀_ne : c₀ ≠ 0 := by
            intro h0
            have hzero : ρθ g₀ = 0 := by rw [hρg₀, h0, zero_smul]
            have h1 : (1 : Module.End ℂ (Fin k → ℂ)) = 0 := by
              calc (1 : Module.End ℂ (Fin k → ℂ)) = ρθ (g₀ * g₀⁻¹) := by rw [mul_inv_cancel, map_one]
                _ = ρθ g₀ * ρθ g₀⁻¹ := map_mul ρθ g₀ g₀⁻¹
                _ = 0 := by rw [hzero, zero_mul]
            have hv := congr_arg (fun l : Module.End ℂ (Fin k → ℂ) => l (Pi.single ⟨0, hkpos⟩ 1) ⟨0, hkpos⟩) h1
            simp at hv
          obtain ⟨c₁, hρz₁, hc₁_pm⟩ := hcent_scalar (⟨0, b₁⟩, v₁) rfl
          have hc₁_ne : c₁ ≠ 0 := by rcases hc₁_pm with rfl | rfl <;> norm_num
          have hfact : ((⟨a_u, b₁⟩, v₁) : Part2aKernel d n) = g₀ * (⟨0, b₁⟩, v₁) := by
            refine Prod.ext ?_ (by simp [g₀])
            ext
            · change a_u = a_u + 0; simp
            · change b₁ = 0 + b₁ + a_u * 0 ^ 2; ring
          rw [hfact]
          have hchar_val : ρθ.character (g₀ * (⟨0, b₁⟩, v₁)) = (c₀ * c₁) * ρθ.character 1 := by
            simp only [Representation.character, map_mul, map_one, hρg₀, hρz₁, smul_mul_smul_comm,
              mul_one, map_smul, smul_eq_mul]
          rw [hchar_val]
          exact mul_ne_zero (mul_ne_zero hc₀_ne hc₁_ne) hθ1_ne
        -- Only the unique u_* = a_u * a⁻¹ survives in the sum!
        let u_star : (GF2 d)ˣ := Units.mk0 (a_u * a⁻¹) (mul_ne_zero ha_u_ne (inv_ne_zero ha0))
        rw [Finset.sum_eq_single u_star]
        · have hf1 : (u_star : GF2 d) * a = a_u := by
            change (a_u * a⁻¹) * a = a_u
            rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one]
          change ρθ.character (⟨(u_star : GF2 d) * a, _⟩, _) ≠ 0
          rw [hf1]
          exact hnonvan_au _ _
        · intro u _ hne
          have hne_au : (u : GF2 d) * a ≠ a_u := by
            intro heq
            apply hne
            apply Units.ext
            change (u : GF2 d) = a_u * a⁻¹
            rw [← heq, mul_assoc, mul_inv_cancel₀ ha0, mul_one]
          exact hvan_off ((u : GF2 d) * a) _ _ (mul_ne_zero u.ne_zero ha0) hne_au
        · intro h; exact absurd (Finset.mem_univ u_star) h

/-! ### Part 4: Main Theorems (Claims `C23`, `C02`, `C03`) -/

/-- Claim `C23` (Section 6): every nonlinear irreducible character of `G_n^{(d)}`
vanishes on precisely `2^d - 2` conjugacy classes. -/
theorem sec_6_anz_part2a_proved (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) (n : ℕ)
    (χ : Part2aGroup d n → ℂ) (hirr : IsIrrChar χ) (hnonlin : χ 1 ≠ 1) :
    charZeroClassCount χ = 2 ^ d - 2 := by
  have hd0 : d ≠ 0 := by omega
  rcases clifford_semidirectProduct (part2aAction d n) hirr with ⟨h1, _⟩ | ⟨_, hvan, _⟩
  · exact absurd h1 hnonlin
  · have hfrob := part2aAction_fpf hd hodd n
    have hcnt := frobenius_charZeroClassCount_eq (part2aAction d n) hfrob
      (part2a_nonlinear_char_ne_zero_on_kernel d hd hodd n χ hirr hnonlin)
      (fun g hg => hvan g.right (hfrob g.right hg) g.left)
    rw [hcnt, gf2_units_card hd0]
    omega

/-- Existence of a nonlinear irreducible character of `G_n^{(d)}` (induced from `gf2TraceZ2`). -/
private lemma exists_part2a_nonlinear_char (d : ℕ) (hd : 3 ≤ d) (n : ℕ) :
    ∃ χ : Part2aGroup d n → ℂ, IsIrrChar χ ∧ χ 1 ≠ 1 := by
  have hd0 : d ≠ 0 := by omega
  have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := fun t => by
    fin_cases t
    · exact Or.inl rfl
    · exact Or.inr rfl
  let lam : Part2aKernel d n →* ℂˣ :=
    { toFun := fun p => if gf2TraceZ2 d hd0 p.1.fst = 0 then 1 else -1
      map_one' := by
        change (if gf2TraceZ2 d hd0 0 = 0 then (1 : ℂˣ) else -1) = 1
        simp
      map_mul' := fun ⟨⟨a₁, _⟩, _⟩ ⟨⟨a₂, _⟩, _⟩ => by
        change (if gf2TraceZ2 d hd0 (a₁ + a₂) = 0 then (1 : ℂˣ) else -1) =
          (if gf2TraceZ2 d hd0 a₁ = 0 then 1 else -1) *
          (if gf2TraceZ2 d hd0 a₂ = 0 then 1 else -1)
        rw [map_add]
        rcases hz2 (gf2TraceZ2 d hd0 a₁) with h₁ | h₁ <;>
        rcases hz2 (gf2TraceZ2 d hd0 a₂) with h₂ | h₂
        · rw [h₁, h₂]; simp
        · rw [h₁, h₂]; simp
        · rw [h₁, h₂]; simp
        · rw [h₁, h₂]
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          rw [h11]; simp }
  have hfree : ∀ u : (GF2 d)ˣ, u ≠ 1 →
      ∃ q : Part2aKernel d n, lam (part2aAction d n u q) ≠ lam q := by
    intro u hu
    have hu1 : (u : GF2 d) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hu (Units.ext h))
    obtain ⟨x₀, hx₀⟩ := exists_gf2Trace_ne_zero hd0
    refine ⟨(⟨((u : GF2 d) - 1)⁻¹ * x₀, 0⟩, 1), ?_⟩
    intro heq
    have hdiff : gf2TraceZ2 d hd0 ((u : GF2 d) * (((u : GF2 d) - 1)⁻¹ * x₀)) =
        gf2TraceZ2 d hd0 (((u : GF2 d) - 1)⁻¹ * x₀) := by
      change (if gf2TraceZ2 d hd0 ((u : GF2 d) * (((u : GF2 d) - 1)⁻¹ * x₀)) = 0 then (1 : ℂˣ) else -1) =
        (if gf2TraceZ2 d hd0 (((u : GF2 d) - 1)⁻¹ * x₀) = 0 then 1 else -1) at heq
      rcases hz2 (gf2TraceZ2 d hd0 ((u : GF2 d) * (((u : GF2 d) - 1)⁻¹ * x₀))) with h₁ | h₁ <;>
      rcases hz2 (gf2TraceZ2 d hd0 (((u : GF2 d) - 1)⁻¹ * x₀)) with h₂ | h₂
      · rw [h₁, h₂]
      · rw [h₁, h₂] at heq
        have h1m1 : (1 : ℂ) = -1 := by simpa using congr_arg Units.val heq
        norm_num at h1m1
      · rw [h₁, h₂] at heq
        have h1m1 : (-1 : ℂ) = 1 := by simpa using congr_arg Units.val heq
        norm_num at h1m1
      · rw [h₁, h₂]
    have hsub : gf2TraceZ2 d hd0 x₀ = 0 := by
      have hx : x₀ = (u : GF2 d) * (((u : GF2 d) - 1)⁻¹ * x₀) + (((u : GF2 d) - 1)⁻¹ * x₀) := by
        calc x₀ = ((u : GF2 d) - 1) * (((u : GF2 d) - 1)⁻¹ * x₀) := by
              rw [← mul_assoc, mul_inv_cancel₀ hu1, one_mul]
          _ = (u : GF2 d) * (((u : GF2 d) - 1)⁻¹ * x₀) - (((u : GF2 d) - 1)⁻¹ * x₀) := by ring
          _ = (u : GF2 d) * (((u : GF2 d) - 1)⁻¹ * x₀) + (((u : GF2 d) - 1)⁻¹ * x₀) :=
              gf2_sub_eq_add _ _
      rw [hx, map_add, hdiff]
      generalize gf2TraceZ2 d hd0 (((u : GF2 d) - 1)⁻¹ * x₀) = t
      fin_cases t <;> decide
    simp [gf2TraceZ2, hx₀] at hsub
  refine ⟨_, indLinear_isIrrChar (part2aAction d n) lam hfree, ?_⟩
  simp only [SemidirectProduct.one_right, ↓reduceIte, SemidirectProduct.one_left, map_one,
    Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card, gf2_units_card hd0]
  intro h1
  have hnat : 2 ^ d - 1 = 1 := Nat.cast_injective (R := ℂ) (by simpa using h1)
  have : 8 ≤ 2 ^ d := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hd)
  omega

/-- Claim `C02` (Theorem 1.2(a)): complete structural and character-zero characterization
of `G_n^{(d)} = (A(d, τ) × 𝔽_{2^d}^n) ⋊ C_{2^d - 1}` for all odd `d ≥ 3` and `n : ℕ`. -/
theorem thm_1_2a_disproof_part2_proved (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) (n : ℕ) :
    Group.IsSolvable (Part2aGroup d n) ∧
    (∀ u : (GF2 d)ˣ, u ≠ 1 → ∀ x : Part2aKernel d n, part2aAction d n u x = x → x = 1) ∧
    fittingSubgroup (Part2aGroup d n) = MonoidHom.range (SemidirectProduct.inl) ∧
    ¬ IsMulCommutative (fittingSubgroup (Part2aGroup d n)) ∧
    Nat.card (Part2aGroup d n) = (2 ^ d - 1) * 2 ^ ((n + 2) * d) ∧
    ((Subgroup.center (fittingSubgroup (Part2aGroup d n))).map
      (fittingSubgroup (Part2aGroup d n)).subtype).index = 2 ^ d * (2 ^ d - 1) ∧
    maxCharZeros (Part2aGroup d n) = 2 ^ d - 2 ∧
    derivedLength (fittingSubgroup (Part2aGroup d n)) = 2 ∧
    ∃ A : Subgroup (Part2aGroup d n),
      A.Normal ∧ A ≤ fittingSubgroup (Part2aGroup d n) ∧
      IsMulCommutative A ∧ A.index = 2 ^ d * (2 ^ d - 1) := by
  have hd0 : d ≠ 0 := by omega
  have hQ_pg : IsPGroup 2 (Part2aKernel d n) := part2aKernel_isPGroup hd0 n
  have hQ_nil : Group.IsNilpotent (Part2aKernel d n) := hQ_pg.isNilpotent
  have hQ_solv : Group.IsSolvable (Part2aKernel d n) := inferInstance
  have hsolv : Group.IsSolvable (Part2aGroup d n) := isSolvable_semidirectProduct (part2aAction d n)
  have hfpf := part2aAction_fpf hd hodd n
  have hcop : Nat.Coprime (Nat.card (GF2 d)ˣ) 2 := by
    rw [gf2_units_card hd0]
    have h2even : Even (2 ^ d) := ⟨2 ^ (d - 1), by rw [← two_mul, ← pow_succ']; congr 1; omega⟩
    have hodd' : Odd (2 ^ d - 1) := by
      rcases h2even with ⟨k, hk⟩
      have : 2 ≤ 2 ^ d := le_trans (by norm_num : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hd)
      exact ⟨k - 1, by omega⟩
    exact Nat.Coprime.symm (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
      (by rcases hodd' with ⟨k, hk⟩; omega))
  have hfaith : Function.Injective (part2aAction d n) := by
    intro u v huv
    have h := congr_arg (fun f : MulAut (Part2aKernel d n) => (f (⟨1, 0⟩, 1)).1.fst) huv
    change (u : GF2 d) * 1 = (v : GF2 d) * 1 at h
    rw [mul_one, mul_one] at h
    exact Units.ext h
  have hfit : fittingSubgroup (Part2aGroup d n) = MonoidHom.range SemidirectProduct.inl :=
    fittingSubgroup_semidirectProduct_eq_inl (part2aAction d n) hQ_pg hcop hfaith
  -- Group isomorphism eF : Part2aKernel d n ≃* fittingSubgroup (Part2aGroup d n).
  let eF : Part2aKernel d n ≃* fittingSubgroup (Part2aGroup d n) :=
    { toFun := fun q => ⟨SemidirectProduct.inl q, hfit.symm ▸ ⟨q, rfl⟩⟩
      invFun := fun x => x.1.left
      left_inv := fun _ => rfl
      right_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext
        rw [hfit] at hg
        rcases hg with ⟨q, hq⟩
        change SemidirectProduct.inl g.left = g
        rw [← hq]; rfl
      map_mul' := fun q₁ q₂ => by
        apply Subtype.ext
        exact map_mul SemidirectProduct.inl q₁ q₂ }
  have hnoncomm : ¬ IsMulCommutative (fittingSubgroup (Part2aGroup d n)) := by
    intro hcomm
    apply part2aKernel_noncomm hd n
    refine ⟨⟨fun x y => eF.injective ?_⟩⟩
    rw [map_mul, map_mul]
    exact IsMulCommutative.is_comm.comm (eF x) (eF y)
  have hcardG : Nat.card (Part2aGroup d n) = (2 ^ d - 1) * 2 ^ ((n + 2) * d) := by
    rw [Nat.card_congr (semidirectEquivProd (part2aAction d n)), Nat.card_prod,
      part2aKernel_card hd0 n, gf2_units_card hd0, mul_comm]
  -- Center cardinality and central index.
  let Zmap : Subgroup (Part2aGroup d n) :=
    (Subgroup.center (fittingSubgroup (Part2aGroup d n))).map
      (fittingSubgroup (Part2aGroup d n)).subtype
  have hcardZ : Nat.card Zmap = 2 ^ ((n + 1) * d) := by
    have hcard_map : Nat.card Zmap = Nat.card (Subgroup.center (fittingSubgroup (Part2aGroup d n))) :=
      Nat.card_congr (Equiv.ofBijective
        (fun z : Subgroup.center (fittingSubgroup (Part2aGroup d n)) =>
          (⟨(z.1 : Part2aGroup d n), ⟨z.1, z.2, rfl⟩⟩ : Zmap))
        ⟨fun z₁ z₂ h => Subtype.ext (Subtype.ext (by
            have hval : (z₁.1 : Part2aGroup d n) = (z₂.1 : Part2aGroup d n) :=
              congr_arg (Subtype.val : Zmap → Part2aGroup d n) h
            exact hval)),
         fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, rfl⟩⟩).symm
    have hcard_eF : Nat.card (Subgroup.center (fittingSubgroup (Part2aGroup d n))) =
        Nat.card (Subgroup.center (Part2aKernel d n)) := by
      let eZ : Subgroup.center (Part2aKernel d n) ≃
          Subgroup.center (fittingSubgroup (Part2aGroup d n)) :=
        { toFun := fun z => ⟨eF z.1, by
            rw [Subgroup.mem_center_iff]
            intro y
            have := congr_arg eF (Subgroup.mem_center_iff.mp z.2 (eF.symm y))
            simpa [map_mul] using this⟩
          invFun := fun z => ⟨eF.symm z.1, by
            rw [Subgroup.mem_center_iff]
            intro y
            have := congr_arg eF.symm (Subgroup.mem_center_iff.mp z.2 (eF y))
            simpa [map_mul] using this⟩
          left_inv := fun z => Subtype.ext (eF.symm_apply_apply z.1)
          right_inv := fun z => Subtype.ext (eF.apply_symm_apply z.1) }
      exact Nat.card_congr eZ.symm
    have hcard_ZQ : Nat.card (Subgroup.center (Part2aKernel d n)) = 2 ^ ((n + 1) * d) := by
      let eZQ : Subgroup.center (Part2aKernel d n) ≃ GF2 d × (Fin n → GF2 d) :=
        { toFun := fun z => (z.1.1.snd, Multiplicative.toAdd z.1.2)
          invFun := fun p => ⟨(⟨0, p.1⟩, Multiplicative.ofAdd p.2),
            (part2aKernel_mem_center_iff hd n _).mpr rfl⟩
          left_inv := fun ⟨⟨⟨a, b⟩, v⟩, hz⟩ => by
            apply Subtype.ext
            have ha0 : a = 0 := (part2aKernel_mem_center_iff hd n _).mp hz
            subst ha0
            refine Prod.ext rfl (by simp)
          right_inv := fun ⟨b, v⟩ => by simp }
      rw [Nat.card_congr eZQ, Nat.card_prod, gf2_card hd0,
        Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, gf2_fintype_card hd0,
        ← pow_mul, mul_comm d n, ← pow_add]
      congr 1; ring
    rw [hcard_map, hcard_eF, hcard_ZQ]
  have hZidx : Zmap.index = 2 ^ d * (2 ^ d - 1) := by
    apply index_eq_of_card_mul Zmap (2 ^ d * (2 ^ d - 1))
    rw [hcardZ, hcardG]
    have hpow : 2 ^ ((n + 1) * d) * 2 ^ d = 2 ^ ((n + 2) * d) := by
      rw [← pow_add]; congr 1; ring
    calc 2 ^ ((n + 1) * d) * (2 ^ d * (2 ^ d - 1))
        = (2 ^ ((n + 1) * d) * 2 ^ d) * (2 ^ d - 1) := by ring
      _ = (2 ^ d - 1) * 2 ^ ((n + 2) * d) := by rw [hpow, mul_comm]
  have hmaxz : maxCharZeros (Part2aGroup d n) = 2 ^ d - 2 := by
    rw [frobenius_maxCharZeros_eq (part2aAction d n) hfpf
      (part2a_nonlinear_char_ne_zero_on_kernel d hd hodd n)
      (exists_part2a_nonlinear_char d hd n), gf2_units_card hd0]
    omega
  have hdl : derivedLength (fittingSubgroup (Part2aGroup d n)) = 2 := by
    rw [← derivedLength_mulEquiv eF]
    exact part2aKernel_derivedLength hd n
  -- Normal abelian subgroup A = Zmap ≤ F(G).
  have hZ_norm : Zmap.Normal := by
    constructor
    rintro _ ⟨z, hz, rfl⟩ g
    have hgz : g * (z : Part2aGroup d n) * g⁻¹ ∈ fittingSubgroup (Part2aGroup d n) :=
      (fittingSubgroup_normal _).conj_mem z.1 z.2 g
    refine ⟨⟨g * z.1 * g⁻¹, hgz⟩, ?_, rfl⟩
    change (⟨g * z.1 * g⁻¹, hgz⟩ : fittingSubgroup (Part2aGroup d n)) ∈
      Subgroup.center (fittingSubgroup (Part2aGroup d n))
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    have hyc : g⁻¹ * y.1 * g ∈ fittingSubgroup (Part2aGroup d n) := by
      have := (fittingSubgroup_normal _).conj_mem y.1 y.2 g⁻¹
      simpa [inv_inv] using this
    have hcomm := congr_arg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨g⁻¹ * y.1 * g, hyc⟩)
    change (g⁻¹ * y.1 * g) * z.1 = z.1 * (g⁻¹ * y.1 * g) at hcomm
    change y.1 * (g * z.1 * g⁻¹) = (g * z.1 * g⁻¹) * y.1
    calc y.1 * (g * z.1 * g⁻¹)
        = g * ((g⁻¹ * y.1 * g) * z.1) * g⁻¹ := by group
      _ = g * (z.1 * (g⁻¹ * y.1 * g)) * g⁻¹ := by rw [hcomm]
      _ = (g * z.1 * g⁻¹) * y.1 := by group
  have hZ_le : Zmap ≤ fittingSubgroup (Part2aGroup d n) := by
    rintro _ ⟨z, _, rfl⟩; exact z.2
  have hZ_comm : IsMulCommutative Zmap := by
    refine ⟨⟨fun x₁ x₂ => ?_⟩⟩
    rcases x₁ with ⟨_, z₁, hz₁, rfl⟩
    rcases x₂ with ⟨_, z₂, _, rfl⟩
    apply Subtype.ext
    exact (congr_arg Subtype.val (Subgroup.mem_center_iff.mp hz₁ z₂)).symm
  exact ⟨hsolv, hfpf, hfit, hnoncomm, hcardG, hZidx, hmaxz, hdl,
    ⟨Zmap, hZ_norm, hZ_le, hZ_comm, hZidx⟩⟩

/-- Claim `C03` (Theorem 1.2(a) consequence): Moretó's (2021) Conjecture 3.2 Part II is false
even restricting to finite solvable groups with `m(G) = 6`. -/
theorem thm_1_2a_part2_false_proved :
    ¬ ∃ f : ℕ → ℕ, ∀ (G : Type) [Group G] [Finite G],
      Group.IsSolvable G → ¬ IsMulCommutative (fittingSubgroup G) →
      Nat.card G ≤ f (maxCharZeros G) := by
  rintro ⟨f, hf⟩
  let n := f 6
  have h := thm_1_2a_disproof_part2_proved 3 (le_refl 3) ⟨1, by norm_num⟩ n
  obtain ⟨hsolv, _, _, hnonab, hcard, _, hmaxz, _, _⟩ := h
  have hle := hf (Part2aGroup 3 n) hsolv hnonab
  rw [hcard, hmaxz] at hle
  have h6 : 2 ^ 3 - 2 = 6 := by norm_num
  have h7 : 2 ^ 3 - 1 = 7 := by norm_num
  rw [h6, h7] at hle
  have hlt : f 6 < 7 * 2 ^ ((n + 2) * 3) := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ ((n + 2) * 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ ((n + 2) * 3) ≤ 7 * 2 ^ ((n + 2) * 3) := Nat.le_mul_of_pos_left _ (by norm_num)
    omega
  omega

end MoretoZeros.Proofs
