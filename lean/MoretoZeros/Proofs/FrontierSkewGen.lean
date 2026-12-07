module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Defs.CharacterZeros
public import MoretoZeros.Defs.Families
public import MoretoZeros.Defs.ExternalInputs
public import MoretoZeros.Proofs.FrobeniusChars
public import MoretoZeros.Proofs.Part2aSuzuki
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section

/-!
# Theorem 1.3(b)(ii): Skew-Power-Series Frobenius Family Along Odd Primes `d ≥ 3`

Proves `thm_1_3bii_derived_length_proved` (`C08`, unconditional) and
`thm_1_3bii_max_zeros_proved` (`C09`, given `HanakiOkuyamaProp`):
- Prime Mersenne coprimality: for prime `d ≥ 3` and `1 ≤ k < d`, `gcd(2^k - 1, 2^d - 1) = 1`,
  so `u ↦ u^{2^k - 1}` is bijective on `(GF2 d)ˣ` and `skewAction d` is fixed-point-free.
- Exact congruence commutator calculus on `K_t = skewCongruenceSubgroup d t`:
  `[K_s, K_t] ≤ K_{s+t}`, leading commutator coefficient `x_s y_t^{2^s} + y_t x_s^{2^t}`,
  `[K_t, K_t] = K_{2t}`, `derivedSeries Q r = K_{2^r}`, `dl(Q) = Nat.clog 2 d`,
  `Z(Q) = K_{d-1}` of order `2^d`, and central index `(2^d - 1) · 2^{d(d-2)}`.
- Given `HanakiOkuyamaProp`, every nonprincipal `θ ∈ Irr(Q)` has trivial `(GF2 d)ˣ`-stabilizer
  (from its scalar restriction on `K_k / K_{k+1}`), and `∑ u, θ(u • g) ≠ 0` across all three
  regimes (`g ∈ K_{k+1}`, `g ∈ K_k \ K_{k+1}`, `g ∈ K_i \ K_{i+1}` with `1 ≤ i < k`), yielding
  exact `m(SkewFrobeniusGroup d) = 2^d - 2`.
-/

namespace MoretoZeros.Proofs

open MoretoZeros
open scoped commutatorElement

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Part 1: Prime Mersenne Coprimality and Fixed-Point-Free `skewAction` -/

lemma coprime_two_pow_sub_one_of_prime {d k : ℕ} (hd : d.Prime) (hk1 : 1 ≤ k) (hkd : k < d) :
    Nat.Coprime (2 ^ k - 1) (2 ^ d - 1) := by
  set m := Nat.gcd (2 ^ k - 1) (2 ^ d - 1)
  have hm_dvd_k : m ∣ 2 ^ k - 1 := Nat.gcd_dvd_left _ _
  have hm_dvd_d : m ∣ 2 ^ d - 1 := Nat.gcd_dvd_right _ _
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd_k (Nat.sub_pos_of_lt (by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    omega))
  have hm_odd : Odd m := by
    have hd_odd : Odd (2 ^ d - 1) := by
      have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      have heven : Even (2 ^ d : ℕ) := by
        obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne_zero
        rw [hd', pow_succ']
        exact even_two_mul (2 ^ d')
      obtain ⟨r, hr⟩ := heven
      refine ⟨r - 1, ?_⟩
      omega
    exact hd_odd.of_dvd_nat hm_dvd_d
  have hcop2 : Nat.Coprime 2 m := by
    obtain ⟨r, hr⟩ := hm_odd
    rw [hr]
    exact (Nat.coprime_two_left).mpr ⟨r, rfl⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime 2 hcop2
  have hu_pow : ∀ n : ℕ, 1 ≤ n → m ∣ 2 ^ n - 1 → u ^ n = 1 := by
    intro n hn hdvd
    apply Units.ext
    change ((2 : ZMod m) ^ n) = 1
    have h1 : ((2 ^ n - 1 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have h2n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have hcast : ((2 ^ n : ℕ) : ZMod m) = ((2 ^ n - 1 : ℕ) : ZMod m) + 1 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel h2n]
    rw [show (2 : ZMod m) ^ n = ((2 ^ n : ℕ) : ZMod m) by simp, hcast, h1, zero_add]
  have huk : u ^ k = 1 := hu_pow k hk1 hm_dvd_k
  have hud : u ^ d = 1 := hu_pow d (Nat.one_le_of_lt hd.one_lt) hm_dvd_d
  have hord_dvd_k : orderOf u ∣ k := orderOf_dvd_of_pow_eq_one huk
  have hord_dvd_d : orderOf u ∣ d := orderOf_dvd_of_pow_eq_one hud
  have hcop_kd : Nat.Coprime k d :=
    (hd.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hkd)).symm
  have hord_eq_one : orderOf u = 1 := by
    have hdvd1 : orderOf u ∣ Nat.gcd k d := Nat.dvd_gcd hord_dvd_k hord_dvd_d
    rw [hcop_kd.gcd_eq_one] at hdvd1
    exact Nat.dvd_one.mp hdvd1
  have hu1 : u = 1 := orderOf_eq_one_iff.mp hord_eq_one
  have h2eq1 : (2 : ZMod m) = 1 := congr_arg Units.val hu1
  have h1eq0 : (1 : ZMod m) = 0 := by linear_combination h2eq1
  have hm_dvd_1 : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h1eq0)
  exact Nat.dvd_one.mp hm_dvd_1

lemma gf2_pow_mersenne_bijective {d k : ℕ} (hd : d.Prime) (hk1 : 1 ≤ k) (hkd : k < d) :
    Function.Bijective (fun u : (GF2 d)ˣ => u ^ (2 ^ k - 1)) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hcop : Nat.Coprime (2 ^ k - 1) (Nat.card (GF2 d)ˣ) := by
    rw [gf2_units_card hd0]
    exact coprime_two_pow_sub_one_of_prime hd hk1 hkd
  have hinj : Function.Injective (fun u : (GF2 d)ˣ => u ^ (2 ^ k - 1)) := by
    intro u v huv
    dsimp only at huv
    have hpow_uv : (u * v⁻¹) ^ (2 ^ k - 1) = 1 := by
      rw [mul_pow, inv_pow, huv, mul_inv_cancel]
    have hord_dvd1 : orderOf (u * v⁻¹) ∣ 2 ^ k - 1 := orderOf_dvd_of_pow_eq_one hpow_uv
    have hord_dvd2 : orderOf (u * v⁻¹) ∣ Nat.card (GF2 d)ˣ := orderOf_dvd_natCard (u * v⁻¹)
    have hord1 : orderOf (u * v⁻¹) = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_dvd1 hord_dvd2)
    exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hord1)
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

lemma gf2_pow_mersenne_eq_one_iff {d k : ℕ} (hd : d.Prime) (hk1 : 1 ≤ k) (hkd : k < d)
    (u : (GF2 d)ˣ) : u ^ (2 ^ k - 1) = 1 ↔ u = 1 := by
  constructor
  · intro h
    exact (gf2_pow_mersenne_bijective hd hk1 hkd).1 (h.trans (one_pow _).symm)
  · rintro rfl; exact one_pow _

lemma skewAction_fpf (d : ℕ) (hd : d.Prime) (_hd3 : 3 ≤ d) :
    ∀ u : (GF2 d)ˣ, u ≠ 1 → ∀ x : SkewPowerGroup d, skewAction d u x = x → x = 1 := by
  intro u hu x hx
  ext k
  have hk := congr_arg (fun z : SkewPowerGroup d => z.coeff k) hx
  change (u : GF2 d) ^ (2 ^ (k.val + 1) - 1) * x.coeff k = x.coeff k at hk
  have hsub : ((u : GF2 d) ^ (2 ^ (k.val + 1) - 1) - 1) * x.coeff k = 0 := by
    linear_combination hk
  have hne1 : (u : GF2 d) ^ (2 ^ (k.val + 1) - 1) ≠ 1 := by
    intro h1
    have hu1 : u ^ (2 ^ (k.val + 1) - 1) = 1 := Units.ext (by simpa using h1)
    exact hu ((gf2_pow_mersenne_eq_one_iff hd (by omega) (by have := k.isLt; omega) u).mp hu1)
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

lemma skewPowerGroup_card {d : ℕ} (hd : d ≠ 0) :
    Nat.card (SkewPowerGroup d) = 2 ^ (d * (d - 1)) := by
  let e : SkewPowerGroup d ≃ (Fin (d - 1) → GF2 d) :=
    { toFun := SkewPowerGroup.coeff
      invFun := SkewPowerGroup.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    gf2_fintype_card hd, ← pow_mul]

lemma skewPowerGroup_isPGroup {d : ℕ} (hd : d ≠ 0) : IsPGroup 2 (SkewPowerGroup d) :=
  IsPGroup.of_card (skewPowerGroup_card hd)

lemma skewFrobeniusGroup_card {d : ℕ} (hd : d ≠ 0) :
    Nat.card (SkewFrobeniusGroup d) = (2 ^ d - 1) * 2 ^ (d * (d - 1)) := by
  rw [Nat.card_congr (semidirectEquivProd (skewAction d)), Nat.card_prod,
    skewPowerGroup_card hd, gf2_units_card hd, mul_comm]

/-! ### Part 2: Congruence Filtration `K_t` and Commutator Calculus -/

/-- Elementary generator `1 + a F^{k+1}` of `SkewPowerGroup d`. -/
noncomputable def skewElem (d : ℕ) (k : Fin (d - 1)) (a : GF2 d) : SkewPowerGroup d :=
  ⟨fun m => if m = k then a else 0⟩

lemma skewElem_mem_K {d t : ℕ} {k : Fin (d - 1)} (hk : t ≤ k.val + 1) (a : GF2 d) :
    skewElem d k a ∈ skewCongruenceSubgroup d t := by
  intro m hm
  change (if m = k then a else 0) = 0
  have hne : m ≠ k := fun h => by subst h; omega
  simp [hne]

lemma skewCongruenceSubgroup_one (d : ℕ) : skewCongruenceSubgroup d 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _ m hm
  omega

lemma skewCongruenceSubgroup_ge_d {d t : ℕ} (ht : d ≤ t) : skewCongruenceSubgroup d t = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  ext m
  exact hx m (by have := m.isLt; omega)

lemma skewCongruenceSubgroup_antitone {d s t : ℕ} (hst : s ≤ t) :
    skewCongruenceSubgroup d t ≤ skewCongruenceSubgroup d s :=
  fun _ hx m hm => hx m (by omega)

lemma skew_mul_coeff_lt_add {d s t : ℕ} {x y : SkewPowerGroup d}
    (hx : x ∈ skewCongruenceSubgroup d s) (hy : y ∈ skewCongruenceSubgroup d t)
    (m : Fin (d - 1)) (hm : m.val + 1 < s + t) :
    (x * y).coeff m = x.coeff m + y.coeff m := by
  change skewMulCoeff x.coeff y.coeff m = x.coeff m + y.coeff m
  simp only [skewMulCoeff]
  have hzero : (∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
      if i.val + j.val + 1 = m.val then x.coeff i * y.coeff j ^ 2 ^ (i.val + 1) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · by_cases hi : i.val + 1 < s
      · rw [hx i hi, zero_mul]
      · have hj : j.val + 1 < t := by omega
        rw [hy j hj, zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]
    · rfl
  rw [hzero, add_zero]

lemma skew_mul_coeff_eq_add {d s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {x y : SkewPowerGroup d}
    (hx : x ∈ skewCongruenceSubgroup d s) (hy : y ∈ skewCongruenceSubgroup d t)
    (m : Fin (d - 1)) (hm : m.val + 1 = s + t) :
    (x * y).coeff m = x.coeff m + y.coeff m +
      x.coeff ⟨s - 1, by have := m.isLt; omega⟩ *
        (y.coeff ⟨t - 1, by have := m.isLt; omega⟩) ^ (2 ^ s) := by
  change skewMulCoeff x.coeff y.coeff m = _
  simp only [skewMulCoeff]
  congr 1
  have hs_lt : s - 1 < d - 1 := by have := m.isLt; omega
  have ht_lt : t - 1 < d - 1 := by have := m.isLt; omega
  rw [Finset.sum_eq_single ⟨s - 1, hs_lt⟩]
  · rw [Finset.sum_eq_single ⟨t - 1, ht_lt⟩]
    · have heq : (s - 1) + (t - 1) + 1 = m.val := by omega
      have hs1 : s - 1 + 1 = s := by omega
      simp [heq, hs1]
    · intro j _ hjne
      split_ifs with h
      · change (s - 1) + j.val + 1 = m.val at h
        have hj_val : j.val = t - 1 := by omega
        exact absurd (Fin.ext hj_val) hjne
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hine
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · by_cases hi : i.val + 1 < s
      · rw [hx i hi, zero_mul]
      · have hj : j.val + 1 < t := by
          have : i.val ≠ s - 1 := fun heq => hine (Fin.ext heq)
          have := m.isLt
          omega
        rw [hy j hj, zero_pow (pow_ne_zero _ (by norm_num)), mul_zero]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

lemma skew_mul_inv_mem_K_iff {d r : ℕ} (u v : SkewPowerGroup d) :
    u * v⁻¹ ∈ skewCongruenceSubgroup d r ↔
      ∀ m : Fin (d - 1), m.val + 1 < r → u.coeff m = v.coeff m := by
  constructor
  · intro huv m hm
    have hsplit : u = (u * v⁻¹) * v := by simp
    rw [hsplit]
    change skewMulCoeff (u * v⁻¹).coeff v.coeff m = v.coeff m
    simp only [skewMulCoeff, huv m hm, zero_add]
    have hsum : (∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
        if i.val + j.val + 1 = m.val then (u * v⁻¹).coeff i * v.coeff j ^ 2 ^ (i.val + 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · rw [huv i (by omega), zero_mul]
      · rfl
    rw [hsum, add_zero]
  · intro hcoeff
    have haux : ∀ k : ℕ, ∀ (hk : k < d - 1), k + 1 < r → (u * v⁻¹).coeff ⟨k, hk⟩ = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk hkr
        have hsplit : ((u * v⁻¹) * v).coeff ⟨k, hk⟩ = u.coeff ⟨k, hk⟩ := by simp
        change skewMulCoeff (u * v⁻¹).coeff v.coeff ⟨k, hk⟩ = u.coeff ⟨k, hk⟩ at hsplit
        simp only [skewMulCoeff] at hsplit
        have hsum : (∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
            if i.val + j.val + 1 = k then (u * v⁻¹).coeff i * v.coeff j ^ 2 ^ (i.val + 1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          split_ifs with h
          · rw [ih i.val (by omega) i.isLt (by omega), zero_mul]
          · rfl
        rw [hsum, add_zero, hcoeff ⟨k, hk⟩ hkr] at hsplit
        have hadd : (u * v⁻¹).coeff ⟨k, hk⟩ + v.coeff ⟨k, hk⟩ + v.coeff ⟨k, hk⟩ =
            v.coeff ⟨k, hk⟩ + v.coeff ⟨k, hk⟩ := congr_arg (· + v.coeff ⟨k, hk⟩) hsplit
        rw [add_assoc, gf2_add_self, add_zero] at hadd
        exact hadd
    intro m hm
    exact haux m.val m.isLt hm

lemma skew_comm_mem_K {d s t : ℕ} {x y : SkewPowerGroup d}
    (hx : x ∈ skewCongruenceSubgroup d s) (hy : y ∈ skewCongruenceSubgroup d t) :
    ⁅x, y⁆ ∈ skewCongruenceSubgroup d (s + t) := by
  have hcomm_eq : ⁅x, y⁆ = (x * y) * (y * x)⁻¹ := by
    rw [commutatorElement_def, mul_inv_rev, mul_assoc]
  rw [hcomm_eq, skew_mul_inv_mem_K_iff]
  intro m hm
  rw [skew_mul_coeff_lt_add hx hy m hm, skew_mul_coeff_lt_add hy hx m (by omega), add_comm]

instance skewCongruenceSubgroup_normal (d t : ℕ) : (skewCongruenceSubgroup d t).Normal where
  conj_mem x hx g := by
    have hconj : g * x * g⁻¹ = ⁅g, x⁆ * x := by
      rw [commutatorElement_def]; group
    rw [hconj]
    have hg1 : g ∈ skewCongruenceSubgroup d 1 := by rw [skewCongruenceSubgroup_one]; trivial
    have hc : ⁅g, x⁆ ∈ skewCongruenceSubgroup d (1 + t) := skew_comm_mem_K hg1 hx
    exact (skewCongruenceSubgroup d t).mul_mem
      (skewCongruenceSubgroup_antitone (by omega) hc) hx

lemma skew_conj_coeff_eq {d t : ℕ} {x : SkewPowerGroup d} (hx : x ∈ skewCongruenceSubgroup d t)
    (g : SkewPowerGroup d) (m : Fin (d - 1)) (hm : m.val + 1 ≤ t) :
    (g * x * g⁻¹).coeff m = x.coeff m := by
  have hconj : g * x * g⁻¹ = ⁅g, x⁆ * x := by rw [commutatorElement_def]; group
  rw [hconj]
  have hg1 : g ∈ skewCongruenceSubgroup d 1 := by rw [skewCongruenceSubgroup_one]; trivial
  have hc : ⁅g, x⁆ ∈ skewCongruenceSubgroup d (1 + t) := skew_comm_mem_K hg1 hx
  have hlt := skew_mul_coeff_lt_add hc hx m (by omega)
  rw [hlt, hc m (by omega), zero_add]

lemma skew_comm_coeff_eq {d s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {x y : SkewPowerGroup d}
    (hx : x ∈ skewCongruenceSubgroup d s) (hy : y ∈ skewCongruenceSubgroup d t)
    (m : Fin (d - 1)) (hm : m.val + 1 = s + t) :
    ⁅x, y⁆.coeff m =
      x.coeff ⟨s - 1, by have := m.isLt; omega⟩ *
        (y.coeff ⟨t - 1, by have := m.isLt; omega⟩) ^ (2 ^ s) +
      y.coeff ⟨t - 1, by have := m.isLt; omega⟩ *
        (x.coeff ⟨s - 1, by have := m.isLt; omega⟩) ^ (2 ^ t) := by
  have hsplit : x * y = ⁅x, y⁆ * (y * x) := by rw [commutatorElement_def]; group
  have hc : ⁅x, y⁆ ∈ skewCongruenceSubgroup d (s + t) := skew_comm_mem_K hx hy
  have hyx1 : y * x ∈ skewCongruenceSubgroup d 1 := by rw [skewCongruenceSubgroup_one]; trivial
  have hmul : (⁅x, y⁆ * (y * x)).coeff m = ⁅x, y⁆.coeff m + (y * x).coeff m :=
    skew_mul_coeff_lt_add hc hyx1 m (by omega)
  have hxy := skew_mul_coeff_eq_add hs ht hx hy m hm
  have hyx := skew_mul_coeff_eq_add ht hs hy hx m (by omega)
  rw [← hsplit] at hmul
  rw [hxy, hyx] at hmul
  set A := x.coeff m + y.coeff m
  set B := x.coeff ⟨s - 1, by have := m.isLt; omega⟩ *
    (y.coeff ⟨t - 1, by have := m.isLt; omega⟩) ^ (2 ^ s)
  set C := y.coeff ⟨t - 1, by have := m.isLt; omega⟩ *
    (x.coeff ⟨s - 1, by have := m.isLt; omega⟩) ^ (2 ^ t)
  have h1 : A + B = ⁅x, y⁆.coeff m + (A + C) := by
    have hcomm : y.coeff m + x.coeff m = A := add_comm _ _
    rw [hcomm] at hmul
    exact hmul
  have h2 : (A + B) + (A + C) = ⁅x, y⁆.coeff m + (A + C) + (A + C) := congr_arg (· + (A + C)) h1
  rw [add_assoc (⁅x, y⁆.coeff m), gf2_add_self (A + C), add_zero] at h2
  have h3 : (A + B) + (A + C) = B + C := by
    calc (A + B) + (A + C) = (A + A) + (B + C) := by ring
      _ = B + C := by rw [gf2_add_self A, zero_add]
  exact h2.symm.trans h3

lemma skewAction_mem_K {d t : ℕ} (u : (GF2 d)ˣ) {x : SkewPowerGroup d}
    (hx : x ∈ skewCongruenceSubgroup d t) :
    skewAction d u x ∈ skewCongruenceSubgroup d t := by
  intro m hm
  change (u : GF2 d) ^ (2 ^ (m.val + 1) - 1) * x.coeff m = 0
  rw [hx m hm, mul_zero]

lemma exists_gf2_pow_two_pow_ne {d r : ℕ} (hd : d ≠ 0) (hr1 : 1 ≤ r) (hrd : r < d) :
    ∃ a : GF2 d, a + a ^ (2 ^ r) ≠ 0 := by
  by_contra hall
  push Not at hall
  let p : Polynomial (GF2 d) := Polynomial.X ^ (2 ^ r) + Polynomial.X
  have hp_ne : p ≠ 0 := by
    intro h0
    have hcoeff := congr_arg (fun q : Polynomial (GF2 d) => q.coeff (2 ^ r)) h0
    have h2r_ne_1 : (2 ^ r : ℕ) ≠ 1 := by
      have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
      omega
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      ↓reduceIte, h2r_ne_1.symm, add_zero, Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hp_deg : p.natDegree ≤ 2 ^ r := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
    exact max_le le_rfl (Nat.one_le_pow r 2 (by norm_num))
  have hroots : ∀ a : GF2 d, a ∈ p.roots := by
    intro a
    rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, add_comm]
    exact hall a
  have hcard_le : Fintype.card (GF2 d) ≤ p.roots.card := by
    calc Fintype.card (GF2 d) = (Finset.univ : Finset (GF2 d)).val.card := rfl
      _ ≤ p.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr fun a _ => hroots a)
  have hlt : 2 ^ r < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) hrd
  have hroots_le : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  rw [gf2_fintype_card hd] at hcard_le
  omega

/-- Exact commutator subgroup of `K_t`: `⁅K_t, K_t⁆ = K_{2t}` for every `t ≥ 1` and prime `d ≥ 3`. -/
lemma skew_commutator_K_eq {d : ℕ} (hd : d.Prime) (hd3 : 3 ≤ d) {t : ℕ} (ht : 1 ≤ t) :
    ⁅skewCongruenceSubgroup d t, skewCongruenceSubgroup d t⁆ = skewCongruenceSubgroup d (2 * t) := by
  apply le_antisymm
  · rw [Subgroup.commutator_le]
    intro x hx y hy
    rw [two_mul]
    exact skew_comm_mem_K hx hy
  · -- Descending induction on j from d down to 2 * t
    have hdesc : ∀ m : ℕ, ∀ j : ℕ, 2 * t ≤ j → d - j = m →
        skewCongruenceSubgroup d j ≤ ⁅skewCongruenceSubgroup d t, skewCongruenceSubgroup d t⁆ := by
      intro m
      induction m with
      | zero =>
        intro j _ hdj
        have hge : d ≤ j := by omega
        rw [skewCongruenceSubgroup_ge_d hge]
        exact bot_le
      | succ m ih =>
        intro j h2t hdj
        have hjd : j < d := by omega
        have hj1 : 1 ≤ j := by omega
        have hj_lt : j - 1 < d - 1 := by omega
        -- Produce an element of [K_t, K_t] ∩ K_j with any desired coefficient c at index j - 1
        have hex_coeff : ∀ c : GF2 d, ∃ z ∈ ⁅skewCongruenceSubgroup d t, skewCongruenceSubgroup d t⁆,
            z ∈ skewCongruenceSubgroup d j ∧ z.coeff ⟨j - 1, hj_lt⟩ = c := by
          intro c
          by_cases hc : c = 0
          · subst hc
            exact ⟨1, Subgroup.one_mem _, Subgroup.one_mem _, rfl⟩
          · obtain ⟨a, ha⟩ := exists_gf2_pow_two_pow_ne hd.ne_zero (r := j - t) (by omega) (by omega)
            let x : SkewPowerGroup d := skewElem d ⟨t - 1, by omega⟩ a
            let y : SkewPowerGroup d := skewElem d ⟨j - t - 1, by omega⟩ 1
            have hx : x ∈ skewCongruenceSubgroup d t := skewElem_mem_K (by show t ≤ t - 1 + 1; omega) a
            have hy_jt : y ∈ skewCongruenceSubgroup d (j - t) :=
              skewElem_mem_K (by show j - t ≤ j - t - 1 + 1; omega) 1
            have hy : y ∈ skewCongruenceSubgroup d t :=
              skewCongruenceSubgroup_antitone (by omega) hy_jt
            have hcomm_mem : ⁅x, y⁆ ∈ ⁅skewCongruenceSubgroup d t, skewCongruenceSubgroup d t⁆ :=
              Subgroup.commutator_mem_commutator hx hy
            have hcomm_Kj : ⁅x, y⁆ ∈ skewCongruenceSubgroup d j := by
              have hst : t + (j - t) = j := by omega
              rw [← hst]
              exact skew_comm_mem_K hx hy_jt
            have hcomm_coeff : ⁅x, y⁆.coeff ⟨j - 1, hj_lt⟩ = a + a ^ (2 ^ (j - t)) := by
              have hc' := skew_comm_coeff_eq ht (by omega : 1 ≤ j - t) hx hy_jt ⟨j - 1, hj_lt⟩ (by show j - 1 + 1 = t + (j - t); omega)
              have hx_c : x.coeff ⟨t - 1, by omega⟩ = a := by simp [x, skewElem]
              have hy_c : y.coeff ⟨j - t - 1, by omega⟩ = 1 := by simp [y, skewElem]
              rw [hc', hx_c, hy_c, one_pow, mul_one, one_mul]
            let ratio : (GF2 d)ˣ := Units.mk0 (c * (a + a ^ (2 ^ (j - t)))⁻¹)
              (mul_ne_zero hc (inv_ne_zero ha))
            obtain ⟨u, hu⟩ := (gf2_pow_mersenne_bijective hd hj1 hjd).2 ratio
            refine ⟨skewAction d u ⁅x, y⁆, ?_, skewAction_mem_K u hcomm_Kj, ?_⟩
            · -- skewAction d u preserves [K_t, K_t]
              have heq : skewAction d u ⁅x, y⁆ = ⁅skewAction d u x, skewAction d u y⁆ := by
                simp only [commutatorElement_def, map_mul, map_inv]
              rw [heq]
              exact Subgroup.commutator_mem_commutator (skewAction_mem_K u hx) (skewAction_mem_K u hy)
            · change (u : GF2 d) ^ (2 ^ (j - 1 + 1) - 1) * ⁅x, y⁆.coeff ⟨j - 1, hj_lt⟩ = c
              rw [show j - 1 + 1 = j by omega, hcomm_coeff]
              have hu_val : (u : GF2 d) ^ (2 ^ j - 1) = c * (a + a ^ (2 ^ (j - t)))⁻¹ := by
                have := congr_arg Units.val hu
                simpa [ratio] using this
              rw [hu_val, mul_assoc, inv_mul_cancel₀ ha, mul_one]
        intro g hg
        obtain ⟨z, hz_comm, hz_Kj, hz_coeff⟩ := hex_coeff (g.coeff ⟨j - 1, hj_lt⟩)
        have hrem : g * z⁻¹ ∈ skewCongruenceSubgroup d (j + 1) := by
          rw [skew_mul_inv_mem_K_iff]
          intro k hk
          by_cases hkj : k.val + 1 < j
          · rw [hg k hkj, hz_Kj k hkj]
          · have hk_lt : k.val < d - 1 := k.isLt
            have hk_eq : k = ⟨j - 1, hj_lt⟩ := Fin.ext (show k.val = j - 1 by omega)
            rw [hk_eq, hz_coeff]
        have hrem_comm : g * z⁻¹ ∈ ⁅skewCongruenceSubgroup d t, skewCongruenceSubgroup d t⁆ :=
          ih (j + 1) (by omega) (by omega) hrem
        have hg_eq : g = (g * z⁻¹) * z := by simp
        rw [hg_eq]
        exact Subgroup.mul_mem _ hrem_comm hz_comm
    exact hdesc (d - 2 * t) (2 * t) le_rfl rfl

lemma skew_derivedSeries_eq {d : ℕ} (hd : d.Prime) (hd3 : 3 ≤ d) (r : ℕ) :
    derivedSeries (SkewPowerGroup d) r = skewCongruenceSubgroup d (2 ^ r) := by
  induction r with
  | zero =>
    rw [derivedSeries_zero, pow_zero, skewCongruenceSubgroup_one]
  | succ r ih =>
    change ⁅derivedSeries (SkewPowerGroup d) r, derivedSeries (SkewPowerGroup d) r⁆ = _
    rw [ih, skew_commutator_K_eq hd hd3 (Nat.one_le_pow r 2 (by norm_num)), ← pow_succ']

lemma skew_derivedLength_eq {d : ℕ} (hd : d.Prime) (hd3 : 3 ≤ d) :
    derivedLength (SkewPowerGroup d) = Nat.clog 2 d := by
  have hiff : ∀ r : ℕ, derivedSeries (SkewPowerGroup d) r = ⊥ ↔ d ≤ 2 ^ r := by
    intro r
    rw [skew_derivedSeries_eq hd hd3 r]
    constructor
    · intro hbot
      by_contra hlt
      push Not at hlt
      have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      let x := skewElem d ⟨2 ^ r - 1, by omega⟩ 1
      have hx : x ∈ skewCongruenceSubgroup d (2 ^ r) :=
        skewElem_mem_K (by show 2 ^ r ≤ 2 ^ r - 1 + 1; omega) 1
      rw [hbot, Subgroup.mem_bot] at hx
      have h10 := congr_arg (fun z : SkewPowerGroup d => z.coeff ⟨2 ^ r - 1, by omega⟩) hx
      simp only [x, skewElem, ↓reduceIte] at h10
      change (1 : GF2 d) = 0 at h10
      exact one_ne_zero h10
    · exact skewCongruenceSubgroup_ge_d
  rw [derivedLength]
  apply le_antisymm
  · exact Nat.sInf_le ((hiff (Nat.clog 2 d)).mpr (Nat.le_pow_clog (by norm_num) d))
  · refine le_csInf ⟨Nat.clog 2 d, (hiff (Nat.clog 2 d)).mpr (Nat.le_pow_clog (by norm_num) d)⟩ ?_
    intro r hr
    exact Nat.clog_le_of_le_pow ((hiff r).mp hr)

lemma skew_center_eq {d : ℕ} (hd : d.Prime) (hd3 : 3 ≤ d) :
    Subgroup.center (SkewPowerGroup d) = skewCongruenceSubgroup d (d - 1) := by
  apply le_antisymm
  · intro x hx
    rw [Subgroup.mem_center_iff] at hx
    by_contra hnot
    have hex : ∃ k : Fin (d - 1), k.val + 1 < d - 1 ∧ x.coeff k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hnot hall
    classical
    let s0 := Nat.find (show ∃ k : ℕ, ∃ hk : k < d - 1, k + 1 < d - 1 ∧ x.coeff ⟨k, hk⟩ ≠ 0 by
      obtain ⟨k, hlt, hne⟩ := hex; exact ⟨k.val, k.isLt, hlt, hne⟩)
    have hs0_spec := Nat.find_spec (show ∃ k : ℕ, ∃ hk : k < d - 1, k + 1 < d - 1 ∧ x.coeff ⟨k, hk⟩ ≠ 0 by
      obtain ⟨k, hlt, hne⟩ := hex; exact ⟨k.val, k.isLt, hlt, hne⟩)
    obtain ⟨hs0_lt, hs0_lt2, hx_ne⟩ := hs0_spec
    have hx_mem : x ∈ skewCongruenceSubgroup d (s0 + 1) := by
      intro m hm
      by_contra hm_ne
      exact Nat.find_min _ (by omega : m.val < s0) ⟨m.isLt, by omega, hm_ne⟩
    -- Nonzero polynomial x_t * b^{2^t} + x_t^2 * b of degree 2^t < 2^d has a non-root b
    set c : GF2 d := x.coeff ⟨s0, hs0_lt⟩
    let p : Polynomial (GF2 d) :=
      Polynomial.C c * Polynomial.X ^ (2 ^ (s0 + 1)) + Polynomial.C (c ^ 2) * Polynomial.X
    have hp_ne : p ≠ 0 := by
      intro h0
      have hcoeff := congr_arg (fun q : Polynomial (GF2 d) => q.coeff (2 ^ (s0 + 1))) h0
      have h2_ne_1 : (2 ^ (s0 + 1) : ℕ) ≠ 1 := by
        have : 2 ^ 1 ≤ 2 ^ (s0 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, ↓reduceIte, h2_ne_1.symm, mul_one, mul_zero, add_zero,
        Polynomial.coeff_zero] at hcoeff
      exact hx_ne hcoeff
    have hp_deg : p.natDegree ≤ 2 ^ (s0 + 1) := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        simp only [Polynomial.natDegree_X]
        exact Nat.one_le_pow _ 2 (by norm_num)
    have hex_b : ∃ b : GF2 d, c * b ^ (2 ^ (s0 + 1)) + b * c ^ 2 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hroots : ∀ b : GF2 d, b ∈ p.roots := by
        intro b
        rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot]
        simpa [p, mul_comm b (c ^ 2)] using hall b
      have hcard_le : Fintype.card (GF2 d) ≤ p.roots.card := by
        calc Fintype.card (GF2 d) = (Finset.univ : Finset (GF2 d)).val.card := rfl
          _ ≤ p.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr fun b _ => hroots b)
      have hlt : 2 ^ (s0 + 1) < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have hroots_le : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
      rw [gf2_fintype_card hd.ne_zero] at hcard_le
      omega
    obtain ⟨b, hb⟩ := hex_b
    let y : SkewPowerGroup d := skewElem d ⟨0, by omega⟩ b
    have hy1 : y ∈ skewCongruenceSubgroup d 1 := by rw [skewCongruenceSubgroup_one]; trivial
    have hcomm1 : ⁅x, y⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (hx y).symm
    have hcoeff := skew_comm_coeff_eq (s := s0 + 1) (t := 1) (by omega) le_rfl hx_mem hy1
      ⟨s0 + 1, by omega⟩ (by show s0 + 1 + 1 = (s0 + 1) + 1; omega)
    have hy_c : y.coeff ⟨0, by omega⟩ = b := by simp [y, skewElem]
    rw [hcomm1] at hcoeff
    change (0 : GF2 d) = _ at hcoeff
    rw [hy_c] at hcoeff
    have hfin : (⟨s0 + 1 - 1, by omega⟩ : Fin (d - 1)) = ⟨s0, hs0_lt⟩ :=
      Fin.ext (show s0 + 1 - 1 = s0 by omega)
    rw [hfin] at hcoeff
    simp only [pow_one] at hcoeff
    exact hb hcoeff.symm
  · intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hy1 : y ∈ skewCongruenceSubgroup d 1 := by rw [skewCongruenceSubgroup_one]; trivial
    have hcomm : ⁅y, x⁆ ∈ skewCongruenceSubgroup d (1 + (d - 1)) := skew_comm_mem_K hy1 hx
    rw [show 1 + (d - 1) = d by omega, skewCongruenceSubgroup_ge_d le_rfl, Subgroup.mem_bot,
      commutatorElement_eq_one_iff_mul_comm] at hcomm
    exact hcomm

lemma skew_center_card {d : ℕ} (hd : d.Prime) (hd3 : 3 ≤ d) :
    Nat.card (Subgroup.center (SkewPowerGroup d)) = 2 ^ d := by
  rw [skew_center_eq hd hd3]
  let e : skewCongruenceSubgroup d (d - 1) ≃ GF2 d :=
    { toFun := fun x => x.1.coeff ⟨d - 2, by omega⟩
      invFun := fun a => ⟨skewElem d ⟨d - 2, by omega⟩ a,
        skewElem_mem_K (by show d - 1 ≤ d - 2 + 1; omega) a⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        ext m
        change (if m = ⟨d - 2, by omega⟩ then x.coeff ⟨d - 2, by omega⟩ else 0) = x.coeff m
        by_cases hm : m = ⟨d - 2, by omega⟩
        · subst hm; simp
        · simp only [hm, ↓reduceIte]
          have hlt : m.val < d - 1 := m.isLt
          have hne : m.val ≠ d - 2 := fun h => hm (Fin.ext h)
          exact (hx m (by omega)).symm
      right_inv := fun a => by simp [skewElem] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, gf2_fintype_card hd.ne_zero]

/-- Proof of Theorem 1.3(b)(ii) derived-length and center-index statement (`C08`, unconditional). -/
theorem thm_1_3bii_derived_length_proved (d : ℕ) (hd_prime : d.Prime) (hd3 : 3 ≤ d) :
    (∀ u : (GF2 d)ˣ, u ≠ 1 → ∀ x : SkewPowerGroup d, skewAction d u x = x → x = 1) ∧
    Nat.card (SkewFrobeniusGroup d) = (2 ^ d - 1) * 2 ^ (d * (d - 1)) ∧
    fittingSubgroup (SkewFrobeniusGroup d) = MonoidHom.range (SemidirectProduct.inl) ∧
    derivedLength (SkewPowerGroup d) = Nat.clog 2 d ∧
    Nat.card (Subgroup.center (SkewPowerGroup d)) = 2 ^ d ∧
    ((Subgroup.center (SkewPowerGroup d)).map
      (SemidirectProduct.inl : SkewPowerGroup d →* SkewFrobeniusGroup d)).index =
      (2 ^ d - 1) * 2 ^ (d * (d - 2)) := by
  have hfpf := skewAction_fpf d hd_prime hd3
  have hcard := skewFrobeniusGroup_card hd_prime.ne_zero
  have hfit : fittingSubgroup (SkewFrobeniusGroup d) = MonoidHom.range (SemidirectProduct.inl) := by
    apply fittingSubgroup_semidirectProduct_eq_inl (skewAction d) (skewPowerGroup_isPGroup hd_prime.ne_zero)
    · rw [gf2_units_card hd_prime.ne_zero]
      have hodd : Odd (2 ^ d - 1) := by
        obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd_prime.ne_zero
        rw [hd', pow_succ]
        refine ⟨2 ^ d' - 1, ?_⟩
        have : 1 ≤ 2 ^ d' := Nat.one_le_pow d' 2 (by norm_num)
        omega
      exact Nat.coprime_two_right.mpr hodd
    · intro u v huv
      by_contra hne
      have huv1 : u * v⁻¹ ≠ 1 := fun h1 => hne (mul_inv_eq_one.mp h1)
      let x := skewElem d ⟨0, by omega⟩ 1
      have hfix : skewAction d (u * v⁻¹) x = x := by
        rw [map_mul, map_inv, MulAut.mul_apply, huv, MulAut.apply_inv_self]
      have hx1 : x = 1 := hfpf (u * v⁻¹) huv1 x hfix
      have h10 := congr_arg (fun z : SkewPowerGroup d => z.coeff ⟨0, by omega⟩) hx1
      change (1 : GF2 d) = 0 at h10
      exact one_ne_zero h10
  have hdl := skew_derivedLength_eq hd_prime hd3
  have hcent_card := skew_center_card hd_prime hd3
  have hcent_idx : ((Subgroup.center (SkewPowerGroup d)).map
      (SemidirectProduct.inl : SkewPowerGroup d →* SkewFrobeniusGroup d)).index =
      (2 ^ d - 1) * 2 ^ (d * (d - 2)) := by
    apply index_eq_of_card_mul
    have hmap_card : Nat.card ((Subgroup.center (SkewPowerGroup d)).map
        (SemidirectProduct.inl : SkewPowerGroup d →* SkewFrobeniusGroup d)) = 2 ^ d := by
      let eM : Subgroup.center (SkewPowerGroup d) ≃
          ((Subgroup.center (SkewPowerGroup d)).map
            (SemidirectProduct.inl : SkewPowerGroup d →* SkewFrobeniusGroup d)) :=
        { toFun := fun z => ⟨SemidirectProduct.inl z.1, ⟨z.1, z.2, rfl⟩⟩
          invFun := fun w => ⟨w.1.left, by
            rcases w.2 with ⟨z, hz, hzw⟩
            have hzl : w.1.left = z := congr_arg SemidirectProduct.left hzw.symm
            exact hzl ▸ hz⟩
          left_inv := fun _ => rfl
          right_inv := fun ⟨w, z, _, hzw⟩ => by
            apply Subtype.ext
            change SemidirectProduct.inl w.left = w
            have hwl : w.left = z := congr_arg SemidirectProduct.left hzw.symm
            rw [hwl]
            exact hzw }
      rw [← Nat.card_congr eM, hcent_card]
    rw [hmap_card, hcard]
    have hpow : 2 ^ d * 2 ^ (d * (d - 2)) = 2 ^ (d * (d - 1)) := by
      rw [← pow_add]
      congr 1
      have h1 : d - 1 = (d - 2) + 1 := by omega
      rw [h1, mul_add, mul_one, add_comm]
    calc 2 ^ d * ((2 ^ d - 1) * 2 ^ (d * (d - 2)))
        = (2 ^ d - 1) * (2 ^ d * 2 ^ (d * (d - 2))) := by ring
      _ = (2 ^ d - 1) * 2 ^ (d * (d - 1)) := by rw [hpow]
  exact ⟨hfpf, hcard, hfit, hdl, hcent_card, hcent_idx⟩

/-! ### Part 3: Character Kernel Helper and Proof of Theorem 1.3(b)(ii) (`C09`) -/

/-- For any finite-dimensional complex representation `ρ` of a finite group `G`,
if `ρ.character g = ρ.character 1` then `ρ g = 1`. -/
lemma rep_eq_one_of_character_eq_one {G : Type*} [Group G] [Finite G] {m : ℕ}
    (ρ : Representation ℂ G (Fin m → ℂ)) (g : G) (hg : ρ.character g = ρ.character 1) :
    ρ g = 1 := by
  let H : Subgroup G := Subgroup.zpowers g
  let _ : Fintype H := Fintype.ofFinite H
  have hH_comm : IsMulCommutative H :=
    ⟨⟨fun x y => by
      rcases x with ⟨_, a, rfl⟩
      rcases y with ⟨_, b, rfl⟩
      apply Subtype.ext
      change g ^ a * g ^ b = g ^ b * g ^ a
      rw [← zpow_add, ← zpow_add, add_comm]⟩⟩
  let ρH : Representation ℂ H (Fin m → ℂ) := ρ.comp H.subtype
  obtain ⟨l, hl⟩ := exists_irred_list_char_sum ρH
  let gh : H := ⟨g, Subgroup.mem_zpowers g⟩
  have h1_dim : ∀ x ∈ l, x.2.1.character 1 = 1 := by
    intro x _
    exact isIrrChar_abelian_one ⟨x.1, x.2.1, x.2.2, rfl⟩
  have hroot : ∀ x ∈ l, x.2.1.character gh ^ Nat.card H = 1 := by
    intro x hx
    have hmul := (isIrrChar_linear_mul ⟨x.1, x.2.1, x.2.2, rfl⟩ (h1_dim x hx)).1
    have hpow : ∀ n : ℕ, x.2.1.character (gh ^ n) = x.2.1.character gh ^ n := by
      intro n
      induction n with
      | zero => simp [h1_dim x hx]
      | succ n ih => rw [pow_succ, hmul, ih, pow_succ]
    rw [← hpow, Nat.card_eq_fintype_card, pow_card_eq_one, h1_dim x hx]
  have hnorm_one : ∀ x ∈ l, ‖x.2.1.character gh‖ = 1 := by
    intro x hx
    have h1 : ‖x.2.1.character gh‖ ^ Nat.card H = 1 := by
      rw [← norm_pow, hroot x hx, norm_one]
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hnn : 0 ≤ ‖x.2.1.character gh‖ := norm_nonneg _
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pow_lt_pow_left₀ hlt hnn hpos.ne'
      rw [one_pow] at this
      linarith
    · have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1) hpos.ne'
      rw [one_pow] at this
      linarith
  have hre_le : ∀ x ∈ l, (x.2.1.character gh).re ≤ 1 := fun x hx =>
    le_trans (Complex.re_le_norm _) (hnorm_one x hx).le
  have hlen : (l.map fun x => x.2.1.character 1).sum = (l.length : ℂ) := by
    have hmap : l.map (fun x => x.2.1.character 1) = List.replicate l.length (1 : ℂ) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate]
        exact h1_dim _ (List.getElem_mem _)
    rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one]
  have hsum_eq : (l.map fun x => x.2.1.character gh).sum = (l.length : ℂ) := by
    have h1 := hl 1
    have h2 := hl gh
    change ρ.character 1 = _ at h1
    change ρ.character g = _ at h2
    rw [hlen] at h1
    rw [← h2, hg, h1]
  have hall_one : ∀ x ∈ l, x.2.1.character gh = 1 := by
    have hsum_re : (l.map fun x => (x.2.1.character gh).re).sum = (l.length : ℝ) := by
      have hre := congr_arg Complex.re hsum_eq
      have hlist_re : ∀ (L : List ℂ), L.sum.re = (L.map Complex.re).sum := by
        intro L; induction L with
        | nil => simp
        | cons a tl ih => simp [ih]
      rw [hlist_re, List.map_map] at hre
      simpa [Function.comp_def] using hre
    have hsum_le_len : ∀ (L : List (Σ (d : ℕ), {σ : Representation ℂ H (Fin d → ℂ) // σ.IsIrreducible})),
        (∀ y ∈ L, (y.2.1.character gh).re ≤ 1) →
        (L.map fun y => (y.2.1.character gh).re).sum ≤ (L.length : ℝ) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hle
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have ha := hle a (List.mem_cons_self ..)
        have htl := ih fun y hy => hle y (List.mem_cons_of_mem a hy)
        linarith
    have hall_re : ∀ x ∈ l, (x.2.1.character gh).re = 1 := by
      have haux : ∀ L : List (Σ (d : ℕ), {σ : Representation ℂ H (Fin d → ℂ) // σ.IsIrreducible}),
          (∀ x ∈ L, (x.2.1.character gh).re ≤ 1) →
          (L.map fun x => (x.2.1.character gh).re).sum = (L.length : ℝ) →
          ∀ x ∈ L, (x.2.1.character gh).re = 1 := by
        intro L
        induction L with
        | nil => intro _ _ _ h; cases h
        | cons a tl ih =>
          intro hle hsum x hx
          have ha_le : (a.2.1.character gh).re ≤ 1 := hle a (List.mem_cons_self ..)
          have htl_le := hsum_le_len tl fun y hy => hle y (List.mem_cons_of_mem a hy)
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hsum
          have ha_eq : (a.2.1.character gh).re = 1 := by linarith
          have htl_eq : (tl.map fun y => (y.2.1.character gh).re).sum = (tl.length : ℝ) := by linarith
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact ha_eq
          · exact ih (fun y hy => hle y (List.mem_cons_of_mem a hy)) htl_eq x hmem
      exact haux l hre_le hsum_re
    intro x hx
    have hre1 : (x.2.1.character gh).re = 1 := hall_re x hx
    have hnorm : ‖x.2.1.character gh‖ = 1 := hnorm_one x hx
    have hsq : (x.2.1.character gh).re ^ 2 + (x.2.1.character gh).im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq (x.2.1.character gh)
      rw [Complex.normSq_apply, hnorm, one_pow, ← sq, ← sq] at this
      exact this
    have him0 : (x.2.1.character gh).im = 0 := by nlinarith
    exact Complex.ext hre1 him0
  -- Hence ρ.character (g ^ j) = m for every j : ℕ
  have hchar_pow : ∀ j : ℕ, ρ.character (g ^ j) = (m : ℂ) := by
    intro j
    have hj := hl (gh ^ j)
    change ρ.character (g ^ j) = _ at hj
    have h1_m : ρ.character 1 = (m : ℂ) := by
      rw [Representation.character, map_one, LinearMap.trace_one, Module.finrank_fin_fun]
    have hlen_m : (l.length : ℂ) = (m : ℂ) := by
      have h1 := hl 1
      change ρ.character 1 = _ at h1
      rw [h1_m, hlen] at h1
      exact h1.symm
    rw [hj, ← hlen_m]
    have hmap : l.map (fun x => x.2.1.character (gh ^ j)) = List.replicate l.length (1 : ℂ) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hi : i < l.length := by simpa using hi1
        simp only [List.getElem_map, List.getElem_replicate]
        have hx := List.getElem_mem (l := l) (n := i) hi
        have hmul := (isIrrChar_linear_mul ⟨l[i].1, l[i].2.1, l[i].2.2, rfl⟩ (h1_dim _ hx)).1
        have hpow : ∀ n : ℕ, l[i].2.1.character (gh ^ n) = l[i].2.1.character gh ^ n := by
          intro n; induction n with
          | zero => simp [h1_dim _ hx]
          | succ n ih => rw [pow_succ, hmul, ih, pow_succ]
        rw [hpow, hall_one _ hx, one_pow]
    rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one]
  -- Average projection P = (1/k) ∑_{j < k} ρ(g^j) is idempotent of trace m, hence P = 1
  let k : ℕ := orderOf g
  have hk_pos : 0 < k := orderOf_pos g
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
  let P : Module.End ℂ (Fin m → ℂ) := (k : ℂ)⁻¹ • ∑ j : Fin k, ρ (g ^ j.val)
  have hρP : ρ g * P = P := by
    change ρ g * ((k : ℂ)⁻¹ • ∑ j : Fin k, ρ (g ^ j.val)) = _
    rw [mul_smul_comm, Finset.mul_sum]
    congr 1
    let shift : Fin k ≃ Fin k :=
      { toFun := fun j => ⟨(j.val + 1) % k, Nat.mod_lt _ hk_pos⟩
        invFun := fun j => ⟨(j.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
        left_inv := fun j => Fin.ext (by
          change ((j.val + 1) % k + k - 1) % k = j.val
          by_cases hj : j.val + 1 < k
          · rw [Nat.mod_eq_of_lt hj, show j.val + 1 + k - 1 = j.val + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          · have hjk : j.val + 1 = k := by omega
            rw [hjk, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega)
        right_inv := fun j => Fin.ext (by
          change ((j.val + k - 1) % k + 1) % k = j.val
          have hj_lt : j.val < k := j.isLt
          have hkm1 : k - 1 < k := Nat.sub_lt hk_pos Nat.zero_lt_one
          by_cases hj0 : j.val = 0
          · rw [hj0, zero_add, Nat.mod_eq_of_lt hkm1, Nat.sub_add_cancel hk_pos, Nat.mod_self]
          · have hjm1 : j.val - 1 < k := by omega
            have h1 : j.val + k - 1 = (j.val - 1) + k := by omega
            have h2 : j.val - 1 + 1 = j.val := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hjm1, h2, Nat.mod_eq_of_lt hj_lt]) }
    refine Fintype.sum_equiv shift _ _ fun j => ?_
    rw [← map_mul, ← pow_succ']
    by_cases hj : j.val + 1 < k
    · simp [shift, Nat.mod_eq_of_lt hj]
    · have hjk : j.val + 1 = k := by omega
      simp [shift, hjk, k, pow_orderOf_eq_one]
  have hP_pow : ∀ j : Fin k, ρ (g ^ j.val) * P = P := by
    intro j
    have haux : ∀ n : ℕ, ρ (g ^ n) * P = P := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', map_mul, mul_assoc, ih, hρP]
    exact haux j.val
  have hPP : P * P = P := by
    change ((k : ℂ)⁻¹ • ∑ j : Fin k, ρ (g ^ j.val)) * P = P
    rw [smul_mul_assoc, Finset.sum_mul]
    simp_rw [hP_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
  have htrP : LinearMap.trace ℂ (Fin m → ℂ) P = (m : ℂ) := by
    simp only [P, map_smul, map_sum, smul_eq_mul]
    have hsum : ∑ j : Fin k, LinearMap.trace ℂ (Fin m → ℂ) (ρ (g ^ j.val)) = (k : ℂ) * (m : ℂ) := by
      have : ∀ j : Fin k, LinearMap.trace ℂ (Fin m → ℂ) (ρ (g ^ j.val)) = (m : ℂ) := fun j => hchar_pow j.val
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
  -- Trace of an idempotent P equals finrank (range P)
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      rintro v ⟨⟨w, rfl⟩, hker⟩
      rw [Submodule.mem_bot]
      have hPv : P (P w) = P w := by
        have := congr_arg (fun f : Module.End ℂ (Fin m → ℂ) => f w) hPP
        exact this
      rw [← hPv]
      exact hker
    · rw [eq_top_iff]
      intro v _
      have hsplit : v = P v + (v - P v) := by abel
      rw [hsplit]
      refine Submodule.add_mem_sup ⟨v, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub]
      have hPv : P (P v) = P v := congr_arg (fun f : Module.End ℂ (Fin m → ℂ) => f v) hPP
      rw [hPv, sub_self]
  let bR := Module.finBasis ℂ (LinearMap.range P)
  let bK := Module.finBasis ℂ (LinearMap.ker P)
  let eRK : (LinearMap.range P × LinearMap.ker P) ≃ₗ[ℂ] (Fin m → ℂ) :=
    Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  let b : Module.Basis (Fin (Module.finrank ℂ (LinearMap.range P)) ⊕
      Fin (Module.finrank ℂ (LinearMap.ker P))) ℂ (Fin m → ℂ) :=
    (bR.prod bK).map eRK
  have htr_finrank : LinearMap.trace ℂ (Fin m → ℂ) P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b P, Matrix.trace, Fintype.sum_sum_type]
    simp only [Matrix.diag_apply]
    have hL : ∑ i : Fin (Module.finrank ℂ (LinearMap.range P)),
        LinearMap.toMatrix b b P (Sum.inl i) (Sum.inl i) =
        (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
      have h1 : ∀ i, LinearMap.toMatrix b b P (Sum.inl i) (Sum.inl i) = 1 := by
        intro i
        rw [LinearMap.toMatrix_apply]
        have hPb : P (b (Sum.inl i)) = b (Sum.inl i) := by
          have hmem : b (Sum.inl i) ∈ LinearMap.range P := by
            simp [b, eRK, Module.Basis.prod_apply]
          rcases hmem with ⟨w, hw⟩
          rw [← hw]
          exact congr_arg (fun f : Module.End ℂ (Fin m → ℂ) => f w) hPP
        rw [hPb, b.repr_self, Finsupp.single_eq_same]
      simp [h1]
    have hR : ∑ j : Fin (Module.finrank ℂ (LinearMap.ker P)),
        LinearMap.toMatrix b b P (Sum.inr j) (Sum.inr j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [LinearMap.toMatrix_apply]
      have hPb : P (b (Sum.inr j)) = 0 := by
        have hmem : b (Sum.inr j) ∈ LinearMap.ker P := by
          simp [b, eRK, Module.Basis.prod_apply]
        exact hmem
      rw [hPb, map_zero, Finsupp.zero_apply]
    rw [hL, hR, add_zero]
  have hfin_eq : Module.finrank ℂ (LinearMap.range P) = Module.finrank ℂ (Fin m → ℂ) := by
    rw [Module.finrank_fin_fun]
    have hcast : (Module.finrank ℂ (LinearMap.range P) : ℂ) = (m : ℂ) :=
      htr_finrank.symm.trans htrP
    exact Nat.cast_injective hcast
  have hrange_top : LinearMap.range P = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfin_eq
  apply LinearMap.ext
  intro v
  have hv : v ∈ LinearMap.range P := hrange_top ▸ Submodule.mem_top
  rcases hv with ⟨w, rfl⟩
  have h1 := congr_arg (fun f : Module.End ℂ (Fin m → ℂ) => f w) hρP
  exact h1

/-- Proof of Theorem 1.3(b)(ii) zero-count statement (`C09`, given `HanakiOkuyamaProp`):
for every odd prime `d ≥ 3`, `maxCharZeros (SkewFrobeniusGroup d) = 2^d - 2`. -/
theorem thm_1_3bii_max_zeros_proved (hHO : HanakiOkuyamaProp)
    (d : ℕ) (hd_prime : d.Prime) (hd3 : 3 ≤ d) :
    maxCharZeros (SkewFrobeniusGroup d) = 2 ^ d - 2 := by
  classical
  have hd0 : d ≠ 0 := hd_prime.ne_zero
  have hfpf := skewAction_fpf d hd_prime hd3
  have hcardU : Nat.card (GF2 d)ˣ = 2 ^ d - 1 := gf2_units_card hd0
  have hoddU : Odd (2 ^ d - 1) := by
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd0
    rw [hd', pow_succ]
    refine ⟨2 ^ d' - 1, ?_⟩
    have : 1 ≤ 2 ^ d' := Nat.one_le_pow d' 2 (by norm_num)
    omega
  -- Step 1: Existence of a nonlinear irreducible character of SkewFrobeniusGroup d
  have hex_nonlin : ∃ χ : SkewFrobeniusGroup d → ℂ, IsIrrChar χ ∧ χ 1 ≠ 1 := by
    let lam₀ : SkewPowerGroup d →* ℂˣ :=
      { toFun := fun x => if gf2TraceZ2 d hd0 (x.coeff ⟨0, by omega⟩) = 0 then 1 else -1
        map_one' := by
          change (if gf2TraceZ2 d hd0 0 = 0 then (1 : ℂˣ) else -1) = 1
          rw [map_zero]; simp
        map_mul' := fun x y => by
          have hc0 : (x * y).coeff ⟨0, by omega⟩ = x.coeff ⟨0, by omega⟩ + y.coeff ⟨0, by omega⟩ := by
            have hx1 : x ∈ skewCongruenceSubgroup d 1 := by rw [skewCongruenceSubgroup_one]; trivial
            have hy1 : y ∈ skewCongruenceSubgroup d 1 := by rw [skewCongruenceSubgroup_one]; trivial
            exact skew_mul_coeff_lt_add hx1 hy1 ⟨0, by omega⟩ (by show 0 + 1 < 1 + 1; omega)
          change (if gf2TraceZ2 d hd0 ((x * y).coeff ⟨0, by omega⟩) = 0 then (1 : ℂˣ) else -1) = _
          rw [hc0, map_add]
          rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (gf2TraceZ2 d hd0 (x.coeff ⟨0, by omega⟩)) with h1 | h1 <;>
          rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (gf2TraceZ2 d hd0 (y.coeff ⟨0, by omega⟩)) with h2 | h2 <;>
          simp [h1, h2]
          decide }
    have hfree : ∀ u : (GF2 d)ˣ, u ≠ 1 → ∃ q : SkewPowerGroup d,
        lam₀ (skewAction d u q) ≠ lam₀ q := by
      intro u hu
      obtain ⟨a, ha⟩ := exists_gf2Trace_ne_zero (d := d) hd0
      have hu1_ne : (u : GF2 d) - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hu (Units.ext h))
      let b : GF2 d := a * ((u : GF2 d) - 1)⁻¹
      refine ⟨skewElem d ⟨0, by omega⟩ b, ?_⟩
      have hdiff : (skewAction d u (skewElem d ⟨0, by omega⟩ b)).coeff ⟨0, by omega⟩ =
          (u : GF2 d) * b := by
        change (u : GF2 d) ^ (2 ^ (0 + 1) - 1) * (skewElem d ⟨0, by omega⟩ b).coeff ⟨0, by omega⟩ = _
        simp [skewElem]
      have htr_diff : gf2TraceZ2 d hd0 ((u : GF2 d) * b) ≠ gf2TraceZ2 d hd0 b := by
        intro heq
        have hsub : gf2TraceZ2 d hd0 ((u : GF2 d) * b - b) = 0 := by
          rw [map_sub, heq, sub_self]
        have hmul : (u : GF2 d) * b - b = a := by
          calc (u : GF2 d) * b - b = ((u : GF2 d) - 1) * b := by ring
            _ = ((u : GF2 d) - 1) * (a * ((u : GF2 d) - 1)⁻¹) := rfl
            _ = a * (((u : GF2 d) - 1) * ((u : GF2 d) - 1)⁻¹) := by ring
            _ = a := by rw [mul_inv_cancel₀ hu1_ne, mul_one]
        rw [hmul] at hsub
        change (if gf2Trace d a = 0 then (0 : ZMod 2) else 1) = 0 at hsub
        simp [ha] at hsub
      change (if gf2TraceZ2 d hd0 ((skewAction d u (skewElem d ⟨0, by omega⟩ b)).coeff ⟨0, by omega⟩) = 0
        then (1 : ℂˣ) else -1) ≠
        (if gf2TraceZ2 d hd0 ((skewElem d ⟨0, by omega⟩ b).coeff ⟨0, by omega⟩) = 0 then 1 else -1)
      rw [hdiff]
      have hsc : (skewElem d ⟨0, by omega⟩ b).coeff ⟨0, by omega⟩ = b := by simp [skewElem]
      rw [hsc]
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (gf2TraceZ2 d hd0 ((u : GF2 d) * b)) with h1 | h1 <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (gf2TraceZ2 d hd0 b) with h2 | h2
      · exact absurd (h1.trans h2.symm) htr_diff
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (h1.trans h2.symm) htr_diff
    let χ₀ : SkewFrobeniusGroup d → ℂ := fun g =>
      if g.right = 1 then ∑ u : (GF2 d)ˣ, (lam₀ (skewAction d u⁻¹ g.left) : ℂ) else 0
    refine ⟨χ₀, indLinear_isIrrChar (skewAction d) lam₀ hfree, ?_⟩
    have h1 : χ₀ 1 = ((2 ^ d - 1 : ℕ) : ℂ) := by
      simp only [χ₀, SemidirectProduct.one_right, ↓reduceIte, SemidirectProduct.one_left, map_one,
        Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Nat.card_eq_fintype_card, hcardU]
    rw [h1]
    intro hEq
    have hnat : 2 ^ d - 1 = 1 := by exact_mod_cast hEq
    have : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd3
    omega
  -- Step 2: Every nonlinear χ ∈ Irr(SkewFrobeniusGroup d) is nonvanishing on inl(Q)
  have hnonvan : ∀ χ : SkewFrobeniusGroup d → ℂ, IsIrrChar χ → χ 1 ≠ 1 →
      ∀ g : SkewPowerGroup d, χ (SemidirectProduct.inl g) ≠ 0 := by
    intro χ hχ hnonlin g
    rcases clifford_semidirectProduct (skewAction d) hχ with ⟨h1, _⟩ |
      ⟨_, _, θ, e, O, hθ, hθ_nt, he, hO, hsum, _⟩
    · exact absurd h1 hnonlin
    · rcases hθ with ⟨m, ρ, hρ_irr, rfl⟩
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm0' : m = 0 := by omega
        subst hm0'
        have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := hρ_irr.bot_ne_top
        apply hne
        exact le_antisymm bot_le (fun v _ => by
          have hv : v = 0 := Subsingleton.elim v 0
          rw [hv]
          exact Submodule.zero_mem _)
      have hθ1_eq : ρ.character 1 = (m : ℂ) := by
        rw [Representation.character, map_one, LinearMap.trace_one, Module.finrank_fin_fun]
      have hθ1_ne : ρ.character 1 ≠ 0 := by
        rw [hθ1_eq]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
      -- Level k of θ: largest k ∈ [1, d - 1] with ∃ x ∈ K_k, θ x ≠ θ 1
      have hex_lev : ∃ k : ℕ, 1 ≤ k ∧ k ≤ d - 1 ∧
          (∀ x ∈ skewCongruenceSubgroup d (k + 1), ρ.character x = ρ.character 1) ∧
          (∃ x ∈ skewCongruenceSubgroup d k, ρ.character x ≠ ρ.character 1) := by
        have hS_ne : (Finset.Icc 1 (d - 1) |>.filter fun k =>
            ∃ x ∈ skewCongruenceSubgroup d k, ρ.character x ≠ ρ.character 1).Nonempty := by
          refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩⟩
          obtain ⟨q, hq⟩ := hθ_nt
          exact ⟨q, by rw [skewCongruenceSubgroup_one]; trivial, hq⟩
        set S := (Finset.Icc 1 (d - 1)).filter fun k =>
          ∃ x ∈ skewCongruenceSubgroup d k, ρ.character x ≠ ρ.character 1
        let k := S.max' hS_ne
        have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
        obtain ⟨hk_icc, hk_nt⟩ := Finset.mem_filter.mp hk_mem
        obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk_icc
        refine ⟨k, hk1, hkd, ?_, hk_nt⟩
        intro x hx
        by_cases hk_top : k = d - 1
        · rw [hk_top, show d - 1 + 1 = d by omega, skewCongruenceSubgroup_ge_d le_rfl, Subgroup.mem_bot] at hx
          rw [hx]
        · by_contra hne
          have hmem' : k + 1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨x, hx, hne⟩⟩
          have hle := Finset.le_max' S (k + 1) hmem'
          omega
      obtain ⟨k, hk1, hkd, hker_succ, hnt_k⟩ := hex_lev
      -- ρ vanishes on K_{k+1} and acts by ±1 scalars on K_k
      have hρ_ker : ∀ x ∈ skewCongruenceSubgroup d (k + 1), ρ x = 1 :=
        fun x hx => rep_eq_one_of_character_eq_one ρ x (hker_succ x hx)
      have hρ_scalar_k : ∀ x ∈ skewCongruenceSubgroup d k,
          ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ ρ x = c • 1 ∧ ρ.character x = c * ρ.character 1 := by
        intro x hx
        have hcomm_ρ : ∀ q : SkewPowerGroup d, ρ x * ρ q = ρ q * ρ x := by
          intro q
          have hq1 : q ∈ skewCongruenceSubgroup d 1 := by rw [skewCongruenceSubgroup_one]; trivial
          have hc_mem : ⁅x, q⁆ ∈ skewCongruenceSubgroup d (k + 1) := skew_comm_mem_K hx hq1
          have hxq : x * q = ⁅x, q⁆ * (q * x) := by rw [commutatorElement_def]; group
          rw [← map_mul, hxq, map_mul, hρ_ker _ hc_mem, one_mul, map_mul]
        have : ρ.IsIrreducible := hρ_irr
        let f_int : Representation.IntertwiningMap ρ ρ :=
          { toLinearMap := ρ x
            isIntertwining' := fun q => by
              apply LinearMap.ext; intro v
              change ρ x (ρ q v) = ρ q (ρ x v)
              rw [← Module.End.mul_apply, ← Module.End.mul_apply, hcomm_ρ q] }
        obtain ⟨c, hc_map⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 f_int
        have hc : ρ x = c • 1 := by
          have h1 := congr_arg Representation.IntertwiningMap.toLinearMap hc_map
          apply LinearMap.ext; intro v
          have h2 := congr_arg (fun l : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) => l v) h1
          simpa [f_int, Algebra.algebraMap_eq_smul_one] using h2.symm
        have hsq : x * x ∈ skewCongruenceSubgroup d (k + 1) := by
          have hxx := skew_mul_coeff_lt_add hx hx
          intro r hr
          by_cases hrk : r.val + 1 < k
          · rw [hxx r (by omega), hx r hrk, add_zero]
          · have hr_eq : r.val + 1 = k := by omega
            rw [hxx r (by omega), gf2_add_self]
        have hc2 : c ^ 2 = 1 := by
          have h1 : (ρ x) * (ρ x) = 1 := by rw [← map_mul]; exact hρ_ker _ hsq
          rw [hc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul, ← sq] at h1
          have hv : (⟨0, hm_pos⟩ : Fin m) = ⟨0, hm_pos⟩ := rfl
          have h1e := congr_fun (congr_arg (fun f : Module.End ℂ (Fin m → ℂ) => f (fun _ => 1)) h1) ⟨0, hm_pos⟩
          simpa using h1e
        have hpm : c = 1 ∨ c = -1 := by
          have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hc2
          rcases mul_eq_zero.mp hfac with h1 | hm1
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left hm1)
        have hchar : ρ.character x = c * ρ.character 1 := by
          rw [Representation.character, hc, map_smul, smul_eq_mul, ← map_one ρ, ← Representation.character]
        exact ⟨c, hpm, hc, hchar⟩
      -- Every nonprincipal θ has trivial (GF2 d)ˣ-stabilizer (via trace duality on K_k / K_{k+1})
      have hstab_triv : ∀ u₁ u₂ : (GF2 d)ˣ,
          (fun q => ρ.character (skewAction d u₁ q)) = (fun q => ρ.character (skewAction d u₂ q)) →
            u₁ = u₂ := by
        intro u₁ u₂ hu12
        let f_add : GF2 d →+ ZMod 2 :=
          { toFun := fun a =>
              if ρ.character (skewElem d ⟨k - 1, by omega⟩ a) = ρ.character 1 then 0 else 1
            map_zero' := by
              have h0 : skewElem d ⟨k - 1, by omega⟩ 0 = 1 := by
                ext i
                change (if i = ⟨k - 1, by omega⟩ then (0 : GF2 d) else 0) = 0
                simp
              rw [h0]; simp
            map_add' := fun a b => by
              have ha_mem : skewElem d ⟨k - 1, by omega⟩ a ∈ skewCongruenceSubgroup d k :=
                skewElem_mem_K (by show k ≤ k - 1 + 1; omega) a
              have hb_mem : skewElem d ⟨k - 1, by omega⟩ b ∈ skewCongruenceSubgroup d k :=
                skewElem_mem_K (by show k ≤ k - 1 + 1; omega) b
              have hdiff_mem : skewElem d ⟨k - 1, by omega⟩ (a + b) *
                  (skewElem d ⟨k - 1, by omega⟩ a * skewElem d ⟨k - 1, by omega⟩ b)⁻¹ ∈
                  skewCongruenceSubgroup d (k + 1) := by
                rw [skew_mul_inv_mem_K_iff]
                intro r hr
                rw [skew_mul_coeff_lt_add ha_mem hb_mem r (by omega)]
                by_cases hrk : r = ⟨k - 1, by omega⟩
                · rw [hrk]; simp [skewElem]
                · simp [skewElem, hrk]
              have hρ_eq : ρ (skewElem d ⟨k - 1, by omega⟩ (a + b)) =
                  ρ (skewElem d ⟨k - 1, by omega⟩ a) * ρ (skewElem d ⟨k - 1, by omega⟩ b) := by
                have hsplit : skewElem d ⟨k - 1, by omega⟩ (a + b) =
                    (skewElem d ⟨k - 1, by omega⟩ (a + b) *
                      (skewElem d ⟨k - 1, by omega⟩ a * skewElem d ⟨k - 1, by omega⟩ b)⁻¹) *
                    (skewElem d ⟨k - 1, by omega⟩ a * skewElem d ⟨k - 1, by omega⟩ b) := by group
                rw [hsplit, map_mul, hρ_ker _ hdiff_mem, one_mul, map_mul]
              obtain ⟨ca, hca_pm, hca_ρ, hca_ch⟩ := hρ_scalar_k _ ha_mem
              obtain ⟨cb, hcb_pm, hcb_ρ, hcb_ch⟩ := hρ_scalar_k _ hb_mem
              have hcab_ch : ρ.character (skewElem d ⟨k - 1, by omega⟩ (a + b)) =
                  (ca * cb) * ρ.character 1 := by
                rw [Representation.character, hρ_eq, hca_ρ, hcb_ρ, Algebra.smul_mul_assoc,
                  Algebra.mul_smul_comm, mul_one, smul_smul, map_smul, smul_eq_mul,
                  ← map_one ρ, ← Representation.character]
              have hneg_ne : -ρ.character 1 ≠ ρ.character 1 := by
                intro h; apply hθ1_ne
                have : (2 : ℂ) * ρ.character 1 = 0 := by linear_combination -h
                exact (mul_eq_zero.mp this).resolve_left (by norm_num)
              change (if ρ.character (skewElem d ⟨k - 1, by omega⟩ (a + b)) = ρ.character 1 then (0 : ZMod 2) else 1) =
                (if ρ.character (skewElem d ⟨k - 1, by omega⟩ a) = ρ.character 1 then 0 else 1) +
                (if ρ.character (skewElem d ⟨k - 1, by omega⟩ b) = ρ.character 1 then 0 else 1)
              rw [hca_ch, hcb_ch, hcab_ch]
              rcases hca_pm with rfl | rfl <;> rcases hcb_pm with rfl | rfl
              · simp
              · simp only [one_mul, neg_mul, ↓reduceIte, hneg_ne, zero_add]
              · simp only [one_mul, neg_mul, ↓reduceIte, hneg_ne, add_zero]
              · simp only [neg_mul, mul_neg, one_mul, mul_one, neg_neg, ↓reduceIte, hneg_ne]
                decide }
        obtain ⟨b, hb_eq, _⟩ := gf2_dual_trace (d := d) hd0 f_add
        have hb_ne : b ≠ 0 := by
          intro hb0
          obtain ⟨x, hx_mem, hx_ne⟩ := hnt_k
          have hdiff : x * (skewElem d ⟨k - 1, by omega⟩ (x.coeff ⟨k - 1, by omega⟩))⁻¹ ∈
              skewCongruenceSubgroup d (k + 1) := by
            rw [skew_mul_inv_mem_K_iff]
            intro r hr
            by_cases hrk : r = ⟨k - 1, by omega⟩
            · rw [hrk]; simp [skewElem]
            · have hlt : r.val + 1 < k := by
                have : r.val ≠ k - 1 := fun h => hrk (Fin.ext h)
                omega
              simp [skewElem, hrk, hx_mem r hlt]
          have hchar_x : ρ.character x =
              ρ.character (skewElem d ⟨k - 1, by omega⟩ (x.coeff ⟨k - 1, by omega⟩)) := by
            have hsplit : x = (x * (skewElem d ⟨k - 1, by omega⟩ (x.coeff ⟨k - 1, by omega⟩))⁻¹) *
                skewElem d ⟨k - 1, by omega⟩ (x.coeff ⟨k - 1, by omega⟩) := by simp
            calc ρ.character x
                = ρ.character ((x * (skewElem d ⟨k - 1, by omega⟩ (x.coeff ⟨k - 1, by omega⟩))⁻¹) *
                    skewElem d ⟨k - 1, by omega⟩ (x.coeff ⟨k - 1, by omega⟩)) := by rw [← hsplit]
              _ = LinearMap.trace ℂ (Fin m → ℂ)
                    (ρ (x * (skewElem d ⟨k - 1, by omega⟩ (x.coeff ⟨k - 1, by omega⟩))⁻¹) *
                     ρ (skewElem d ⟨k - 1, by omega⟩ (x.coeff ⟨k - 1, by omega⟩))) := by
                  rw [Representation.character, map_mul]
              _ = ρ.character (skewElem d ⟨k - 1, by omega⟩ (x.coeff ⟨k - 1, by omega⟩)) := by
                  rw [hρ_ker _ hdiff, one_mul]; rfl
          have hf0 : f_add (x.coeff ⟨k - 1, by omega⟩) = 0 := by
            rw [hb_eq, hb0, zero_mul, map_zero]
          change (if ρ.character (skewElem d ⟨k - 1, by omega⟩ (x.coeff ⟨k - 1, by omega⟩)) = ρ.character 1
            then (0 : ZMod 2) else 1) = 0 at hf0
          rw [← hchar_x] at hf0
          by_cases hxeq : ρ.character x = ρ.character 1
          · exact hx_ne hxeq
          · simp only [hxeq, ↓reduceIte] at hf0
            exact one_ne_zero hf0
        have hu_eq : ∀ a : GF2 d,
            gf2TraceZ2 d hd0 (((u₁ : GF2 d) ^ (2 ^ k - 1) * b) * a) =
            gf2TraceZ2 d hd0 (((u₂ : GF2 d) ^ (2 ^ k - 1) * b) * a) := by
          intro a
          have h1 : skewAction d u₁ (skewElem d ⟨k - 1, by omega⟩ a) =
              skewElem d ⟨k - 1, by omega⟩ ((u₁ : GF2 d) ^ (2 ^ k - 1) * a) := by
            ext m
            change (u₁ : GF2 d) ^ (2 ^ (m.val + 1) - 1) * (if m = ⟨k - 1, by omega⟩ then a else 0) =
              if m = ⟨k - 1, by omega⟩ then (u₁ : GF2 d) ^ (2 ^ k - 1) * a else 0
            split_ifs with hm
            · subst hm; simp [show k - 1 + 1 = k by omega]
            · simp
          have h2 : skewAction d u₂ (skewElem d ⟨k - 1, by omega⟩ a) =
              skewElem d ⟨k - 1, by omega⟩ ((u₂ : GF2 d) ^ (2 ^ k - 1) * a) := by
            ext m
            change (u₂ : GF2 d) ^ (2 ^ (m.val + 1) - 1) * (if m = ⟨k - 1, by omega⟩ then a else 0) =
              if m = ⟨k - 1, by omega⟩ then (u₂ : GF2 d) ^ (2 ^ k - 1) * a else 0
            split_ifs with hm
            · subst hm; simp [show k - 1 + 1 = k by omega]
            · simp
          have hch := congr_fun hu12 (skewElem d ⟨k - 1, by omega⟩ a)
          rw [h1, h2] at hch
          have hf_eq : f_add ((u₁ : GF2 d) ^ (2 ^ k - 1) * a) = f_add ((u₂ : GF2 d) ^ (2 ^ k - 1) * a) := by
            change (if ρ.character _ = ρ.character 1 then (0 : ZMod 2) else 1) =
              (if ρ.character _ = ρ.character 1 then 0 else 1)
            rw [hch]
          rw [hb_eq, hb_eq] at hf_eq
          have heq1 : b * ((u₁ : GF2 d) ^ (2 ^ k - 1) * a) = ((u₁ : GF2 d) ^ (2 ^ k - 1) * b) * a := by ring
          have heq2 : b * ((u₂ : GF2 d) ^ (2 ^ k - 1) * a) = ((u₂ : GF2 d) ^ (2 ^ k - 1) * b) * a := by ring
          rw [← heq1, ← heq2]
          exact hf_eq
        obtain ⟨_, _, huniq'⟩ := gf2_dual_trace (d := d) hd0
          { toFun := fun a => gf2TraceZ2 d hd0 (((u₁ : GF2 d) ^ (2 ^ k - 1) * b) * a)
            map_zero' := by simp
            map_add' := fun x y => by rw [mul_add, map_add] }
        have hb12 : (u₁ : GF2 d) ^ (2 ^ k - 1) * b = (u₂ : GF2 d) ^ (2 ^ k - 1) * b :=
          (huniq' _ (fun _ => rfl)).trans (huniq' _ hu_eq).symm
        have hp12 : (u₁ : GF2 d) ^ (2 ^ k - 1) = (u₂ : GF2 d) ^ (2 ^ k - 1) :=
          mul_right_cancel₀ hb_ne hb12
        exact (gf2_pow_mersenne_bijective hd_prime hk1 (by omega)).1 (Units.ext (by simpa using hp12))
      -- Rewrite χ(inl g) = e * ∑ u : (GF2 d)ˣ, ρ.character (skewAction d u g)
      have hO_eq : O = Finset.univ.image (fun u : (GF2 d)ˣ => fun q => ρ.character (skewAction d u q)) := by
        ext ψ
        rw [hO, Finset.mem_image]
        constructor
        · rintro ⟨u, rfl⟩; exact ⟨u, Finset.mem_univ u, rfl⟩
        · rintro ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
      rw [hsum g, hO_eq, Finset.sum_image (fun x _ y _ h => hstab_triv x y h)]
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_
      -- Split on whether g ∈ K_{k+1}, g ∈ K_k \ K_{k+1}, or g ∉ K_k
      by_cases hg_succ : g ∈ skewCongruenceSubgroup d (k + 1)
      · have hconst : ∀ u : (GF2 d)ˣ, ρ.character (skewAction d u g) = ρ.character 1 :=
          fun u => hker_succ _ (skewAction_mem_K u hg_succ)
        simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.card_eq_fintype_card, hcardU]
        refine mul_ne_zero ?_ hθ1_ne
        exact Nat.cast_ne_zero.mpr (by
          have : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd3
          omega)
      · by_cases hg_k : g ∈ skewCongruenceSubgroup d k
        · -- Every term is (±1) * ρ.character 1, odd count 2^d - 1
          have hsign : ∀ u : (GF2 d)ˣ, ∃ c : ℂ, (c = 1 ∨ c = -1) ∧
              ρ.character (skewAction d u g) = c * ρ.character 1 := by
            intro u
            obtain ⟨c, hpm, _, hch⟩ := hρ_scalar_k _ (skewAction_mem_K u hg_k)
            exact ⟨c, hpm, hch⟩
          choose cf hcf_pm hcf_eq using hsign
          simp_rw [hcf_eq, ← Finset.sum_mul]
          refine mul_ne_zero ?_ hθ1_ne
          apply sum_pm_one_odd_ne_zero
          · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcardU]; exact hoddU
          · intro u _; exact hcf_pm u
        · -- g ∉ K_k, so k ≥ 2 (since K_1 = ⊤) and g ∈ K_i \ K_{i+1} for some 1 ≤ i < k
          have hk2 : 2 ≤ k := by
            by_contra hk1'
            have hkeq : k = 1 := by omega
            subst hkeq
            exact hg_k (by rw [skewCongruenceSubgroup_one]; trivial)
          obtain ⟨hHO1, hHO2⟩ := hHO d hd_prime hd3
          obtain ⟨c₀, hc₀⟩ := hHO2 k hk2 hkd ρ.character ⟨m, ρ, hρ_irr, rfl⟩ hker_succ hnt_k
          -- Reindex sum by u ↦ c₀ * u
          have hreindex : (∑ u : (GF2 d)ˣ, ρ.character (skewAction d u g)) =
              ∑ u : (GF2 d)ˣ, ρ.character (skewAction d c₀ (skewAction d u g)) := by
            refine (Fintype.sum_equiv (Equiv.mulLeft c₀) _ _ fun u => ?_).symm
            change ρ.character (skewAction d c₀ (skewAction d u g)) =
              ρ.character (skewAction d (c₀ * u) g)
            rw [map_mul, MulAut.mul_apply]
          rw [hreindex]
          -- Leading depth i of g (1 ≤ i < k)
          have hex_i : ∃ r : ℕ, ∃ hr : r < d - 1, r + 1 < k ∧ g.coeff ⟨r, hr⟩ ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hg_k (fun m hm => hall m.val m.isLt hm)
          let r0 := Nat.find hex_i
          obtain ⟨hr0_lt, hr0_k, hg_ne⟩ := Nat.find_spec hex_i
          let i : ℕ := r0 + 1
          have hi1 : 1 ≤ i := by omega
          have hik : i < k := by omega
          have hg_Ki : g ∈ skewCongruenceSubgroup d i := by
            intro r hr
            by_contra hne
            exact Nat.find_min hex_i (by omega : r.val < r0) ⟨r.isLt, by omega, hne⟩
          have hg_not_Ki1 : g ∉ skewCongruenceSubgroup d (i + 1) := by
            intro hmem
            exact hg_ne (hmem ⟨r0, hr0_lt⟩ (by show r0 + 1 < i + 1; omega))
          obtain ⟨c, u_bin, q₀, hu_bin_H, hu_bin_Ki, hu_bin_nKi1, hconj_g⟩ :=
            hHO1 i hi1 (by omega) g hg_Ki hg_not_Ki1
          -- Show u = c⁻¹ is the UNIQUE term with ρ.character (c₀ • (u • g)) ≠ 0
          have hsurvive : ρ.character (skewAction d c₀ (skewAction d c⁻¹ g)) ≠ 0 := by
            rw [hc₀]
            refine ⟨skewAction d c⁻¹ q₀, ?_⟩
            have hact_conj : skewAction d c⁻¹ q₀ * skewAction d c⁻¹ g * (skewAction d c⁻¹ q₀)⁻¹ =
                u_bin := by
              rw [← map_inv, ← map_mul, ← map_mul, hconj_g, ← MulAut.mul_apply, ← map_mul,
                inv_mul_cancel, map_one, MulAut.one_apply]
            rw [hact_conj]
            exact Subgroup.mem_sup_left hu_bin_H
          have hvanish_other : ∀ u : (GF2 d)ˣ, u ≠ c⁻¹ →
              ρ.character (skewAction d c₀ (skewAction d u g)) = 0 := by
            intro u hune
            by_contra hnz
            obtain ⟨q, hq_mem⟩ := (hc₀ _).mp hnz
            -- Any element of H ⊔ K_k has coefficient at index r0 in {0, 1}
            have hcoeff_bin : ∀ y ∈ skewBinarySubgroup d ⊔ skewCongruenceSubgroup d k,
                y.coeff ⟨r0, hr0_lt⟩ = 0 ∨ y.coeff ⟨r0, hr0_lt⟩ = 1 := by
              intro y hy
              have hy' : y ∈ ((skewBinarySubgroup d ⊔ skewCongruenceSubgroup d k : Subgroup _) : Set _) := hy
              rw [Subgroup.mul_normal (skewBinarySubgroup d) (skewCongruenceSubgroup d k)] at hy'
              rcases hy' with ⟨h, hh, z, hz, rfl⟩
              have hh1 : h ∈ skewCongruenceSubgroup d 1 := by rw [skewCongruenceSubgroup_one]; trivial
              have hhz : (h * z).coeff ⟨r0, hr0_lt⟩ = h.coeff ⟨r0, hr0_lt⟩ + z.coeff ⟨r0, hr0_lt⟩ :=
                skew_mul_coeff_lt_add hh1 hz ⟨r0, hr0_lt⟩ (by show r0 + 1 < 1 + k; omega)
              rw [hhz, hz ⟨r0, hr0_lt⟩ hr0_k, add_zero]
              exact hh ⟨r0, hr0_lt⟩
            -- Q-conjugation preserves the leading coefficient at index r0 = i - 1
            have hlead_eq : (q * skewAction d u g * q⁻¹).coeff ⟨r0, hr0_lt⟩ =
                (skewAction d u g).coeff ⟨r0, hr0_lt⟩ :=
              skew_conj_coeff_eq (skewAction_mem_K u hg_Ki) q ⟨r0, hr0_lt⟩ (by show r0 + 1 ≤ i; omega)
            have hu_coeff_bin := hcoeff_bin _ hq_mem
            rw [hlead_eq] at hu_coeff_bin
            have hu_coeff_ne : (skewAction d u g).coeff ⟨r0, hr0_lt⟩ ≠ 0 := by
              change (u : GF2 d) ^ (2 ^ i - 1) * g.coeff ⟨r0, hr0_lt⟩ ≠ 0
              exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero u)) hg_ne
            have hu_coeff_one : (u : GF2 d) ^ (2 ^ i - 1) * g.coeff ⟨r0, hr0_lt⟩ = 1 :=
              hu_coeff_bin.resolve_left hu_coeff_ne
            -- Similarly for u = c⁻¹, leading coeff of c⁻¹ • g equals leading coeff of u_bin, which is 1!
            have hc_coeff_one : ((c⁻¹ : (GF2 d)ˣ) : GF2 d) ^ (2 ^ i - 1) * g.coeff ⟨r0, hr0_lt⟩ = 1 := by
              have hlead_c : (q₀ * g * q₀⁻¹).coeff ⟨r0, hr0_lt⟩ = g.coeff ⟨r0, hr0_lt⟩ :=
                skew_conj_coeff_eq hg_Ki q₀ ⟨r0, hr0_lt⟩ (by show r0 + 1 ≤ i; omega)
              have hu_bin_ne : u_bin.coeff ⟨r0, hr0_lt⟩ ≠ 0 := by
                intro h0
                apply hu_bin_nKi1
                intro m hm
                by_cases hmi : m.val + 1 < i
                · exact hu_bin_Ki m hmi
                · have hmlt : m.val < d - 1 := m.isLt
                  have hmeq : m = ⟨r0, hr0_lt⟩ := Fin.ext (show m.val = r0 by omega)
                  rw [hmeq, h0]
              have hu_bin_one : u_bin.coeff ⟨r0, hr0_lt⟩ = 1 :=
                (hu_bin_H ⟨r0, hr0_lt⟩).resolve_left hu_bin_ne
              have hg_c : g.coeff ⟨r0, hr0_lt⟩ = (c : GF2 d) ^ (2 ^ i - 1) * 1 := by
                rw [← hlead_c, hconj_g]
                change (c : GF2 d) ^ (2 ^ i - 1) * u_bin.coeff ⟨r0, hr0_lt⟩ = _
                rw [hu_bin_one]
              rw [hg_c, mul_one, ← mul_pow, Units.inv_mul, one_pow]
            have hpow_eq : (u : GF2 d) ^ (2 ^ i - 1) = ((c⁻¹ : (GF2 d)ˣ) : GF2 d) ^ (2 ^ i - 1) :=
              mul_right_cancel₀ hg_ne (hu_coeff_one.trans hc_coeff_one.symm)
            have hueq : u = c⁻¹ :=
              (gf2_pow_mersenne_bijective hd_prime hi1 (by omega)).1 (Units.ext (by simpa using hpow_eq))
            exact hune hueq
          rw [Finset.sum_eq_single c⁻¹ (fun u _ hne => hvanish_other u hne)
            (fun h => absurd (Finset.mem_univ c⁻¹) h)]
          exact hsurvive
  -- Step 3: Conclude by frobenius_maxCharZeros_eq
  have hmax := frobenius_maxCharZeros_eq (skewAction d) hfpf hnonvan hex_nonlin
  rw [hcardU] at hmax
  omega

end MoretoZeros.Proofs
