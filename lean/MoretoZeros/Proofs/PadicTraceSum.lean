module

/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
public import MoretoZeros.Defs.Families
public import MoretoZeros.Proofs.QuadSum
public import MoretoZeros.Proofs.Part2aSuzuki
public import Mathlib.RingTheory.WittVector.Identities
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# 2-Adic Ring `R / 2^n R` Trace Duality and Cosine-Sum Non-Vanishing (Theorem 1.2(b) Core)

Self-contained arithmetic and character-sum engine for `RingR2 n = TruncatedWittVector 2 n (GF2 5)`:
1. Explicit Witt-vector arithmetic (`wittDivTwo`, `2^k`-factorization, unit criterion `coeff 0 ≠ 0`,
   exact kernel `{a : 2 * a = 0}` of order `32`, additive isomorphism `RingR2 n ≃+ (Fin 5 → ZMod (2^n))`).
2. Frobenius trace `wittTrace`, `wittTraceZ2`, and `ringR2Trace n : RingR2 n →+ ZMod (2^n)` with
   unimodularity (`ringR2_dual_trace`) and character classification (`ringR2_char_eq_trace_exp`).
3. Quadratic-form parity (`C(U) ∈ {6, 10}`, `C(U) ≡ 2 mod 4`) via `quad_sum_sq_general` from
   `QuadSum.lean` on `V = ker(Tr_{𝔽_{32}/𝔽_2})`, `∑ T_u^2 = 0` in `ZMod 16` (`A(U)` odd),
   `t' = 3` via `irrational_sqrt_two`, and `t' ≥ 4` via `Polynomial.cyclotomic.irreducible_rat`.
-/

namespace MoretoZeros.Proofs

open MoretoZeros

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

noncomputable instance instFintypeRingR2 (n : ℕ) : Fintype (RingR2 n) :=
  Fintype.ofEquiv (Fin n → GF2 5)
    { toFun := TruncatedWittVector.mk 2
      invFun := fun x i => x.coeff i
      left_inv := fun f => funext (TruncatedWittVector.coeff_mk f)
      right_inv := TruncatedWittVector.mk_coeff }

/-! ### Part 1: Witt-Vector Arithmetic on `𝕎 (GF2 5)` and `RingR2 n` -/

lemma witt_neg_coeff_zero {R : Type*} [CommRing R] (x : WittVector 2 R) :
    (-x).coeff 0 = -(x.coeff 0) :=
  map_neg (WittVector.constantCoeff (p := 2) (R := R)) x

lemma witt_sub_coeff_zero {R : Type*} [CommRing R] (x y : WittVector 2 R) :
    (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (WittVector.constantCoeff (p := 2) (R := R)) x y

lemma witt_natCast_coeff_zero {R : Type*} [CommRing R] (m : ℕ) :
    ((m : WittVector 2 R)).coeff 0 = (m : R) :=
  map_natCast (WittVector.constantCoeff (p := 2) (R := R)) m

lemma witt_sum_coeff_zero {α R : Type*} [CommRing R] (s : Finset α) (f : α → WittVector 2 R) :
    (∑ a ∈ s, f a).coeff 0 = ∑ a ∈ s, (f a).coeff 0 :=
  map_sum (WittVector.constantCoeff (p := 2) (R := R)) f s

lemma gf2_5_pow_32 (x : GF2 5) : x ^ 32 = x :=
  gf2_pow_card (d := 5) (by norm_num) x

lemma gf2_5_pow_16_sq (x : GF2 5) : (x ^ 16) ^ 2 = x := by
  rw [← pow_mul]; norm_num; exact gf2_5_pow_32 x

lemma ringR2_card (n : ℕ) : Nat.card (RingR2 n) = 2 ^ (5 * n) := by
  let e : RingR2 n ≃ (Fin n → GF2 5) :=
    { toFun := fun x i => x.coeff i
      invFun := TruncatedWittVector.mk 2
      left_inv := TruncatedWittVector.mk_coeff
      right_inv := fun f => funext (TruncatedWittVector.coeff_mk f) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    gf2_fintype_card (d := 5) (by norm_num), ← pow_mul]

/-- Explicit division by `2` on `𝕎 (GF2 5)` for elements with `coeff 0 = 0`. -/
noncomputable def wittDivTwo (x : WittVector 2 (GF2 5)) : WittVector 2 (GF2 5) :=
  WittVector.mk 2 (fun i => (x.coeff (i + 1)) ^ 16)

lemma wittDivTwo_mul_two {x : WittVector 2 (GF2 5)} (h0 : x.coeff 0 = 0) :
    wittDivTwo x * 2 = x := by
  ext i
  cases i with
  | zero =>
    rw [show (2 : WittVector 2 (GF2 5)) = ((2 : ℕ) : WittVector 2 (GF2 5)) by norm_num,
      WittVector.mul_charP_coeff_zero, h0]
  | succ i =>
    rw [show (2 : WittVector 2 (GF2 5)) = ((2 : ℕ) : WittVector 2 (GF2 5)) by norm_num,
      WittVector.mul_charP_coeff_succ]
    exact gf2_5_pow_16_sq (x.coeff (i + 1))

lemma witt_exists_mul_two_pow_of_coeff_zero {x : WittVector 2 (GF2 5)} {k : ℕ}
    (hk : ∀ i < k, x.coeff i = 0) :
    ∃ u : WittVector 2 (GF2 5), x = u * 2 ^ k := by
  induction k generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    have h0 : x.coeff 0 = 0 := hk 0 (Nat.zero_lt_succ k)
    have hdiv : ∀ i < k, (wittDivTwo x).coeff i = 0 := by
      intro i hi
      change (x.coeff (i + 1)) ^ 16 = 0
      rw [hk (i + 1) (by omega), zero_pow (by norm_num)]
    obtain ⟨u, hu⟩ := ih hdiv
    refine ⟨u, ?_⟩
    calc x = wittDivTwo x * 2 := (wittDivTwo_mul_two h0).symm
      _ = (u * 2 ^ k) * 2 := by rw [hu]
      _ = u * 2 ^ (k + 1) := by rw [pow_succ, mul_assoc]

lemma ringR2_two_pow_eq_zero (n : ℕ) : ((2 : RingR2 n) ^ n) = 0 := by
  have h1 : ((2 : RingR2 n) ^ n) = WittVector.truncate n ((2 : WittVector 2 (GF2 5)) ^ n) := by
    rw [map_pow, map_ofNat]
  rw [h1]
  ext i
  rw [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate]
  have hcast : ((2 : WittVector 2 (GF2 5)) ^ n) =
      (1 : WittVector 2 (GF2 5)) * ((2 : ℕ) : WittVector 2 (GF2 5)) ^ n := by
    simp
  rw [hcast]
  exact WittVector.mul_pow_charP_coeff_zero 1 i.isLt

lemma ringR2_two_pow_nsmul (n : ℕ) (x : RingR2 n) : (2 ^ n) • x = 0 := by
  rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ringR2_two_pow_eq_zero, zero_mul]

/-- Exact characterization of `2 * a = 0` in `RingR2 n`:
`2 * a = 0 ↔ ∀ i : Fin n, i.val + 1 < n → a.coeff i = 0`. -/
lemma ringR2_two_mul_eq_zero_iff {n : ℕ} (a : RingR2 n) :
    2 * a = 0 ↔ ∀ i : Fin n, i.val + 1 < n → a.coeff i = 0 := by
  obtain ⟨x, rfl⟩ := WittVector.truncateFun_surjective (p := 2) (n := n) (R := GF2 5) a
  have htrunc : WittVector.truncateFun n x = WittVector.truncate n x := rfl
  rw [htrunc]
  have h2mul : (2 : RingR2 n) * WittVector.truncate n x =
      WittVector.truncate n (x * ((2 : ℕ) : WittVector 2 (GF2 5))) := by
    rw [map_mul, map_natCast, mul_comm]; norm_num
  rw [h2mul]
  constructor
  · intro h i hi
    have hci := congr_arg (fun y : RingR2 n => y.coeff ⟨i.val + 1, hi⟩) h
    rw [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate, WittVector.mul_charP_coeff_succ] at hci
    rw [WittVector.coeff_truncate]
    exact eq_zero_of_pow_eq_zero hci
  · intro h
    ext j
    rw [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate]
    cases hj : j.val with
    | zero => exact WittVector.mul_charP_coeff_zero x
    | succ k =>
      rw [WittVector.mul_charP_coeff_succ]
      have hk : k + 1 < n := hj ▸ j.isLt
      have h0 : x.coeff k = 0 := by
        have := h ⟨k, by omega⟩ hk
        rwa [WittVector.coeff_truncate] at this
      rw [h0, zero_pow (by norm_num)]

/-- `a.coeff 0 = 0` in `RingR2 n` iff `a` is divisible by `2`. -/
lemma ringR2_coeff_zero_eq_zero_iff_two_mul {n : ℕ} (hn : 1 ≤ n) (a : RingR2 n) :
    a.coeff ⟨0, by omega⟩ = 0 ↔ ∃ b : RingR2 n, 2 * b = a := by
  obtain ⟨x, rfl⟩ := WittVector.truncateFun_surjective (p := 2) (n := n) (R := GF2 5) a
  have htrunc : WittVector.truncateFun n x = WittVector.truncate n x := rfl
  rw [htrunc, WittVector.coeff_truncate]
  constructor
  · intro h0
    refine ⟨WittVector.truncate n (wittDivTwo x), ?_⟩
    calc (2 : RingR2 n) * WittVector.truncate n (wittDivTwo x)
        = WittVector.truncate n (wittDivTwo x * 2) := by
          rw [map_mul, map_ofNat, mul_comm]
      _ = WittVector.truncate n x := by rw [wittDivTwo_mul_two h0]
  · rintro ⟨b, hb⟩
    obtain ⟨y, rfl⟩ := WittVector.truncateFun_surjective (p := 2) (n := n) (R := GF2 5) b
    have hb' : WittVector.truncate n (y * ((2 : ℕ) : WittVector 2 (GF2 5))) = WittVector.truncate n x := by
      rw [map_mul, map_natCast, mul_comm]; exact hb
    have h0 := congr_arg (fun z : RingR2 n => z.coeff ⟨0, by omega⟩) hb'
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.mul_charP_coeff_zero] at h0
    exact h0.symm

/-- Any `r ∈ RingR2 n` (`n ≥ 1`) with `r.coeff 0 ≠ 0` is a unit in `RingR2 n`. -/
lemma ringR2_isUnit_of_coeff_zero_ne_zero {n : ℕ} (hn : 1 ≤ n) {r : RingR2 n}
    (hr : r.coeff ⟨0, by omega⟩ ≠ 0) : IsUnit r := by
  have hinj : Function.Injective (fun x : RingR2 n => r * x) := by
    intro x y hxy
    dsimp only at hxy
    have hdiff : r * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
    by_contra hne
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨rx, hrx⟩ := WittVector.truncateFun_surjective (p := 2) (n := n) (R := GF2 5) r
    obtain ⟨dx, hdx⟩ := WittVector.truncateFun_surjective (p := 2) (n := n) (R := GF2 5) (x - y)
    have hrx' : WittVector.truncate n rx = r := hrx
    have hdx' : WittVector.truncate n dx = x - y := hdx
    have hex_nz : ∃ k : ℕ, k < n ∧ dx.coeff k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hsub_ne
      rw [← hdx']
      ext i
      rw [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate]
      exact hall i.val i.isLt
    classical
    let k := Nat.find hex_nz
    obtain ⟨hkn, hdk_ne⟩ := Nat.find_spec hex_nz
    have hlt_zero : ∀ i < k, dx.coeff i = 0 := by
      intro i hi
      by_contra hne_i
      exact Nat.find_min hex_nz hi ⟨lt_trans hi hkn, hne_i⟩
    obtain ⟨u, hu⟩ := witt_exists_mul_two_pow_of_coeff_zero hlt_zero
    have hu0 : u.coeff 0 ≠ 0 := by
      intro hu0
      have hck : dx.coeff k = (u.coeff 0) ^ (2 ^ k) := by
        rw [hu]
        have := WittVector.mul_pow_charP_coeff_succ (p := 2) u (m := 0) (n := k)
        simpa using this
      rw [hu0, zero_pow (pow_ne_zero k (by norm_num))] at hck
      exact hdk_ne hck
    have hrx0 : rx.coeff 0 ≠ 0 := by
      have : r.coeff ⟨0, by omega⟩ = rx.coeff 0 := by rw [← hrx', WittVector.coeff_truncate]
      rwa [← this]
    have hprod_k : (rx * dx).coeff k = (rx.coeff 0 * u.coeff 0) ^ (2 ^ k) := by
      rw [hu, ← mul_assoc]
      have := WittVector.mul_pow_charP_coeff_succ (p := 2) (rx * u) (m := 0) (n := k)
      simpa [WittVector.mul_coeff_zero] using this
    have hprod_zero : (rx * dx).coeff k = 0 := by
      have htr : WittVector.truncate n (rx * dx) = 0 := by
        rw [map_mul, hrx', hdx', hdiff]
      have := congr_arg (fun z : RingR2 n => z.coeff ⟨k, hkn⟩) htr
      rwa [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate] at this
    rw [hprod_k] at hprod_zero
    exact mul_ne_zero hrx0 hu0 (eq_zero_of_pow_eq_zero hprod_zero)
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hinj 1
  exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩

lemma ringR2_coeff_zero_c62 {n : ℕ} (hn : 1 ≤ n) (ε : ℤˣ) (u : (GF2 5)ˣ) :
    (c62ToRingR2 n (ε, u)).coeff ⟨0, by omega⟩ = (u : GF2 5) := by
  have heps : (ε : ℤ) = 1 ∨ (ε : ℤ) = -1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rcases heps with h1 | hm1
  · have hpos : c62ToRingR2 n (ε, u) = WittVector.truncate n (WittVector.teichmuller 2 (u : GF2 5)) := by
      simp [c62ToRingR2, h1]
    rw [hpos, WittVector.coeff_truncate, WittVector.teichmuller_coeff_zero]
  · have hneg : c62ToRingR2 n (ε, u) = WittVector.truncate n (-(WittVector.teichmuller 2 (u : GF2 5))) := by
      simp [c62ToRingR2, hm1]
    rw [hneg, WittVector.coeff_truncate, witt_neg_coeff_zero, WittVector.teichmuller_coeff_zero, gf2_neg_eq]

/-- Exact additive isomorphism `RingR2 n ≃+ (Fin 5 → ZMod (2 ^ n))`. -/
noncomputable def ringR2AddEquiv (n : ℕ) : (Fin 5 → ZMod (2 ^ n)) ≃+ RingR2 n := by
  have hfin : Module.finrank (ZMod 2) (GF2 5) = 5 := GaloisField.finrank 2 (by norm_num : (5 : ℕ) ≠ 0)
  let b : Module.Basis (Fin 5) (ZMod 2) (GF2 5) :=
    (Module.finBasis (ZMod 2) (GF2 5)).reindex (finCongr hfin)
  let toFun : (Fin 5 → ZMod (2 ^ n)) →+ RingR2 n :=
    { toFun := fun c => ∑ i : Fin 5, ((c i).val : RingR2 n) *
        WittVector.truncate n (WittVector.teichmuller 2 (b i))
      map_zero' := by simp
      map_add' := fun c₁ c₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← add_mul]
        congr 1
        have hcast : ∀ x y : ZMod (2 ^ n), ((x + y).val : RingR2 n) = (x.val : RingR2 n) + (y.val : RingR2 n) := by
          intro x y
          have hmod : (x + y).val = (x.val + y.val) % 2 ^ n := ZMod.val_add x y
          have hdiv : x.val + y.val = 2 ^ n * ((x.val + y.val) / 2 ^ n) + (x.val + y.val) % 2 ^ n :=
            (Nat.div_add_mod _ _).symm
          have hcast_eq := congr_arg (Nat.cast (R := RingR2 n)) hdiv
          push_cast at hcast_eq
          rw [ringR2_two_pow_eq_zero, zero_mul, zero_add] at hcast_eq
          rw [hmod, ← hcast_eq]
        exact hcast (c₁ i) (c₂ i) }
  have hinj : Function.Injective toFun := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    have hex_nz : ∃ i : Fin 5, (c i).val ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact (ZMod.val_eq_zero (c i)).mp (hall i)
    have hex_k : ∃ k : ℕ, k < n ∧ ∃ i : Fin 5, ¬ (2 ^ (k + 1) ∣ (c i).val) := by
      obtain ⟨i, hi⟩ := hex_nz
      have hlt : (c i).val < 2 ^ n := ZMod.val_lt (c i)
      have hndvd : ¬ (2 ^ n ∣ (c i).val) := fun h => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi) h; omega
      have hex_m : ∃ m : ℕ, ¬ (2 ^ m ∣ (c i).val) := ⟨n, hndvd⟩
      classical
      let m := Nat.find hex_m
      have hm_spec : ¬ (2 ^ m ∣ (c i).val) := Nat.find_spec hex_m
      have hm_le : m ≤ n := Nat.find_min' hex_m hndvd
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, pow_zero] at hm_spec
        exact hm_spec (one_dvd _)
      exact ⟨m - 1, by omega, i, by rwa [show m - 1 + 1 = m by omega]⟩
    classical
    let k := Nat.find hex_k
    obtain ⟨hkn, i₀, hi₀⟩ := Nat.find_spec hex_k
    have hdvd_all : ∀ i : Fin 5, 2 ^ k ∣ (c i).val := by
      intro i
      by_cases hk0 : k = 0
      · rw [hk0, pow_zero]; exact one_dvd _
      · by_contra hndvd
        have hlt_k : k - 1 < k := by omega
        have hmin := Nat.find_min hex_k hlt_k
        exact hmin ⟨by omega, i, by rwa [show k - 1 + 1 = k by omega]⟩
    let q : Fin 5 → ℕ := fun i => (c i).val / 2 ^ k
    have hcq : ∀ i : Fin 5, (c i).val = q i * 2 ^ k := fun i =>
      (Nat.div_mul_cancel (hdvd_all i)).symm
    let S : WittVector 2 (GF2 5) := ∑ i : Fin 5, (q i : WittVector 2 (GF2 5)) * WittVector.teichmuller 2 (b i)
    have htrS : WittVector.truncate n (S * ((2 : ℕ) : WittVector 2 (GF2 5)) ^ k) = 0 := by
      rw [← hc]
      change WittVector.truncate n (S * ((2 : ℕ) : WittVector 2 (GF2 5)) ^ k) =
        ∑ i : Fin 5, ((c i).val : RingR2 n) * WittVector.truncate n (WittVector.teichmuller 2 (b i))
      simp only [S, Finset.sum_mul, map_sum, map_mul, map_pow, map_natCast]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcq i]; push_cast; ring
    have hSk : (S * ((2 : ℕ) : WittVector 2 (GF2 5)) ^ k).coeff k = 0 := by
      have := congr_arg (fun z : RingR2 n => z.coeff ⟨k, hkn⟩) htrS
      rwa [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate] at this
    have hS0_pow : (S.coeff 0) ^ (2 ^ k) = 0 := by
      have := WittVector.mul_pow_charP_coeff_succ (p := 2) S (m := 0) (n := k)
      rw [zero_add] at this
      rw [← this, hSk]
    have hS0 : S.coeff 0 = 0 := eq_zero_of_pow_eq_zero hS0_pow
    have hS0_eq : S.coeff 0 = ∑ i : Fin 5, ((q i : ZMod 2) • b i) := by
      rw [witt_sum_coeff_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, witt_natCast_coeff_zero,
        Algebra.smul_def, map_natCast]
    rw [hS0_eq] at hS0
    have hqi0 : (q i₀ : ZMod 2) = 0 :=
      (Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => (q i : ZMod 2)) hS0) i₀
    have h2dvd_q : 2 ∣ q i₀ := (ZMod.natCast_eq_zero_iff (q i₀) 2).mp hqi0
    apply hi₀
    rw [hcq i₀, pow_succ]
    rcases h2dvd_q with ⟨r, hr⟩
    exact ⟨r, by rw [hr]; ring⟩
  have hcard : Fintype.card (Fin 5 → ZMod (2 ^ n)) = Fintype.card (RingR2 n) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← Nat.card_eq_fintype_card, ringR2_card,
      ← pow_mul, mul_comm]
  exact AddEquiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, hcard⟩)

/-! ### Part 2: Witt Frobenius Trace `ringR2Trace n` and Unimodularity -/

/-- Frobenius trace `Tr(x) = ∑_{j=0}^4 φ^j(x)` on `𝕎 (GF2 5)`. -/
noncomputable def wittTrace (x : WittVector 2 (GF2 5)) : WittVector 2 (GF2 5) :=
  ∑ j : Fin 5, (WittVector.frobenius (p := 2) (R := GF2 5)^[j.val]) x

lemma wittTrace_add (x y : WittVector 2 (GF2 5)) :
    wittTrace (x + y) = wittTrace x + wittTrace y := by
  simp only [wittTrace, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  induction j.val with
  | zero => simp
  | succ m ih => simp [Function.iterate_succ_apply', ih, map_add]

lemma wittTrace_zero : wittTrace 0 = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  induction j.val with
  | zero => rfl
  | succ m ih => simp [Function.iterate_succ_apply', ih, map_zero]

lemma wittTrace_mul_nat (m : ℕ) (x : WittVector 2 (GF2 5)) :
    wittTrace (x * m) = wittTrace x * m := by
  simp only [wittTrace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  induction j.val with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', ih, map_mul, map_natCast]

lemma witt_frobenius_iter_coeff (x : WittVector 2 (GF2 5)) (j k : ℕ) :
    ((WittVector.frobenius (p := 2) (R := GF2 5)^[j]) x).coeff k = x.coeff k ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

lemma witt_frobenius_five (x : WittVector 2 (GF2 5)) :
    (WittVector.frobenius (p := 2) (R := GF2 5)^[5]) x = x := by
  ext k
  rw [witt_frobenius_iter_coeff]
  exact gf2_5_pow_32 _

lemma wittTrace_frobenius (x : WittVector 2 (GF2 5)) :
    WittVector.frobenius (wittTrace x) = wittTrace x := by
  simp only [wittTrace, map_sum]
  let shift : Fin 5 ≃ Fin 5 :=
    { toFun := fun i => ⟨(i.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩
      invFun := fun i => ⟨(i.val + 4) % 5, Nat.mod_lt _ (by norm_num)⟩
      left_inv := fun i => by fin_cases i <;> decide
      right_inv := fun i => by fin_cases i <;> decide }
  refine Fintype.sum_equiv shift _ _ fun i => ?_
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · exact witt_frobenius_five x

lemma wittTrace_coeff_zero_or_one (x : WittVector 2 (GF2 5)) (k : ℕ) :
    (wittTrace x).coeff k = 0 ∨ (wittTrace x).coeff k = 1 := by
  have hsq : ((wittTrace x).coeff k) ^ 2 = (wittTrace x).coeff k := by
    rw [← WittVector.coeff_frobenius_charP, wittTrace_frobenius]
  have hfac : (wittTrace x).coeff k * ((wittTrace x).coeff k - 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Lift `wittTrace x` into `𝕎 (ZMod 2)` via its binary coefficients. -/
noncomputable def wittTraceZ2 (x : WittVector 2 (GF2 5)) : WittVector 2 (ZMod 2) :=
  WittVector.mk 2 (fun k => if (wittTrace x).coeff k = 0 then 0 else 1)

lemma witt_map_wittTraceZ2 (x : WittVector 2 (GF2 5)) :
    WittVector.map (algebraMap (ZMod 2) (GF2 5)) (wittTraceZ2 x) = wittTrace x := by
  ext k
  rw [WittVector.map_coeff]
  change algebraMap (ZMod 2) (GF2 5) (if (wittTrace x).coeff k = 0 then 0 else 1) = (wittTrace x).coeff k
  rcases wittTrace_coeff_zero_or_one x k with h0 | h1
  · simp [h0]
  · simp [h1]

lemma witt_map_injective :
    Function.Injective (WittVector.map (p := 2) (algebraMap (ZMod 2) (GF2 5))) := by
  intro x y hxy
  ext k
  have hk := congr_arg (fun z : WittVector 2 (GF2 5) => z.coeff k) hxy
  rw [WittVector.map_coeff, WittVector.map_coeff] at hk
  exact (algebraMap (ZMod 2) (GF2 5)).injective hk

lemma wittTraceZ2_add (x y : WittVector 2 (GF2 5)) :
    wittTraceZ2 (x + y) = wittTraceZ2 x + wittTraceZ2 y := by
  apply witt_map_injective
  rw [map_add, witt_map_wittTraceZ2, witt_map_wittTraceZ2, witt_map_wittTraceZ2, wittTrace_add]

lemma wittTraceZ2_zero : wittTraceZ2 0 = 0 := by
  apply witt_map_injective
  rw [map_zero, witt_map_wittTraceZ2, wittTrace_zero]

lemma wittTraceZ2_mul_nat (m : ℕ) (x : WittVector 2 (GF2 5)) :
    wittTraceZ2 (x * m) = wittTraceZ2 x * m := by
  apply witt_map_injective
  rw [map_mul, map_natCast, witt_map_wittTraceZ2, witt_map_wittTraceZ2, wittTrace_mul_nat]

lemma wittTrace_coeff_zero (x : WittVector 2 (GF2 5)) :
    (wittTrace x).coeff 0 = gf2Trace 5 (x.coeff 0) := by
  rw [wittTrace, witt_sum_coeff_zero]
  refine Finset.sum_congr rfl fun j _ => witt_frobenius_iter_coeff x j.val 0

lemma wittTraceZ2_truncate_compat (n : ℕ) {x y : WittVector 2 (GF2 5)}
    (hxy : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (wittTraceZ2 x) = WittVector.truncate n (wittTraceZ2 y) := by
  have hdiff_zero : ∀ i < n, (x - y).coeff i = 0 := by
    intro i hi
    have htr : WittVector.truncate n (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have := congr_arg (fun z : RingR2 n => z.coeff ⟨i, hi⟩) htr
    rwa [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate] at this
  obtain ⟨u, hu⟩ := witt_exists_mul_two_pow_of_coeff_zero hdiff_zero
  have hsub : wittTraceZ2 x - wittTraceZ2 y =
      wittTraceZ2 u * ((2 : ℕ) : WittVector 2 (ZMod 2)) ^ n := by
    have h1 : wittTraceZ2 x = wittTraceZ2 y + wittTraceZ2 (u * ((2 : ℕ) : WittVector 2 (GF2 5)) ^ n) := by
      rw [← wittTraceZ2_add]
      congr 1
      have : u * ((2 : ℕ) : WittVector 2 (GF2 5)) ^ n = x - y := by simpa using hu.symm
      rw [this]; ring
    have h2 : wittTraceZ2 (u * ((2 : ℕ) : WittVector 2 (GF2 5)) ^ n) =
        wittTraceZ2 u * ((2 : ℕ) : WittVector 2 (ZMod 2)) ^ n := by
      have := wittTraceZ2_mul_nat (2 ^ n) u
      simpa [Nat.cast_pow] using this
    rw [h1, h2]; ring
  apply sub_eq_zero.mp
  rw [← map_sub, hsub]
  ext i
  rw [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate]
  exact WittVector.mul_pow_charP_coeff_zero (p := 2) (wittTraceZ2 u) i.isLt

/-- Truncated Witt trace `ringR2Trace n : RingR2 n →+ ZMod (2 ^ n)`. -/
noncomputable def ringR2Trace (n : ℕ) : RingR2 n →+ ZMod (2 ^ n) where
  toFun a := (TruncatedWittVector.zmodEquivTrunc 2 n).symm (WittVector.truncate n (wittTraceZ2 a.out))
  map_zero' := by
    have htr0 : WittVector.truncate n (0 : RingR2 n).out = WittVector.truncate n 0 := by
      change (0 : RingR2 n).out.truncateFun n = 0
      exact TruncatedWittVector.truncateFun_out 0
    rw [wittTraceZ2_truncate_compat n htr0, wittTraceZ2_zero, map_zero, map_zero]
  map_add' a b := by
    have htr_eq : WittVector.truncate n (a + b).out = WittVector.truncate n (a.out + b.out) := by
      rw [map_add]
      change (a + b).out.truncateFun n = a.out.truncateFun n + b.out.truncateFun n
      simp [TruncatedWittVector.truncateFun_out]
    rw [wittTraceZ2_truncate_compat n htr_eq, wittTraceZ2_add, map_add, map_add]

lemma ringR2Trace_truncate (n : ℕ) (x : WittVector 2 (GF2 5)) :
    ringR2Trace n (WittVector.truncate n x) =
      (TruncatedWittVector.zmodEquivTrunc 2 n).symm (WittVector.truncate n (wittTraceZ2 x)) := by
  change (TruncatedWittVector.zmodEquivTrunc 2 n).symm
      (WittVector.truncate n (wittTraceZ2 (WittVector.truncate n x).out)) =
    (TruncatedWittVector.zmodEquivTrunc 2 n).symm (WittVector.truncate n (wittTraceZ2 x))
  congr 1
  have htr : WittVector.truncate n (WittVector.truncate n x).out = WittVector.truncate n x :=
    TruncatedWittVector.truncateFun_out (WittVector.truncate n x)
  exact wittTraceZ2_truncate_compat n htr

/-- Unimodularity of `ringR2Trace n`: every `f : RingR2 n →+ ZMod (2 ^ n)` is uniquely of the form
`x ↦ ringR2Trace n (b * x)`. -/
lemma ringR2_dual_trace (n : ℕ) (f : RingR2 n →+ ZMod (2 ^ n)) :
    ∃! b : RingR2 n, ∀ x : RingR2 n, f x = ringR2Trace n (b * x) := by
  let Φ : RingR2 n →+ (RingR2 n →+ ZMod (2 ^ n)) :=
    { toFun := fun b =>
        { toFun := fun x => ringR2Trace n (b * x)
          map_zero' := by simp
          map_add' := fun x y => by rw [mul_add, map_add] }
      map_zero' := by ext x; simp
      map_add' := fun b₁ b₂ => by
        ext x
        change ringR2Trace n ((b₁ + b₂) * x) = ringR2Trace n (b₁ * x) + ringR2Trace n (b₂ * x)
        rw [add_mul, map_add] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    by_contra hb0
    obtain ⟨bx, hbx⟩ := WittVector.truncateFun_surjective (p := 2) (n := n) (R := GF2 5) b
    have hbx' : WittVector.truncate n bx = b := hbx
    have hex_nz : ∃ k : ℕ, k < n ∧ bx.coeff k ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hb0
      rw [← hbx']
      ext i
      rw [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate]
      exact hall i.val i.isLt
    classical
    let k := Nat.find hex_nz
    obtain ⟨hkn, hbk_ne⟩ := Nat.find_spec hex_nz
    have hlt_zero : ∀ i < k, bx.coeff i = 0 := by
      intro i hi
      by_contra hne_i
      exact Nat.find_min hex_nz hi ⟨lt_trans hi hkn, hne_i⟩
    obtain ⟨u, hu⟩ := witt_exists_mul_two_pow_of_coeff_zero hlt_zero
    have hu0 : u.coeff 0 ≠ 0 := by
      intro h0
      have hck : bx.coeff k = (u.coeff 0) ^ (2 ^ k) := by
        rw [hu]
        have := WittVector.mul_pow_charP_coeff_succ (p := 2) u (m := 0) (n := k)
        simpa using this
      rw [h0, zero_pow (pow_ne_zero k (by norm_num))] at hck
      exact hbk_ne hck
    obtain ⟨x₀, hx₀⟩ := exists_gf2Trace_ne_zero (d := 5) (by norm_num)
    let y : WittVector 2 (GF2 5) := WittVector.teichmuller 2 ((u.coeff 0)⁻¹ * x₀)
    have hprod_tr : ringR2Trace n (b * WittVector.truncate n y) = 0 :=
      congr_arg (fun g : RingR2 n →+ ZMod (2 ^ n) => g (WittVector.truncate n y)) hb
    have htr_eq : b * WittVector.truncate n y = WittVector.truncate n ((u * y) * 2 ^ k) := by
      rw [← hbx', ← map_mul, hu]; congr 1; ring
    rw [htr_eq, ringR2Trace_truncate] at hprod_tr
    have htr_z2 : WittVector.truncate n (wittTraceZ2 ((u * y) * 2 ^ k)) = 0 :=
      (TruncatedWittVector.zmodEquivTrunc 2 n).symm.injective (hprod_tr.trans (map_zero _).symm)
    have hmul_tr : wittTraceZ2 ((u * y) * 2 ^ k) =
        wittTraceZ2 (u * y) * ((2 : ℕ) : WittVector 2 (ZMod 2)) ^ k := by
      have := wittTraceZ2_mul_nat (2 ^ k) (u * y)
      simpa [Nat.cast_pow] using this
    rw [hmul_tr] at htr_z2
    have hck : (wittTraceZ2 (u * y) * ((2 : ℕ) : WittVector 2 (ZMod 2)) ^ k).coeff k = 0 := by
      have := congr_arg (fun z : TruncatedWittVector 2 n (ZMod 2) => z.coeff ⟨k, hkn⟩) htr_z2
      rwa [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate] at this
    have hc0_pow : ((wittTraceZ2 (u * y)).coeff 0) ^ (2 ^ k) = 0 := by
      have := WittVector.mul_pow_charP_coeff_succ (p := 2) (wittTraceZ2 (u * y)) (m := 0) (n := k)
      rw [zero_add] at this
      rw [← this, hck]
    have hc0 : (wittTraceZ2 (u * y)).coeff 0 = 0 := eq_zero_of_pow_eq_zero hc0_pow
    have htr0 : (wittTrace (u * y)).coeff 0 = 0 := by
      rw [← witt_map_wittTraceZ2, WittVector.map_coeff, hc0, map_zero]
    rw [wittTrace_coeff_zero, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero,
      ← mul_assoc, mul_inv_cancel₀ hu0, one_mul] at htr0
    exact hx₀ htr0
  have _ : Finite (RingR2 n →+ ZMod (2 ^ n)) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (RingR2 n →+ ZMod (2 ^ n)) := Fintype.ofFinite _
  have hcard : Fintype.card (RingR2 n) = Fintype.card (RingR2 n →+ ZMod (2 ^ n)) := by
    let e1 : (RingR2 n →+ ZMod (2 ^ n)) ≃ ((Fin 5 → ZMod (2 ^ n)) →+ ZMod (2 ^ n)) :=
      { toFun := fun g => g.comp (ringR2AddEquiv n).toAddMonoidHom
        invFun := fun g => g.comp (ringR2AddEquiv n).symm.toAddMonoidHom
        left_inv := fun g => AddMonoidHom.ext fun x => by simp
        right_inv := fun g => AddMonoidHom.ext fun x => by simp }
    let e2 : ((Fin 5 → ZMod (2 ^ n)) →+ ZMod (2 ^ n)) ≃ (Fin 5 → ZMod (2 ^ n)) :=
      { toFun := fun g i => g (Pi.single i 1)
        invFun := fun v =>
          { toFun := fun c => ∑ i : Fin 5, c i * v i
            map_zero' := by simp
            map_add' := fun c₁ c₂ => by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by simp [add_mul] }
        left_inv := fun g => AddMonoidHom.ext fun c => by
          have hc_eq : c = ∑ i : Fin 5, (c i).val • Pi.single i (1 : ZMod (2 ^ n)) := by
            ext j
            rw [Finset.sum_apply, Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
            · intro h; exact absurd (Finset.mem_univ j) h
          change ∑ i : Fin 5, c i * g (Pi.single i 1) = g c
          conv_rhs => rw [hc_eq]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
        right_inv := fun v => funext fun i => by
          change ∑ j : Fin 5, (Pi.single (M := fun _ => ZMod (2 ^ n)) i 1 j) * v j = v i
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro h; exact absurd (Finset.mem_univ i) h }
    rw [Fintype.card_congr (e1.trans e2), Fintype.card_congr (ringR2AddEquiv n).toEquiv]
  have hΦ_surj : Function.Surjective Φ :=
    ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard⟩).2
  obtain ⟨b, hb⟩ := hΦ_surj f
  refine ⟨b, fun x => (congr_arg (fun g : RingR2 n →+ ZMod (2 ^ n) => g x) hb).symm, fun b' hb' => ?_⟩
  apply hΦ_inj
  ext x
  have h1 : ringR2Trace n (b * x) = f x := congr_arg (fun g : RingR2 n →+ ZMod (2 ^ n) => g x) hb
  change ringR2Trace n (b' * x) = ringR2Trace n (b * x)
  rw [← hb' x, h1]

/-- Exponential character `e_{2^n}(m) = exp(2π i m / 2^n)` on `ZMod (2 ^ n)`. -/
noncomputable def zmodExpUnit (n : ℕ) (m : ZMod (2 ^ n)) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (2 ^ n : ℂ)))
    (Complex.exp_ne_zero _)

lemma zmodExpUnit_val (n : ℕ) (m : ZMod (2 ^ n)) :
    (zmodExpUnit n m : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (2 ^ n : ℂ)) :=
  rfl

lemma zmodExpUnit_add (n : ℕ) (a b : ZMod (2 ^ n)) :
    zmodExpUnit n (a + b) = zmodExpUnit n a * zmodExpUnit n b := by
  apply Units.ext
  simp only [Units.val_mul, zmodExpUnit_val, ← Complex.exp_add]
  have h2n_ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  have hmod : (a + b).val = (a.val + b.val) % 2 ^ n := ZMod.val_add a b
  have hdiv : ((a.val + b.val : ℕ) : ℂ) =
      (2 ^ n : ℂ) * (((a.val + b.val) / 2 ^ n : ℕ) : ℂ) + (((a.val + b.val) % 2 ^ n : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod (a.val + b.val) (2 ^ n)).symm
  rw [hmod]
  have hexp_diff : 2 * Real.pi * Complex.I * (a.val : ℂ) / (2 ^ n : ℂ) +
      2 * Real.pi * Complex.I * (b.val : ℂ) / (2 ^ n : ℂ) =
      2 * Real.pi * Complex.I * (((a.val + b.val) % 2 ^ n : ℕ) : ℂ) / (2 ^ n : ℂ) +
      (((a.val + b.val) / 2 ^ n : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
    have hsum : (a.val : ℂ) + (b.val : ℂ) = ((a.val + b.val : ℕ) : ℂ) := by push_cast; rfl
    have hq_cast : ((((a.val + b.val) / 2 ^ n : ℕ) : ℤ) : ℂ) =
        (((a.val + b.val) / 2 ^ n : ℕ) : ℂ) := Int.cast_natCast _
    rw [← add_div, ← mul_add, hsum, hdiv, hq_cast]
    field_simp [h2n_ne]
    ring
  rw [hexp_diff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every character `λ : Multiplicative (RingR2 n) →* ℂˣ` is of the form
`ofAdd x ↦ exp(2π i * (ringR2Trace n (b * x)).val / 2^n)` for some `b : RingR2 n`. -/
lemma ringR2_char_eq_trace_exp (n : ℕ) (lam : Multiplicative (RingR2 n) →* ℂˣ) :
    ∃ b : RingR2 n, ∀ x : RingR2 n,
      (lam (Multiplicative.ofAdd x) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * ((ringR2Trace n (b * x)).val : ℂ) / (2 ^ n : ℂ)) := by
  have hroot : ∀ x : RingR2 n, (lam (Multiplicative.ofAdd x) : ℂ) ^ (2 ^ n) = 1 := by
    intro x
    have h1 : lam (Multiplicative.ofAdd ((2 ^ n) • x)) = 1 := by
      rw [ringR2_two_pow_nsmul, ofAdd_zero, map_one]
    have h2 : lam (Multiplicative.ofAdd ((2 ^ n) • x)) = (lam (Multiplicative.ofAdd x)) ^ (2 ^ n) := by
      rw [ofAdd_nsmul, map_pow]
    rw [h2] at h1
    exact congr_arg Units.val h1
  have hinj_exp : Function.Injective (fun m : ZMod (2 ^ n) => (zmodExpUnit n m : ℂ)) := by
    intro m₁ m₂ h
    dsimp only at h
    rw [zmodExpUnit_val, zmodExpUnit_val, Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨k, hk⟩ := h
    have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have h2n_ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
    have hdiff : ((m₁.val : ℂ) - (m₂.val : ℂ)) = (k : ℂ) * (2 ^ n : ℂ) := by
      have h1 : (2 * Real.pi * Complex.I) * ((m₁.val : ℂ) - (m₂.val : ℂ)) =
          (2 * Real.pi * Complex.I) * ((k : ℂ) * (2 ^ n : ℂ)) := by
        have h2 := congr_arg (· * (2 ^ n : ℂ)) hk
        simp only [add_mul, div_mul_cancel₀ _ h2n_ne] at h2
        linear_combination h2
      exact mul_left_cancel₀ hpi_ne h1
    have hint : (m₁.val : ℤ) - (m₂.val : ℤ) = k * (2 ^ n : ℤ) :=
      Int.cast_injective (α := ℂ) (by push_cast; exact hdiff)
    have hlt1 : (m₁.val : ℤ) < (2 ^ n : ℤ) := by exact_mod_cast ZMod.val_lt m₁
    have hlt2 : (m₂.val : ℤ) < (2 ^ n : ℤ) := by exact_mod_cast ZMod.val_lt m₂
    have hk0 : k = 0 := by nlinarith
    have hval : m₁.val = m₂.val := by
      rw [hk0, zero_mul] at hint
      exact Int.ofNat.inj (sub_eq_zero.mp hint)
    exact ZMod.val_injective (2 ^ n) hval
  have hsurj_root : ∀ z : ℂ, z ^ (2 ^ n) = 1 → ∃! m : ZMod (2 ^ n), (zmodExpUnit n m : ℂ) = z := by
    intro z hz
    let P : Polynomial ℂ := Polynomial.X ^ (2 ^ n) - 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc := congr_arg (fun q : Polynomial ℂ => q.coeff 0) h0
      have h2n_ne : 2 ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      simp [P, Polynomial.coeff_X_pow, h2n_ne.symm] at hc
    have hP_deg : P.natDegree ≤ 2 ^ n := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
      simp
    let S : Finset ℂ := Finset.univ.image (fun m : ZMod (2 ^ n) => (zmodExpUnit n m : ℂ))
    have hS_card : S.card = 2 ^ n := by
      rw [Finset.card_image_of_injective _ hinj_exp, Finset.card_univ, ZMod.card]
    have hS_roots : ∀ w ∈ S, w ∈ P.roots := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨m, _, rfl⟩
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        zmodExpUnit_val, ← Complex.exp_nat_mul]
      have h2n_ne : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
      have harg : (2 ^ n : ℕ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (2 ^ n : ℂ)) =
          (m.val : ℕ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [h2n_ne]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I, sub_self]
    have hz_mem : z ∈ S := by
      by_contra hnot
      let S' : Finset ℂ := insert z S
      have hS'_card : S'.card = 2 ^ n + 1 := by rw [Finset.card_insert_of_notMem hnot, hS_card]
      have hS'_roots : S'.val ⊆ P.roots := by
        intro w hw
        have hw' : w ∈ S' := hw
        rcases Finset.mem_insert.mp hw' with rfl | hwS
        · rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
          simp [P, hz]
        · exact hS_roots w hwS
      have hle1 : S'.card ≤ P.roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset S'.nodup).mpr hS'_roots)
      have hle2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
      omega
    rcases Finset.mem_image.mp hz_mem with ⟨m, _, hm⟩
    exact ⟨m, hm, fun m' hm' => hinj_exp (hm'.trans hm.symm)⟩
  choose f hf_eq hf_uniq using fun x : RingR2 n => hsurj_root (lam (Multiplicative.ofAdd x) : ℂ) (hroot x)
  let fhom : RingR2 n →+ ZMod (2 ^ n) :=
    { toFun := f
      map_zero' := by
        symm
        apply hf_uniq 0 0
        simp [zmodExpUnit_val]
      map_add' := fun x y => by
        symm
        apply hf_uniq (x + y) (f x + f y)
        have h1 := congr_arg Units.val (zmodExpUnit_add n (f x) (f y))
        rw [Units.val_mul, hf_eq x, hf_eq y] at h1
        rw [h1, ofAdd_add, map_mul, Units.val_mul] }
  obtain ⟨b, hb, _⟩ := ringR2_dual_trace n fhom
  refine ⟨b, fun x => ?_⟩
  rw [← hf_eq x, zmodExpUnit_val, show f x = fhom x from rfl, hb x]

/-! ### Part 3: Quadratic-Form Parity (`C(U) ≡ 2 mod 4`) and Trace-Square Vanishing (`A(U)` Odd) -/

/-- The quadratic form `Q(x) = ∑_{0 ≤ i < j < 5} x^{2^i + 2^j}` on `GF2 5`. -/
noncomputable def gf2_5_quadForm (x : GF2 5) : GF2 5 :=
  ∑ i : Fin 5, ∑ j : Fin 5, if i.val < j.val then x ^ (2 ^ i.val + 2 ^ j.val) else 0

lemma gf2_5_quadForm_sq (x : GF2 5) : (gf2_5_quadForm x) ^ 2 = gf2_5_quadForm x := by
  have hexp : gf2_5_quadForm x =
      x ^ 3 + x ^ 5 + x ^ 9 + x ^ 17 +
      x ^ 6 + x ^ 10 + x ^ 18 +
      x ^ 12 + x ^ 20 +
      x ^ 24 := by
    simp only [gf2_5_quadForm, Fin.sum_univ_five]
    norm_num
    ring
  rw [hexp]
  have h32 : x ^ 32 = x := gf2_5_pow_32 x
  have hadd : ∀ a b : GF2 5, (a + b) ^ 2 = a ^ 2 + b ^ 2 := gf2_add_sq
  repeat rw [hadd]
  have hp1 : (x ^ 3) ^ 2 = x ^ 6 := by ring
  have hp2 : (x ^ 5) ^ 2 = x ^ 10 := by ring
  have hp3 : (x ^ 9) ^ 2 = x ^ 18 := by ring
  have hp4 : (x ^ 17) ^ 2 = x ^ 3 := by
    calc (x ^ 17) ^ 2 = x ^ 32 * x ^ 2 := by ring
      _ = x * x ^ 2 := by rw [h32]
      _ = x ^ 3 := by ring
  have hp5 : (x ^ 6) ^ 2 = x ^ 12 := by ring
  have hp6 : (x ^ 10) ^ 2 = x ^ 20 := by ring
  have hp7 : (x ^ 18) ^ 2 = x ^ 5 := by
    calc (x ^ 18) ^ 2 = x ^ 32 * x ^ 4 := by ring
      _ = x * x ^ 4 := by rw [h32]
      _ = x ^ 5 := by ring
  have hp8 : (x ^ 12) ^ 2 = x ^ 24 := by ring
  have hp9 : (x ^ 20) ^ 2 = x ^ 9 := by
    calc (x ^ 20) ^ 2 = x ^ 32 * x ^ 8 := by ring
      _ = x * x ^ 8 := by rw [h32]
      _ = x ^ 9 := by ring
  have hp10 : (x ^ 24) ^ 2 = x ^ 17 := by
    calc (x ^ 24) ^ 2 = x ^ 32 * x ^ 16 := by ring
      _ = x * x ^ 16 := by rw [h32]
      _ = x ^ 17 := by ring
  rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10]
  ring

lemma gf2_5_quadForm_eq_zero_or_one (x : GF2 5) :
    gf2_5_quadForm x = 0 ∨ gf2_5_quadForm x = 1 := by
  have hfac : gf2_5_quadForm x * (gf2_5_quadForm x - 1) = 0 := by
    linear_combination gf2_5_quadForm_sq x
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

lemma gf2_5_quadForm_polar (x y : GF2 5) :
    gf2_5_quadForm (x + y) + gf2_5_quadForm x + gf2_5_quadForm y =
      gf2Trace 5 x * gf2Trace 5 y + gf2Trace 5 (x * y) := by
  have hQ : ∀ a : GF2 5, gf2_5_quadForm a =
      a ^ 3 + a ^ 5 + a ^ 9 + a ^ 17 + a ^ 6 + a ^ 10 + a ^ 18 + a ^ 12 + a ^ 20 + a ^ 24 := by
    intro a; simp only [gf2_5_quadForm, Fin.sum_univ_five]; norm_num; ring
  have hT : ∀ a : GF2 5, gf2Trace 5 a = a + a ^ 2 + a ^ 4 + a ^ 8 + a ^ 16 := by
    intro a; simp only [gf2Trace, Fin.sum_univ_five]; norm_num
  have h2 : (2 : GF2 5) = 0 := CharP.cast_eq_zero (GF2 5) 2
  have hp2 : (x + y) ^ 2 = x ^ 2 + y ^ 2 := gf2_add_sq x y
  have hp4 : (x + y) ^ 4 = x ^ 4 + y ^ 4 := gf2_add_pow_two_pow 2 x y
  have hp8 : (x + y) ^ 8 = x ^ 8 + y ^ 8 := gf2_add_pow_two_pow 3 x y
  have hp16 : (x + y) ^ 16 = x ^ 16 + y ^ 16 := gf2_add_pow_two_pow 4 x y
  rw [hQ, hQ, hQ, hT, hT, hT]
  have h3 : (x + y) ^ 3 = (x + y) * (x ^ 2 + y ^ 2) := by rw [← hp2]; ring
  have h5 : (x + y) ^ 5 = (x + y) * (x ^ 4 + y ^ 4) := by rw [← hp4]; ring
  have h9 : (x + y) ^ 9 = (x + y) * (x ^ 8 + y ^ 8) := by rw [← hp8]; ring
  have h17 : (x + y) ^ 17 = (x + y) * (x ^ 16 + y ^ 16) := by rw [← hp16]; ring
  have h6 : (x + y) ^ 6 = (x ^ 2 + y ^ 2) * (x ^ 4 + y ^ 4) := by rw [← hp2, ← hp4]; ring
  have h10 : (x + y) ^ 10 = (x ^ 2 + y ^ 2) * (x ^ 8 + y ^ 8) := by rw [← hp2, ← hp8]; ring
  have h18 : (x + y) ^ 18 = (x ^ 2 + y ^ 2) * (x ^ 16 + y ^ 16) := by rw [← hp2, ← hp16]; ring
  have h12 : (x + y) ^ 12 = (x ^ 4 + y ^ 4) * (x ^ 8 + y ^ 8) := by rw [← hp4, ← hp8]; ring
  have h20 : (x + y) ^ 20 = (x ^ 4 + y ^ 4) * (x ^ 16 + y ^ 16) := by rw [← hp4, ← hp16]; ring
  have h24 : (x + y) ^ 24 = (x ^ 8 + y ^ 8) * (x ^ 16 + y ^ 16) := by rw [← hp8, ← hp16]; ring
  rw [h3, h5, h9, h17, h6, h10, h18, h12, h20, h24]
  ring_nf
  simp only [h2, mul_zero, add_zero, zero_add]

/-- Binary quadratic form `gf2_5_quadZ2 : GF2 5 → ZMod 2`. -/
noncomputable def gf2_5_quadZ2 (x : GF2 5) : ZMod 2 :=
  if gf2_5_quadForm x = 0 then 0 else 1

/-- Key Witt-vector identity mod 4: for `U = 1 + 2 * W` and `u ∈ GF2 5` with `gf2Trace 5 u = 0`,
`T_u := wittTraceZ2 ([u] * U)` has `coeff 0 = 0` and `coeff 1 = Q(u) + Tr(w̄ * u)`. -/
lemma wittTraceZ2_mod4_coeff (W : WittVector 2 (GF2 5)) (u : GF2 5) (hu : gf2Trace 5 u = 0) :
    (wittTraceZ2 (WittVector.teichmuller 2 u * (1 + 2 * W))).coeff 0 = 0 ∧
    (wittTraceZ2 (WittVector.teichmuller 2 u * (1 + 2 * W))).coeff 1 =
      gf2_5_quadZ2 u + gf2TraceZ2 5 (by norm_num) (W.coeff 0 * u) := by
  let U : WittVector 2 (GF2 5) := 1 + 2 * W
  let T1 : WittVector 2 (GF2 5) := wittTrace (WittVector.teichmuller 2 u)
  let T2 : WittVector 2 (GF2 5) := wittTrace (WittVector.teichmuller 2 u * W)
  have hsplit : wittTrace (WittVector.teichmuller 2 u * U) =
      T1 + T2 * ((2 : ℕ) : WittVector 2 (GF2 5)) := by
    have hmul : WittVector.teichmuller 2 u * U =
        WittVector.teichmuller 2 u + (WittVector.teichmuller 2 u * W) * ((2 : ℕ) : WittVector 2 (GF2 5)) := by
      simp only [U, Nat.cast_ofNat]; ring
    rw [hmul, wittTrace_add, wittTrace_mul_nat]
  have hT1_0 : T1.coeff 0 = 0 := by
    rw [wittTrace_coeff_zero, WittVector.teichmuller_coeff_zero, hu]
  have hT1_sq : T1 ^ 2 = T1 + (∑ i : Fin 5, ∑ j : Fin 5,
      if i.val < j.val then WittVector.teichmuller 2 (u ^ (2 ^ i.val + 2 ^ j.val)) else 0) *
      ((2 : ℕ) : WittVector 2 (GF2 5)) := by
    have hT1_def : T1 = ∑ j : Fin 5, WittVector.teichmuller 2 (u ^ (2 ^ j.val)) := by
      simp only [T1, wittTrace]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext k
      rw [witt_frobenius_iter_coeff]
      cases k with
      | zero => rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      | succ k =>
        rw [WittVector.teichmuller_coeff_pos (p := 2) _ (k + 1) (Nat.succ_pos k),
          WittVector.teichmuller_coeff_pos (p := 2) _ (k + 1) (Nat.succ_pos k),
          zero_pow (pow_ne_zero _ (by norm_num))]
    rw [hT1_def]
    have hsq_sum : (∑ j : Fin 5, WittVector.teichmuller 2 (u ^ (2 ^ j.val))) ^ 2 =
        (∑ j : Fin 5, WittVector.teichmuller 2 (u ^ (2 ^ (j.val + 1)))) +
        (∑ i : Fin 5, ∑ j : Fin 5,
          if i.val < j.val then WittVector.teichmuller 2 (u ^ (2 ^ i.val + 2 ^ j.val)) else 0) * 2 := by
      simp only [Fin.sum_univ_five]
      have htmul : ∀ a b : ℕ, WittVector.teichmuller 2 (u ^ a) * WittVector.teichmuller 2 (u ^ b) =
          WittVector.teichmuller 2 (u ^ (a + b)) := fun a b => by
        rw [← map_mul, pow_add]
      norm_num
      simp only [sq, add_mul, mul_add]
      ring
    rw [hsq_sum]
    congr 1
    simp only [Fin.sum_univ_five]
    norm_num
    simp_rw [← map_pow]
    rw [gf2_5_pow_32 u]
    ring
  have hT1_sq_1 : (T1 ^ 2).coeff 1 = 0 := by
    have hv : T1 = wittDivTwo T1 * ((2 : ℕ) : WittVector 2 (GF2 5)) := by
      rw [Nat.cast_ofNat]
      exact (wittDivTwo_mul_two hT1_0).symm
    have h4 : T1 ^ 2 = (wittDivTwo T1 ^ 2) * ((2 : ℕ) : WittVector 2 (GF2 5)) ^ 2 := by
      conv_lhs => rw [hv]
      rw [mul_pow]
    rw [h4]
    exact WittVector.mul_pow_charP_coeff_zero (p := 2) (wittDivTwo T1 ^ 2) (by norm_num)
  have hadd_c1 : ∀ a b : WittVector 2 (GF2 5), a.coeff 0 = 0 → b.coeff 0 = 0 →
      (a + b).coeff 1 = a.coeff 1 + b.coeff 1 := by
    intro a b ha0 hb0
    have ha1_eq : a = wittDivTwo a * ((2 : ℕ) : WittVector 2 (GF2 5)) := by
      rw [Nat.cast_ofNat]; exact (wittDivTwo_mul_two ha0).symm
    have hb1_eq : b = wittDivTwo b * ((2 : ℕ) : WittVector 2 (GF2 5)) := by
      rw [Nat.cast_ofNat]; exact (wittDivTwo_mul_two hb0).symm
    have hsum : a + b = (wittDivTwo a + wittDivTwo b) * ((2 : ℕ) : WittVector 2 (GF2 5)) := by
      conv_lhs => rw [ha1_eq, hb1_eq]
      ring
    have ha1 : a.coeff 1 = ((wittDivTwo a).coeff 0) ^ 2 := by
      conv_lhs => rw [ha1_eq]
      exact WittVector.mul_charP_coeff_succ (p := 2) (wittDivTwo a) 0
    have hb1 : b.coeff 1 = ((wittDivTwo b).coeff 0) ^ 2 := by
      conv_lhs => rw [hb1_eq]
      exact WittVector.mul_charP_coeff_succ (p := 2) (wittDivTwo b) 0
    rw [hsum, WittVector.mul_charP_coeff_succ, WittVector.add_coeff_zero, gf2_add_sq, ha1, hb1]
  have hE2_c0 : (∑ i : Fin 5, ∑ j : Fin 5,
      if i.val < j.val then WittVector.teichmuller 2 (u ^ (2 ^ i.val + 2 ^ j.val)) else 0).coeff 0 =
      gf2_5_quadForm u := by
    rw [witt_sum_coeff_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [witt_sum_coeff_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · exact WittVector.teichmuller_coeff_zero 2 (u ^ (2 ^ i.val + 2 ^ j.val))
    · exact WittVector.zero_coeff 2 (GF2 5) 0
  have hT1_1 : T1.coeff 1 = gf2_5_quadForm u := by
    have h1 := congr_arg (fun z : WittVector 2 (GF2 5) => z.coeff 1) hT1_sq
    rw [hT1_sq_1, hadd_c1 _ _ hT1_0 (WittVector.mul_charP_coeff_zero _),
      WittVector.mul_charP_coeff_succ, hE2_c0, gf2_5_quadForm_sq] at h1
    have hsub := eq_neg_of_add_eq_zero_left h1.symm
    rwa [gf2_neg_eq] at hsub
  have hTU_0 : (wittTrace (WittVector.teichmuller 2 u * U)).coeff 0 = 0 := by
    rw [hsplit, WittVector.add_coeff_zero, hT1_0, WittVector.mul_charP_coeff_zero, add_zero]
  have hTU_1 : (wittTrace (WittVector.teichmuller 2 u * U)).coeff 1 =
      gf2_5_quadForm u + gf2Trace 5 (W.coeff 0 * u) := by
    rw [hsplit, hadd_c1 _ _ hT1_0 (WittVector.mul_charP_coeff_zero _), hT1_1,
      WittVector.mul_charP_coeff_succ, wittTrace_coeff_zero, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero, mul_comm u (W.coeff 0)]
    have hsq : (gf2Trace 5 (W.coeff 0 * u)) ^ 2 = gf2Trace 5 (W.coeff 0 * u) := by
      rcases gf2Trace_eq_zero_or_one (d := 5) (by norm_num) (W.coeff 0 * u) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hsq]
  constructor
  · change (if (wittTrace (WittVector.teichmuller 2 u * U)).coeff 0 = 0 then (0 : ZMod 2) else 1) = 0
    simp [hTU_0]
  · change (if (wittTrace (WittVector.teichmuller 2 u * U)).coeff 1 = 0 then (0 : ZMod 2) else 1) =
      gf2_5_quadZ2 u + gf2TraceZ2 5 (by norm_num) (W.coeff 0 * u)
    rw [hTU_1]
    dsimp only [gf2_5_quadZ2, gf2TraceZ2]
    rcases gf2_5_quadForm_eq_zero_or_one u with hq | hq <;>
    rcases gf2Trace_eq_zero_or_one (d := 5) (by norm_num) (W.coeff 0 * u) with ht | ht
    · simp [hq, ht]
    · simp [hq, ht]
    · simp [hq, ht]
    · simp [hq, ht, gf2_add_self]; decide

/-- Quadratic-form parity theorem: for every `W : 𝕎 (GF2 5)`, the count
`C(W) = #{u : (GF2 5)ˣ | Tr(u) = 0 ∧ (wittTraceZ2 ([u]*(1+2W))).coeff 1 = 1}`
satisfies `C(W) = 6 ∨ C(W) = 10` (in particular `C(W) % 4 = 2`). -/
lemma padic_C_eq_six_or_ten (W : WittVector 2 (GF2 5)) :
    let C := (Finset.univ.filter (fun u : (GF2 5)ˣ =>
      gf2Trace 5 (u : GF2 5) = 0 ∧
      (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * (1 + 2 * W))).coeff 1 = 1)).card
    C = 6 ∨ C = 10 := by
  let V : AddSubgroup (GF2 5) :=
    { carrier := {x : GF2 5 | gf2Trace 5 x = 0}
      zero_mem' := gf2Trace_zero 5
      add_mem' := fun {a b} ha hb => by change gf2Trace 5 (a + b) = 0; rw [gf2Trace_add, ha, hb, add_zero]
      neg_mem' := fun {a} ha => by change gf2Trace 5 (-a) = 0; rwa [gf2_neg_eq] }
  let _ : Fintype V := Fintype.ofFinite V
  let Q : V → ZMod 2 := fun x => gf2_5_quadZ2 x.1
  let L : V →+ ZMod 2 :=
    { toFun := fun x => gf2TraceZ2 5 (by norm_num) (W.coeff 0 * x.1)
      map_zero' := by simp
      map_add' := fun x y => by change gf2TraceZ2 5 _ (W.coeff 0 * (x.1 + y.1)) = _; rw [mul_add, map_add] }
  have hQ0 : Q 0 = 0 := by
    change (if gf2_5_quadForm 0 = 0 then (0 : ZMod 2) else 1) = 0
    have : gf2_5_quadForm 0 = 0 := by simp [gf2_5_quadForm]
    simp [this]
  have hQ_polar : ∀ x y : V, Q (x + y) + Q x + Q y = gf2TraceZ2 5 (by norm_num) (x.1 * y.1) := by
    intro x y
    have h1 := gf2_5_quadForm_polar x.1 y.1
    have hx : gf2Trace 5 x.1 = 0 := x.2
    have hy : gf2Trace 5 y.1 = 0 := y.2
    rw [hx, hy, zero_mul, zero_add] at h1
    dsimp only [Q, gf2_5_quadZ2, gf2TraceZ2]
    rcases gf2_5_quadForm_eq_zero_or_one x.1 with hqx | hqx <;>
    rcases gf2_5_quadForm_eq_zero_or_one y.1 with hqy | hqy <;>
    rcases gf2Trace_eq_zero_or_one (d := 5) (by norm_num) (x.1 * y.1) with hxy | hxy
    · have hsum : gf2_5_quadForm (x.1 + y.1) = 0 := by
        rw [hqx, hqy, add_zero, add_zero] at h1; rw [h1, hxy]
      simp [hqx, hqy, hxy, hsum]
    · have hsum : gf2_5_quadForm (x.1 + y.1) = 1 := by
        rw [hqx, hqy, add_zero, add_zero] at h1; rw [h1, hxy]
      simp [hqx, hqy, hxy, hsum]
    · have hsum : gf2_5_quadForm (x.1 + y.1) = 1 := by
        rw [hqx, hqy, add_zero] at h1
        have := eq_neg_of_add_eq_zero_left (by rw [h1, hxy])
        rwa [gf2_neg_eq] at this
      simp [hqx, hqy, hxy, hsum]; decide
    · have hsum : gf2_5_quadForm (x.1 + y.1) = 0 := by
        rw [hqx, hqy, hxy, add_zero] at h1
        have := congr_arg (· + (1 : GF2 5)) h1
        rw [add_assoc, gf2_add_self, add_zero] at this
        exact this
      simp [hqx, hqy, hxy, hsum]
    · have hsum : gf2_5_quadForm (x.1 + y.1) = 1 := by
        rw [hqx, hqy, add_zero] at h1
        have := eq_neg_of_add_eq_zero_left (by rw [h1, hxy])
        rwa [gf2_neg_eq] at this
      simp [hqx, hqy, hxy, hsum]; decide
    · have hsum : gf2_5_quadForm (x.1 + y.1) = 0 := by
        rw [hqx, hqy, hxy, add_zero] at h1
        have := congr_arg (· + (1 : GF2 5)) h1
        rw [add_assoc, gf2_add_self, add_zero] at this
        exact this
      simp [hqx, hqy, hxy, hsum]
    · have hsum : gf2_5_quadForm (x.1 + y.1) = 0 := by
        rw [hqx, hqy, hxy, add_assoc, gf2_add_self, add_zero] at h1
        exact h1
      simp [hqx, hqy, hxy, hsum]; decide
    · have hsum : gf2_5_quadForm (x.1 + y.1) = 1 := by
        rw [hqx, hqy, hxy, add_assoc, gf2_add_self, add_zero] at h1
        exact h1
      simp [hqx, hqy, hxy, hsum]; decide
  have hbilin : ∀ x y z : V,
      Q (x + y + z) + Q (x + y) + Q (x + z) + Q (y + z) + Q x + Q y + Q z = 0 := by
    intro x y z
    have h1 := hQ_polar (x + y) z
    have h2 := hQ_polar x z
    have h3 := hQ_polar y z
    have hadd : gf2TraceZ2 5 (by norm_num) ((x.1 + y.1) * z.1) =
        gf2TraceZ2 5 (by norm_num) (x.1 * z.1) + gf2TraceZ2 5 (by norm_num) (y.1 * z.1) := by
      rw [add_mul, map_add]
    have hEq : (Q (x + y + z) + Q (x + y) + Q z) = (Q (x + z) + Q x + Q z) + (Q (y + z) + Q y + Q z) := by
      rw [h1, h2, h3]; exact hadd
    have h2z : ∀ a : ZMod 2, a + a = 0 := zmod2_add_self
    calc Q (x + y + z) + Q (x + y) + Q (x + z) + Q (y + z) + Q x + Q y + Q z
        = (Q (x + y + z) + Q (x + y) + Q (x + z) + Q (y + z) + Q x + Q y + Q z) + (Q z + Q z) := by
          rw [h2z, add_zero]
      _ = (Q (x + y + z) + Q (x + y) + Q z) +
          ((Q (x + z) + Q x + Q z) + (Q (y + z) + Q y + Q z)) := by ring
      _ = ((Q (x + z) + Q x + Q z) + (Q (y + z) + Q y + Q z)) +
          ((Q (x + z) + Q x + Q z) + (Q (y + z) + Q y + Q z)) := by rw [hEq]
      _ = 0 := h2z _
  have htr1 : gf2Trace 5 (1 : GF2 5) = 1 := by
    simp only [gf2Trace, Fin.sum_univ_five, one_pow]
    have h2 : (2 : GF2 5) = 0 := CharP.cast_eq_zero (GF2 5) 2
    linear_combination 2 * h2
  have hnondeg : ∀ z : V, (∀ x : V, Q (x + z) + Q x + Q z = 0) → z = 0 := by
    intro z hz
    apply Subtype.ext
    have hker : ∀ x : GF2 5, gf2Trace 5 x = 0 → gf2TraceZ2 5 (by norm_num) (z.1 * x) = 0 := by
      intro x hx
      have h := hz ⟨x, hx⟩
      rw [hQ_polar ⟨x, hx⟩ z, mul_comm] at h
      exact h
    have hlin : ∀ x : GF2 5,
        gf2TraceZ2 5 (by norm_num) (z.1 * x) =
        gf2TraceZ2 5 (by norm_num) (z.1 * 1) * gf2TraceZ2 5 (by norm_num) x := by
      intro x
      rcases gf2Trace_eq_zero_or_one (d := 5) (by norm_num) x with hx | hx
      · rw [hker x hx]
        change (0 : ZMod 2) = gf2TraceZ2 5 (by norm_num) (z.1 * 1) * (if gf2Trace 5 x = 0 then 0 else 1)
        simp [hx]
      · have hmem : gf2Trace 5 (x + 1) = 0 := by
          rw [gf2Trace_add, hx, htr1, gf2_add_self]
        have h0 := hker (x + 1) hmem
        rw [mul_add, map_add] at h0
        have heq : gf2TraceZ2 5 (by norm_num) (z.1 * x) = gf2TraceZ2 5 (by norm_num) (z.1 * 1) := by
          have := congr_arg (· + gf2TraceZ2 5 (by norm_num) (z.1 * 1)) h0
          rw [add_assoc, zmod2_add_self, add_zero, zero_add] at this
          exact this
        rw [heq]
        change gf2TraceZ2 5 (by norm_num) (z.1 * 1) =
          gf2TraceZ2 5 (by norm_num) (z.1 * 1) * (if gf2Trace 5 x = 0 then 0 else 1)
        simp [hx, one_ne_zero]
    have hz1 : gf2TraceZ2 5 (by norm_num) (z.1 * 1) = 0 := by
      rw [mul_one]
      change (if gf2Trace 5 z.1 = 0 then (0 : ZMod 2) else 1) = 0
      exact ite_eq_left z.2
    have hall0 : ∀ x : GF2 5, gf2TraceZ2 5 (by norm_num) (z.1 * x) = 0 := fun x => by
      rw [hlin x, hz1, zero_mul]
    obtain ⟨u0, _, huniq⟩ := gf2_dual_trace (d := 5) (by norm_num) 0
    have h1 := huniq z.1 (fun b => (hall0 b).symm)
    have h2 := huniq 0 (fun b => by change (0 : ZMod 2) = gf2TraceZ2 5 (by norm_num) (0 * b); simp)
    exact h1.trans h2.symm
  have hcardV : Fintype.card V = 16 := by
    have h1 : Fintype.card V + Fintype.card {x : GF2 5 // gf2Trace 5 x = 1} = 32 := by
      have hpart : Fintype.card {x : GF2 5 // gf2Trace 5 x = 0} +
          Fintype.card {x : GF2 5 // gf2Trace 5 x ≠ 0} = Fintype.card (GF2 5) := by
        rw [Fintype.card_subtype_compl]
        have := Fintype.card_subtype_le (fun x : GF2 5 => gf2Trace 5 x = 0)
        omega
      have heq1 : {x : GF2 5 // gf2Trace 5 x ≠ 0} ≃ {x : GF2 5 // gf2Trace 5 x = 1} :=
        { toFun := fun ⟨x, hx⟩ => ⟨x, (gf2Trace_eq_zero_or_one (d := 5) (by norm_num) x).resolve_left hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, by rw [hx]; exact one_ne_zero⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Fintype.card_congr heq1]
      have hVe : V ≃ {x : GF2 5 // gf2Trace 5 x = 0} := Equiv.refl _
      rw [Fintype.card_congr hVe, hpart, gf2_fintype_card (d := 5) (by norm_num)]
      norm_num
    have hbij : V ≃ {x : GF2 5 // gf2Trace 5 x = 1} :=
      { toFun := fun x => ⟨x.1 + 1, by rw [gf2Trace_add, x.2, zero_add, htr1]⟩
        invFun := fun x => ⟨x.1 + 1, by
          change gf2Trace 5 (x.1 + 1) = 0
          rw [gf2Trace_add, x.2, htr1, gf2_add_self]⟩
        left_inv := fun x => Subtype.ext (by
          change x.1 + 1 + 1 = x.1
          rw [add_assoc, gf2_add_self, add_zero])
        right_inv := fun x => Subtype.ext (by
          change x.1 + 1 + 1 = x.1
          rw [add_assoc, gf2_add_self, add_zero]) }
    rw [← Fintype.card_congr hbij] at h1
    omega
  have hW_sq := quad_sum_sq_general Q hQ0 hbilin hnondeg L
  rw [hcardV] at hW_sq
  set Wsum : ℤ := ∑ x : V, zmod2Sign (Q x + L x)
  have hW_pm4 : Wsum = 4 ∨ Wsum = -4 := by
    have : (Wsum - 4) * (Wsum + 4) = 0 := by linear_combination hW_sq
    rcases mul_eq_zero.mp this with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have h2z_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  set Cfin := Finset.univ.filter (fun x : V => Q x + L x = 1)
  have hW_C : Wsum = (16 : ℤ) - 2 * (Cfin.card : ℤ) := by
    have hsplit : Wsum = ∑ x : V, (if Q x + L x = 1 then (-1 : ℤ) else 1) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [zmod2Sign]
      rcases h2z_cases (Q x + L x) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hsplit]
    have hite : ∀ x : V, (if Q x + L x = 1 then (-1 : ℤ) else 1) =
        1 - 2 * (if Q x + L x = 1 then (1 : ℤ) else 0) := fun x => by
      split_ifs <;> norm_num
    simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcardV,
      ← Finset.mul_sum, Finset.sum_boole]
    simp [Cfin]
  have hC_eq : (Finset.univ.filter (fun u : (GF2 5)ˣ =>
      gf2Trace 5 (u : GF2 5) = 0 ∧
      (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * (1 + 2 * W))).coeff 1 = 1)).card =
      Cfin.card := by
    refine Finset.card_bij
      (fun u hu => (⟨(u : GF2 5), (Finset.mem_filter.mp hu).2.1⟩ : V)) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, htr, hc1⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change gf2_5_quadZ2 (u : GF2 5) + gf2TraceZ2 5 (by norm_num) (W.coeff 0 * (u : GF2 5)) = 1
      have hmod4 := (wittTraceZ2_mod4_coeff W (u : GF2 5) htr).2
      rw [← hmod4]
      exact hc1
    · intro u₁ _ u₂ _ h
      exact Units.ext (congr_arg Subtype.val h)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hq1⟩
      have hx_ne : x.1 ≠ 0 := by
        intro hx0
        have hx_zero : x = 0 := Subtype.ext hx0
        rw [hx_zero, hQ0, map_zero, add_zero] at hq1
        exact zero_ne_one hq1
      refine ⟨Units.mk0 x.1 hx_ne, ?_, Subtype.ext rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, x.2, ?_⟩
      change (wittTraceZ2 (WittVector.teichmuller 2 x.1 * (1 + 2 * W))).coeff 1 = 1
      have hmod4 := (wittTraceZ2_mod4_coeff W x.1 x.2).2
      rw [hmod4]
      exact hq1
  dsimp only
  rw [hC_eq]
  rcases hW_pm4 with h4 | hm4 <;> omega

/-- Trace-square vanishing: `∑_{u : (GF2 5)ˣ} (wittTraceZ2 ([u] * U))^2 = 0` in `𝕎 (ZMod 2)`. -/
lemma padic_sum_wittTraceZ2_sq_eq_zero (U : WittVector 2 (GF2 5)) :
    ∑ u : (GF2 5)ˣ, (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * U)) ^ 2 = 0 := by
  apply witt_map_injective
  rw [map_zero, map_sum]
  have hmap_sq : ∀ u : (GF2 5)ˣ,
      WittVector.map (algebraMap (ZMod 2) (GF2 5))
        ((wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * U)) ^ 2) =
      (wittTrace (WittVector.teichmuller 2 (u : GF2 5) * U)) ^ 2 := fun u => by
    rw [map_pow, witt_map_wittTraceZ2]
  simp_rw [hmap_sq]
  have hexp : ∀ u : (GF2 5)ˣ,
      (wittTrace (WittVector.teichmuller 2 (u : GF2 5) * U)) ^ 2 =
      ∑ i : Fin 5, ∑ j : Fin 5,
        ((WittVector.frobenius^[i.val]) U * (WittVector.frobenius^[j.val]) U) *
        WittVector.teichmuller 2 ((u : GF2 5) ^ (2 ^ i.val + 2 ^ j.val)) := by
    intro u
    have htr : wittTrace (WittVector.teichmuller 2 (u : GF2 5) * U) =
        ∑ i : Fin 5, (WittVector.frobenius^[i.val]) U *
          WittVector.teichmuller 2 ((u : GF2 5) ^ (2 ^ i.val)) := by
      simp only [wittTrace]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiter_mul : ∀ m (a b : WittVector 2 (GF2 5)),
          (WittVector.frobenius^[m]) (a * b) = (WittVector.frobenius^[m]) a * (WittVector.frobenius^[m]) b := by
        intro m a b
        induction m with
        | zero => rfl
        | succ m ih => simp [Function.iterate_succ_apply', ih, map_mul]
      rw [hiter_mul, mul_comm]
      congr 1
      ext k
      rw [witt_frobenius_iter_coeff]
      cases k with
      | zero => rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      | succ k =>
        rw [WittVector.teichmuller_coeff_pos (p := 2) _ (k + 1) (Nat.succ_pos k),
          WittVector.teichmuller_coeff_pos (p := 2) _ (k + 1) (Nat.succ_pos k),
          zero_pow (pow_ne_zero _ (by norm_num))]
    rw [htr, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have htm : WittVector.teichmuller 2 ((u : GF2 5) ^ (2 ^ i.val)) *
        WittVector.teichmuller 2 ((u : GF2 5) ^ (2 ^ j.val)) =
        WittVector.teichmuller 2 ((u : GF2 5) ^ (2 ^ i.val + 2 ^ j.val)) := by
      rw [← map_mul, pow_add]
    calc (WittVector.frobenius^[i.val]) U * WittVector.teichmuller 2 ((u : GF2 5) ^ 2 ^ i.val) *
          ((WittVector.frobenius^[j.val]) U * WittVector.teichmuller 2 ((u : GF2 5) ^ 2 ^ j.val))
        = ((WittVector.frobenius^[i.val]) U * (WittVector.frobenius^[j.val]) U) *
          (WittVector.teichmuller 2 ((u : GF2 5) ^ 2 ^ i.val) *
            WittVector.teichmuller 2 ((u : GF2 5) ^ 2 ^ j.val)) := by ring
      _ = _ := by rw [htm]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum]
  have hsum_zero : ∑ u : (GF2 5)ˣ,
      WittVector.teichmuller 2 ((u : GF2 5) ^ (2 ^ i.val + 2 ^ j.val)) = 0 := by
    have hex_g : ∃ g : (GF2 5)ˣ, g ≠ 1 := by
      have hc : 1 < Fintype.card (GF2 5)ˣ := by
        rw [← Nat.card_eq_fintype_card, gf2_units_card (d := 5) (by norm_num)]; norm_num
      exact Fintype.exists_ne_of_one_lt_card hc 1
    obtain ⟨g, hg1⟩ := hex_g
    have hord_g : orderOf g = 31 := by
      have hdvd : orderOf g ∣ 31 := by
        have := orderOf_dvd_natCard g
        rwa [gf2_units_card (d := 5) (by norm_num)] at this
      exact ((Nat.Prime.dvd_iff_eq (by norm_num : Nat.Prime 31)
        (orderOf_eq_one_iff.not.mpr hg1)).mp hdvd).symm
    have hndvd : ¬ (31 ∣ 2 ^ i.val + 2 ^ j.val) := by
      fin_cases i <;> fin_cases j <;> decide
    have hgpow_ne : (g : GF2 5) ^ (2 ^ i.val + 2 ^ j.val) ≠ 1 := by
      intro h1
      have hu1 : g ^ (2 ^ i.val + 2 ^ j.val) = 1 := Units.ext (by simpa using h1)
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hu1
      rw [hord_g] at hdvd
      exact hndvd hdvd
    set S := ∑ u : (GF2 5)ˣ, WittVector.teichmuller 2 ((u : GF2 5) ^ (2 ^ i.val + 2 ^ j.val))
    have hshift : WittVector.teichmuller 2 ((g : GF2 5) ^ (2 ^ i.val + 2 ^ j.val)) * S = S := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_
      change WittVector.teichmuller 2 ((g : GF2 5) ^ (2 ^ i.val + 2 ^ j.val)) *
          WittVector.teichmuller 2 ((u : GF2 5) ^ (2 ^ i.val + 2 ^ j.val)) =
        WittVector.teichmuller 2 (((g * u : (GF2 5)ˣ) : GF2 5) ^ (2 ^ i.val + 2 ^ j.val))
      rw [← map_mul, ← mul_pow, Units.val_mul]
    have hkill : (1 - WittVector.teichmuller 2 ((g : GF2 5) ^ (2 ^ i.val + 2 ^ j.val))) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    ext k
    rw [WittVector.zero_coeff]
    have htr := congr_arg (WittVector.truncate (k + 1)) hkill
    rw [map_mul, map_zero] at htr
    have hunit : IsUnit (WittVector.truncate (k + 1)
        (1 - WittVector.teichmuller 2 ((g : GF2 5) ^ (2 ^ i.val + 2 ^ j.val)))) := by
      apply ringR2_isUnit_of_coeff_zero_ne_zero (by omega)
      rw [WittVector.coeff_truncate, witt_sub_coeff_zero, WittVector.one_coeff_zero,
        WittVector.teichmuller_coeff_zero]
      exact sub_ne_zero.mpr hgpow_ne.symm
    have hS_tr : WittVector.truncate (k + 1) S = 0 := by
      rcases hunit with ⟨u_unit, hu_unit⟩
      rw [← hu_unit] at htr
      have := congr_arg (((u_unit⁻¹ : (RingR2 (k + 1))ˣ) : RingR2 (k + 1)) * ·) htr
      simpa [← mul_assoc] using this
    have := congr_arg (fun z : RingR2 (k + 1) => z.coeff ⟨k, Nat.lt_succ_self k⟩) hS_tr
    rwa [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate] at this
  rw [hsum_zero, mul_zero]

/-! ### Part 4: Cyclotomic Linear Independence (`t' ≥ 4`) and Master Non-Vanishing Theorem -/

/-- Cyclotomic parity obstruction at level `t' ≥ 4`:
if `f : (GF2 5)ˣ → ZMod (2 ^ t')` has an ODD number of values `≡ ±1 (mod 8)`, then
`∑ u, (exp(2π i f(u) / 2^{t'}) + exp(2π i (-f(u)) / 2^{t'})) ≠ 0`. -/
lemma cyclotomic_two_pow_sum_ne_zero {t' : ℕ} (ht' : 4 ≤ t')
    (f : (GF2 5)ˣ → ZMod (2 ^ t'))
    (hoddA : Odd (Finset.univ.filter (fun u : (GF2 5)ˣ =>
      (f u).val % 8 = 1 ∨ (f u).val % 8 = 7)).card) :
    ∑ u : (GF2 5)ˣ,
      (Complex.exp (2 * Real.pi * Complex.I * ((f u).val : ℂ) / (2 ^ t' : ℂ)) +
       Complex.exp (2 * Real.pi * Complex.I * (((-f u).val : ℕ) : ℂ) / (2 ^ t' : ℂ))) ≠ 0 := by
  intro hsum0
  let m : ℕ := 2 ^ t'
  let half : ℕ := 2 ^ (t' - 1)
  have hm_eq : m = 2 * half := by
    change 2 ^ t' = 2 * 2 ^ (t' - 1)
    rw [← pow_succ']; congr 1; omega
  have h8_dvd_half : 8 ∣ half := by
    refine ⟨2 ^ (t' - 4), ?_⟩
    change 2 ^ (t' - 1) = 8 * 2 ^ (t' - 4)
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have h8_dvd_m : 8 ∣ m := hm_eq ▸ dvd_mul_of_dvd_right h8_dvd_half 2
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ_pow : ∀ r : ℕ, ζ ^ r = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) := fun r => by
    simp only [ζ, ← Complex.exp_nat_mul]
    congr 1; ring
  have hζ_half : ζ ^ half = -1 := by
    rw [hζ_pow]
    have hhalf_ne : (half : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    have harg : 2 * Real.pi * Complex.I * (half : ℂ) / (m : ℂ) = Real.pi * Complex.I := by
      rw [hm_eq]; push_cast; field_simp [hhalf_ne]
    rw [harg, Complex.exp_pi_mul_I]
  let b : ℕ → ℕ := fun r =>
    (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val = r)).card +
    (Finset.univ.filter (fun u : (GF2 5)ˣ => (-f u).val = r)).card
  have hpoly_eval : ∑ j ∈ Finset.range half, ((b j : ℚ) - (b (j + half) : ℚ) : ℂ) * ζ ^ j = 0 := by
    have h1 : ∑ u : (GF2 5)ˣ, (ζ ^ (f u).val + ζ ^ (-f u).val) = 0 := by
      have hm_cast : (m : ℂ) = (2 ^ t' : ℂ) := by simp [m]
      simp_rw [hζ_pow, hm_cast]
      exact hsum0
    have h2 : ∑ u : (GF2 5)ˣ, (ζ ^ (f u).val + ζ ^ (-f u).val) =
        ∑ r ∈ Finset.range m, (b r : ℂ) * ζ ^ r := by
      rw [Finset.sum_add_distrib]
      have hcount : ∀ g : (GF2 5)ˣ → ZMod m,
          ∑ u : (GF2 5)ˣ, ζ ^ (g u).val =
          ∑ r ∈ Finset.range m, ((Finset.univ.filter (fun u : (GF2 5)ˣ => (g u).val = r)).card : ℂ) * ζ ^ r := by
        intro g
        calc ∑ u : (GF2 5)ˣ, ζ ^ (g u).val
            = ∑ u : (GF2 5)ˣ, ∑ r ∈ Finset.range m, if (g u).val = r then ζ ^ r else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_ite_eq (Finset.range m) (g u).val (fun r => ζ ^ r),
                ite_eq_left (Finset.mem_range.mpr (ZMod.val_lt (g u)))]
          _ = ∑ r ∈ Finset.range m, ∑ u : (GF2 5)ˣ, if (g u).val = r then ζ ^ r else 0 := Finset.sum_comm
          _ = ∑ r ∈ Finset.range m, ((Finset.univ.filter (fun u : (GF2 5)ˣ => (g u).val = r)).card : ℂ) * ζ ^ r := by
              refine Finset.sum_congr rfl fun r _ => by
                rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      rw [hcount f, hcount (fun u => -f u), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by simp [b, add_mul]
    rw [h2, hm_eq, two_mul, Finset.sum_range_add] at h1
    rw [← h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm half j, pow_add, hζ_half]
    push_cast; ring
  let P : Polynomial ℚ := ∑ j ∈ Finset.range half, Polynomial.C ((b j : ℚ) - (b (j + half) : ℚ)) * Polynomial.X ^ j
  let Φ : Polynomial ℚ := Polynomial.cyclotomic m ℚ
  have hΦ_eq : Φ = Polynomial.X ^ half + 1 := by
    have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (p := 2) (n := t' - 1) Nat.prime_two
    have hpow : 2 ^ (t' - 1 + 1) = m := by change 2 ^ (t' - 1 + 1) = 2 ^ t'; congr 1; omega
    rw [hpow] at h
    rw [show Φ = Polynomial.cyclotomic m ℚ from rfl, h]
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_one, pow_zero, add_comm]
  have hΦ_irr : Irreducible Φ := Polynomial.cyclotomic.irreducible_rat (pow_pos (by norm_num) t')
  have hΦ_eval : Polynomial.aeval ζ Φ = 0 := by
    rw [hΦ_eq]; simp [hζ_half]
  have hP_eval : Polynomial.aeval ζ P = 0 := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    simpa [Rat.cast_sub, Rat.cast_natCast] using hpoly_eval
  have hΦ_dvd_P : Φ ∣ P := by
    by_contra hndvd
    have hcop : IsCoprime Φ P := hΦ_irr.coprime_iff_not_dvd.mpr hndvd
    rcases hcop with ⟨u, v, huv⟩
    have hev := congr_arg (Polynomial.aeval ζ) huv
    rw [map_add, map_mul, map_mul, hΦ_eval, hP_eval, mul_zero, mul_zero, add_zero, map_one] at hev
    exact zero_ne_one hev
  have hP_zero : P = 0 := by
    by_contra hPne
    have hdeg_le : Φ.natDegree ≤ P.natDegree := Polynomial.natDegree_le_of_dvd hΦ_dvd_P hPne
    have hΦ_deg : Φ.natDegree = half := by
      rw [hΦ_eq]
      have hhalf_pos : 0 < half := pow_pos (by norm_num) _
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow half
      · simp [hhalf_pos]
    have hP_deg : P.natDegree < half := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨pow_pos (by norm_num) _, fun j hj => ?_⟩
      refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) (Finset.mem_range.mp hj)
    omega
  have hb_eq : ∀ j < half, b j = b (j + half) := by
    intro j hj
    have hc := congr_arg (fun q : Polynomial ℚ => q.coeff j) hP_zero
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
    have hsum_j : (∑ k ∈ Finset.range half,
        (Polynomial.C ((b k : ℚ) - (b (k + half) : ℚ)) * Polynomial.X ^ k).coeff j) =
        (b j : ℚ) - (b (j + half) : ℚ) := by
      rw [Finset.sum_eq_single j]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
      · intro k _ hkj
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hkj.symm, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    rw [hsum_j] at hc
    exact Nat.cast_injective (R := ℚ) (sub_eq_zero.mp hc)
  have hA_eq_sum : (Finset.univ.filter (fun u : (GF2 5)ˣ =>
      (f u).val % 8 = 1 ∨ (f u).val % 8 = 7)).card =
      ∑ r ∈ (Finset.range m).filter (fun r => r % 8 = 1), b r := by
    have hneg_mod8 : ∀ x : ZMod m, x.val % 8 = 7 ↔ (-x).val % 8 = 1 := by
      intro x
      have hx_lt : x.val < m := ZMod.val_lt x
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hx_pos : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hx0)
        have hneg_val : (-x).val = m - x.val := by
          rw [ZMod.neg_val' x, Nat.mod_eq_of_lt (by omega)]
        rcases h8_dvd_m with ⟨q, hq⟩
        rw [hneg_val]
        omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 8 = 1))
        (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 8 = 7)) := by
      rw [Finset.disjoint_filter]; intro u _ h1 h7; omega
    have hunion : Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 8 = 1 ∨ (f u).val % 8 = 7) =
        (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 8 = 1)) ∪
        (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 8 = 7)) := by
      ext u; simp [Finset.mem_union]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hpart : ∀ g : (GF2 5)ˣ → ZMod m,
        (Finset.univ.filter (fun u : (GF2 5)ˣ => (g u).val % 8 = 1)).card =
        ∑ r ∈ (Finset.range m).filter (fun r => r % 8 = 1),
          (Finset.univ.filter (fun u : (GF2 5)ˣ => (g u).val = r)).card := by
      intro g
      rw [← Finset.card_biUnion]
      · congr 1
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · intro h1; exact ⟨(g u).val, ⟨ZMod.val_lt (g u), h1⟩, rfl⟩
        · rintro ⟨r, ⟨_, hr1⟩, rfl⟩; exact hr1
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro u _ h1 h2
        exact hne (h1.symm.trans h2)
    have h7_eq : Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 8 = 7) =
        Finset.univ.filter (fun u : (GF2 5)ˣ => (-f u).val % 8 = 1) := by
      ext u; simp [hneg_mod8]
    rw [h7_eq, hpart f, hpart (fun u => -f u), ← Finset.sum_add_distrib]
  have hsum_even : Even (∑ r ∈ (Finset.range m).filter (fun r => r % 8 = 1), b r) := by
    have hsplit : ∑ r ∈ (Finset.range m).filter (fun r => r % 8 = 1), b r =
        ∑ j ∈ (Finset.range half).filter (fun j => j % 8 = 1), (b j + b (j + half)) := by
      rw [Finset.sum_filter, Finset.sum_filter, hm_eq, two_mul, Finset.sum_range_add,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmod : (half + j) % 8 = j % 8 := by
        rcases h8_dvd_half with ⟨q, hq⟩; rw [hq]; omega
      rw [add_comm half j] at hmod ⊢
      by_cases hj : j % 8 = 1
      · simp [hj, hmod]
      · simp [hj, hmod]
    rw [hsplit]
    refine ⟨∑ j ∈ (Finset.range half).filter (fun j => j % 8 = 1), b j, ?_⟩
    rw [← two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < half := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [← hb_eq j hjlt, two_mul]
  rw [hA_eq_sum] at hoddA
  exact Nat.not_even_iff_odd.mpr hoddA hsum_even

private lemma gf2_5_trace_zero_units_card :
    (Finset.univ.filter (fun u : (GF2 5)ˣ => gf2Trace 5 (u : GF2 5) = 0)).card = 15 := by
  have htr1 : gf2Trace 5 (1 : GF2 5) = 1 := by
    simp only [gf2Trace, Fin.sum_univ_five, one_pow]
    have h2 : (2 : GF2 5) = 0 := CharP.cast_eq_zero (GF2 5) 2
    linear_combination 2 * h2
  have h16 : (Finset.univ.filter (fun x : GF2 5 => gf2Trace 5 x = 0)).card = 16 := by
    have hadd16 : (Finset.univ.filter (fun x : GF2 5 => gf2Trace 5 x = 0)).card +
        (Finset.univ.filter (fun x : GF2 5 => gf2Trace 5 x = 1)).card = 32 := by
      have hdisj : Disjoint (Finset.univ.filter (fun x : GF2 5 => gf2Trace 5 x = 0))
          (Finset.univ.filter (fun x : GF2 5 => gf2Trace 5 x = 1)) := by
        rw [Finset.disjoint_filter]; intro x _ h0 h1; rw [h0] at h1; exact zero_ne_one h1
      rw [← Finset.card_union_of_disjoint hdisj]
      have huniv : Finset.univ.filter (fun x : GF2 5 => gf2Trace 5 x = 0) ∪
          Finset.univ.filter (fun x : GF2 5 => gf2Trace 5 x = 1) = Finset.univ := by
        ext x; simp [gf2Trace_eq_zero_or_one (d := 5) (by norm_num) x]
      rw [huniv, Finset.card_univ, gf2_fintype_card (d := 5) (by norm_num)]
      norm_num
    have heq16 : (Finset.univ.filter (fun x : GF2 5 => gf2Trace 5 x = 0)).card =
        (Finset.univ.filter (fun x : GF2 5 => gf2Trace 5 x = 1)).card := by
      refine Finset.card_bij (fun x _ => x + 1) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, by rw [gf2Trace_add, hx.2, htr1, zero_add]⟩
      · intro x₁ _ x₂ _ h; exact add_right_cancel h
      · intro y hy
        rw [Finset.mem_filter] at hy
        exact ⟨y + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [gf2Trace_add, hy.2, htr1, gf2_add_self]⟩,
          by rw [add_assoc, gf2_add_self, add_zero]⟩
    omega
  have h15 : (Finset.univ.filter (fun u : (GF2 5)ˣ => gf2Trace 5 (u : GF2 5) = 0)).card + 1 =
      (Finset.univ.filter (fun x : GF2 5 => gf2Trace 5 x = 0)).card := by
    have h0mem : (0 : GF2 5) ∈ Finset.univ.filter (fun x : GF2 5 => gf2Trace 5 x = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, gf2Trace_zero 5⟩
    rw [← Finset.card_erase_add_one h0mem]
    congr 1
    refine Finset.card_bij (fun u _ => (u : GF2 5)) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_erase, Finset.mem_filter]
      exact ⟨u.ne_zero, Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ h; exact Units.ext h
    · intro x hx
      rw [Finset.mem_erase, Finset.mem_filter] at hx
      exact ⟨Units.mk0 x hx.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.2⟩, rfl⟩
  omega

/-- Level-`t'` non-vanishing (`t' ≥ 1`) for `U = 1 + 2 * W`. -/
private lemma padic_cosine_sum_level_ne_zero (t' : ℕ) (ht'_pos : 1 ≤ t')
    (W : WittVector 2 (GF2 5)) :
    let U : WittVector 2 (GF2 5) := 1 + 2 * W
    let f : (GF2 5)ˣ → ZMod (2 ^ t') := fun u =>
      (TruncatedWittVector.zmodEquivTrunc 2 t').symm
        (WittVector.truncate t' (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * U)))
    ∑ u : (GF2 5)ˣ,
      (Complex.exp (2 * Real.pi * Complex.I * ((f u).val : ℂ) / (2 ^ t' : ℂ)) +
       Complex.exp (2 * Real.pi * Complex.I * (((-f u).val : ℕ) : ℂ) / (2 ^ t' : ℂ))) ≠ 0 := by
  intro U f
  have hU_0 : U.coeff 0 = 1 := by
    have hU' : U = 1 + W * ((2 : ℕ) : WittVector 2 (GF2 5)) := by
      simp only [U, Nat.cast_ofNat]; ring
    rw [hU', WittVector.add_coeff_zero, WittVector.one_coeff_zero, WittVector.mul_charP_coeff_zero, add_zero]
  have hf_mod2 : ∀ u : (GF2 5)ˣ, (f u).val % 2 = 0 ↔ gf2Trace 5 (u : GF2 5) = 0 := by
    intro u
    have hc0_eq : ((TruncatedWittVector.zmodEquivTrunc 2 t') (f u)).coeff ⟨0, by omega⟩ =
        (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * U)).coeff 0 := by
      dsimp only [f]
      rw [RingEquiv.apply_symm_apply, WittVector.coeff_truncate]
    have hnat_c0 : ((TruncatedWittVector.zmodEquivTrunc 2 t') (f u)).coeff ⟨0, by omega⟩ =
        ((f u).val : ZMod 2) := by
      have h1 : (TruncatedWittVector.zmodEquivTrunc 2 t') (f u) =
          WittVector.truncate t' ((f u).val : WittVector 2 (ZMod 2)) := by
        calc (TruncatedWittVector.zmodEquivTrunc 2 t') (f u)
            = (TruncatedWittVector.zmodEquivTrunc 2 t') ((f u).val : ZMod (2 ^ t')) := by
              rw [ZMod.natCast_zmod_val]
          _ = ((f u).val : TruncatedWittVector 2 t' (ZMod 2)) := map_natCast _ _
          _ = WittVector.truncate t' ((f u).val : WittVector 2 (ZMod 2)) := (map_natCast _ _).symm
      rw [h1, WittVector.coeff_truncate, witt_natCast_coeff_zero]
    rw [hnat_c0] at hc0_eq
    have hw0 : (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * U)).coeff 0 =
        gf2TraceZ2 5 (by norm_num) (u : GF2 5) := by
      change (if (wittTrace (WittVector.teichmuller 2 (u : GF2 5) * U)).coeff 0 = 0 then (0 : ZMod 2) else 1) =
        if gf2Trace 5 (u : GF2 5) = 0 then 0 else 1
      rw [wittTrace_coeff_zero, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, hU_0, mul_one]
    rw [hw0] at hc0_eq
    constructor
    · intro h0
      have h2dvd : 2 ∣ (f u).val := Nat.dvd_of_mod_eq_zero h0
      have hz : ((f u).val : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr h2dvd
      rw [hc0_eq] at hz
      change (if gf2Trace 5 (u : GF2 5) = 0 then (0 : ZMod 2) else 1) = 0 at hz
      split_ifs at hz with htr
      · exact htr
      · exact absurd hz one_ne_zero
    · intro htr
      have hz : ((f u).val : ZMod 2) = 0 := by
        rw [hc0_eq]
        change (if gf2Trace 5 (u : GF2 5) = 0 then (0 : ZMod 2) else 1) = 0
        simp [htr]
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp hz)
  have h15_even : (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 2 = 0)).card = 15 := by
    have hflt : Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 2 = 0) =
        Finset.univ.filter (fun u : (GF2 5)ˣ => gf2Trace 5 (u : GF2 5) = 0) := by
      ext u; simp [hf_mod2]
    rw [hflt]
    exact gf2_5_trace_zero_units_card
  by_cases ht1 : t' = 1
  · subst ht1
    have hterm1 : ∀ u : (GF2 5)ˣ,
        Complex.exp (2 * Real.pi * Complex.I * ((f u).val : ℂ) / (2 ^ 1 : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * (((-f u).val : ℕ) : ℂ) / (2 ^ 1 : ℂ)) =
        2 * (if (f u).val = 0 then (1 : ℂ) else -1) := by
      intro u
      have hlt : (f u).val < 2 := ZMod.val_lt (f u)
      by_cases h0 : f u = 0
      · rw [h0]; simp; ring
      · have h1 : (f u).val = 1 := by
          have := (ZMod.val_eq_zero (f u)).not.mpr h0; omega
        have hm1 : (-f u).val = 1 := by
          rw [ZMod.neg_val' (f u), h1]
          norm_num
        rw [h1, hm1]
        simp only [pow_one, Nat.cast_one, mul_one, one_ne_zero, ↓reduceIte]
        have harg : 2 * Real.pi * Complex.I / (2 : ℂ) = Real.pi * Complex.I := by ring
        rw [harg, Complex.exp_pi_mul_I]; ring
    simp_rw [hterm1, ← Finset.mul_sum]
    refine mul_ne_zero (by norm_num) ?_
    refine sum_pm_one_odd_ne_zero Finset.univ ?_ _ (fun u _ => by split_ifs <;> simp)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, gf2_units_card (d := 5) (by norm_num)]
    exact ⟨15, by norm_num⟩
  · by_cases ht2 : t' = 2
    · subst ht2
      have hterm2 : ∀ u : (GF2 5)ˣ,
          Complex.exp (2 * Real.pi * Complex.I * ((f u).val : ℂ) / (2 ^ 2 : ℂ)) +
          Complex.exp (2 * Real.pi * Complex.I * (((-f u).val : ℕ) : ℂ) / (2 ^ 2 : ℂ)) =
          if (f u).val % 2 = 0 then 2 * (if (f u).val = 0 then (1 : ℂ) else -1) else 0 := by
        intro u
        have hlt : (f u).val < 4 := ZMod.val_lt (f u)
        by_cases h0 : (f u).val = 0
        · have hf0 : f u = 0 := (ZMod.val_eq_zero (f u)).mp h0
          rw [hf0]
          simp
          ring
        · have hpos : 0 < (f u).val := Nat.pos_of_ne_zero h0
          have hneg : (-f u).val = 4 - (f u).val := by
            rw [ZMod.neg_val' (f u)]
            have hlt' : 2 ^ 2 - (f u).val < 2 ^ 2 := by omega
            rw [Nat.mod_eq_of_lt hlt']
            norm_num
          rw [hneg]
          have hcases : (f u).val = 1 ∨ (f u).val = 2 ∨ (f u).val = 3 := by omega
          rcases hcases with h1 | h2 | h3
          · rw [h1]; simp only [show (1 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte]
            have ha1 : 2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / (2 ^ 2 : ℂ) = Real.pi / 2 * Complex.I := by
              norm_num; ring
            have ha3 : 2 * Real.pi * Complex.I * ((4 - 1 : ℕ) : ℂ) / (2 ^ 2 : ℂ) =
                -(Real.pi / 2 * Complex.I) + 2 * Real.pi * Complex.I := by norm_num; ring
            rw [ha1, ha3, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
              Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]; ring
          · rw [h2]; simp only [show (2 : ℕ) % 2 = 0 by decide, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide]
            have ha2 : 2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / (2 ^ 2 : ℂ) = Real.pi * Complex.I := by
              norm_num; ring
            rw [show (4 - 2 : ℕ) = 2 by norm_num, ha2, Complex.exp_pi_mul_I]; ring
          · rw [h3]; simp only [show (3 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte]
            have ha3 : 2 * Real.pi * Complex.I * ((3 : ℕ) : ℂ) / (2 ^ 2 : ℂ) =
                -(Real.pi / 2 * Complex.I) + 2 * Real.pi * Complex.I := by norm_num; ring
            have ha1 : 2 * Real.pi * Complex.I * ((4 - 3 : ℕ) : ℂ) / (2 ^ 2 : ℂ) = Real.pi / 2 * Complex.I := by
              norm_num; ring
            rw [ha3, ha1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
              Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]; ring
      have hflt_sum : ∑ u : (GF2 5)ˣ,
          (if (f u).val % 2 = 0 then 2 * (if (f u).val = 0 then (1 : ℂ) else -1) else 0) =
          ∑ u ∈ Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 2 = 0),
            2 * (if (f u).val = 0 then (1 : ℂ) else -1) := by
        rw [Finset.sum_filter]
      simp_rw [hterm2]
      rw [hflt_sum, ← Finset.mul_sum]
      refine mul_ne_zero (by norm_num) ?_
      refine sum_pm_one_odd_ne_zero _ (by rw [h15_even]; exact ⟨7, by norm_num⟩) _
        (fun u _ => by split_ifs <;> simp)
    · have ht3_ge : 3 ≤ t' := by omega
      have hC_6_10 := padic_C_eq_six_or_ten W
      dsimp only at hC_6_10
      have hf_mod4 : ∀ u : (GF2 5)ˣ, gf2Trace 5 (u : GF2 5) = 0 →
          ((f u).val % 4 = 2 ↔
            (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * U)).coeff 1 = 1) := by
        intro u htr
        have hfev : (f u).val % 2 = 0 := (hf_mod2 u).mpr htr
        have htr_t' : WittVector.truncate t' ((f u).val : WittVector 2 (ZMod 2)) =
            WittVector.truncate t' (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * U)) := by
          have h1 := RingEquiv.apply_symm_apply (TruncatedWittVector.zmodEquivTrunc 2 t')
            (WittVector.truncate t' (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * U)))
          rw [← h1]
          change WittVector.truncate t' ((f u).val : WittVector 2 (ZMod 2)) =
            TruncatedWittVector.zmodEquivTrunc 2 t' (f u)
          calc WittVector.truncate t' ((f u).val : WittVector 2 (ZMod 2))
              = ((f u).val : TruncatedWittVector 2 t' (ZMod 2)) := map_natCast _ _
            _ = TruncatedWittVector.zmodEquivTrunc 2 t' ((f u).val : ZMod (2 ^ t')) := (map_natCast _ _).symm
            _ = TruncatedWittVector.zmodEquivTrunc 2 t' (f u) := by rw [ZMod.natCast_zmod_val]
        have hc1_eq : ((f u).val : WittVector 2 (ZMod 2)).coeff 1 =
            (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * U)).coeff 1 := by
          have := congr_arg (fun z : TruncatedWittVector 2 t' (ZMod 2) => z.coeff ⟨1, by omega⟩) htr_t'
          rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
        have hc1_nat : ∀ m : ℕ, m % 2 = 0 →
            ((m : WittVector 2 (ZMod 2)).coeff 1 = 1 ↔ m % 4 = 2) := by
          intro m hm
          have hm2 : m = (m / 2) * 2 := by omega
          have h1 : (m : WittVector 2 (ZMod 2)) =
              ((m / 2 : ℕ) : WittVector 2 (ZMod 2)) * ((2 : ℕ) : WittVector 2 (ZMod 2)) := by
            rw [← Nat.cast_mul, ← hm2]
          rw [h1, WittVector.mul_charP_coeff_succ, witt_natCast_coeff_zero]
          have hsq2 : ∀ z : ZMod 2, z ^ 2 = z := fun z => by
            rcases (show z = 0 ∨ z = 1 from by fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]) with rfl | rfl <;> norm_num
          rw [hsq2]
          constructor
          · intro h1'
            have hndvd : ¬ (2 ∣ m / 2) := by
              intro hd; rw [(ZMod.natCast_eq_zero_iff _ 2).mpr hd] at h1'; exact zero_ne_one h1'
            omega
          · intro hmod4
            have hne0 : ((m / 2 : ℕ) : ZMod 2) ≠ 0 := by
              intro h0; have := (ZMod.natCast_eq_zero_iff _ 2).mp h0; omega
            exact zmod2_eq_one_of_ne_zero hne0
        rw [← hc1_eq, hc1_nat (f u).val hfev]
      have hC_card : (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 4 = 2)).card = 6 ∨
          (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 4 = 2)).card = 10 := by
        have hflt_eq : Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 4 = 2) =
            Finset.univ.filter (fun u : (GF2 5)ˣ =>
              gf2Trace 5 (u : GF2 5) = 0 ∧
              (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * (1 + 2 * W))).coeff 1 = 1) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h4
            have h2 : (f u).val % 2 = 0 := by omega
            have htr := (hf_mod2 u).mp h2
            exact ⟨htr, (hf_mod4 u htr).mp h4⟩
          · rintro ⟨htr, hc1⟩
            exact (hf_mod4 u htr).mpr hc1
        rw [hflt_eq]
        exact hC_6_10
      by_cases ht3 : t' = 3
      · subst ht3
        have hcos_term : ∀ u : (GF2 5)ˣ,
            Complex.exp (2 * Real.pi * Complex.I * ((f u).val : ℂ) / (2 ^ 3 : ℂ)) +
            Complex.exp (2 * Real.pi * Complex.I * (((-f u).val : ℕ) : ℂ) / (2 ^ 3 : ℂ)) =
            ((2 * Real.cos (2 * Real.pi * ((f u).val : ℝ) / 8) : ℝ) : ℂ) := by
          intro u
          have hlt : (f u).val < 8 := ZMod.val_lt (f u)
          by_cases h0 : f u = 0
          · simp [h0]; norm_num
          · have hpos : 0 < (f u).val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero (f u)).not.mpr h0)
            have hneg : (-f u).val = 8 - (f u).val := by
              rw [ZMod.neg_val' (f u)]
              have hlt' : 2 ^ 3 - (f u).val < 2 ^ 3 := by omega
              rw [Nat.mod_eq_of_lt hlt']
              norm_num
            rw [hneg]
            have hneg_exp : Complex.exp (2 * Real.pi * Complex.I * (((8 - (f u).val : ℕ) : ℂ)) / (2 ^ 3 : ℂ)) =
                Complex.exp (-(2 * Real.pi * Complex.I * ((f u).val : ℂ) / (2 ^ 3 : ℂ))) := by
              have harg : 2 * Real.pi * Complex.I * (((8 - (f u).val : ℕ) : ℂ)) / (2 ^ 3 : ℂ) =
                  -(2 * Real.pi * Complex.I * ((f u).val : ℂ) / (2 ^ 3 : ℂ)) + 2 * Real.pi * Complex.I := by
                have hsub : (((8 - (f u).val : ℕ) : ℂ)) = 8 - ((f u).val : ℂ) := by
                  exact_mod_cast Nat.cast_sub (le_of_lt hlt)
                rw [hsub]; norm_num; ring
              rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
            rw [hneg_exp]
            have hre : (2 * Real.pi * Complex.I * ((f u).val : ℂ) / (2 ^ 3 : ℂ)) =
                ((2 * Real.pi * ((f u).val : ℝ) / 8 : ℝ) : ℂ) * Complex.I := by
              push_cast; norm_num; ring
            rw [hre, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
            push_cast; ring_nf
        simp_rw [hcos_term, ← Complex.ofReal_sum]
        intro hzero
        have hreal : ∑ u : (GF2 5)ˣ, (2 * Real.cos (2 * Real.pi * ((f u).val : ℝ) / 8)) = 0 :=
          Complex.ofReal_eq_zero.mp hzero
        have heval8 : ∀ u : (GF2 5)ˣ,
            2 * Real.cos (2 * Real.pi * ((f u).val : ℝ) / 8) =
            (if (f u).val = 0 then (2 : ℝ) else if (f u).val = 4 then -2 else 0) +
            (if (f u).val = 1 ∨ (f u).val = 7 then (1 : ℝ) else
             if (f u).val = 3 ∨ (f u).val = 5 then -1 else 0) * Real.sqrt 2 := by
          intro u
          have hlt : (f u).val < 8 := ZMod.val_lt (f u)
          have hcases : (f u).val = 0 ∨ (f u).val = 1 ∨ (f u).val = 2 ∨ (f u).val = 3 ∨
              (f u).val = 4 ∨ (f u).val = 5 ∨ (f u).val = 6 ∨ (f u).val = 7 := by omega
          rcases hcases with h | h | h | h | h | h | h | h <;> rw [h]
          · norm_num
          · norm_num; rw [show 2 * Real.pi / 8 = Real.pi / 4 by ring, Real.cos_pi_div_four]; ring
          · norm_num; rw [show 2 * Real.pi * 2 / 8 = Real.pi / 2 by ring, Real.cos_pi_div_two]
          · norm_num; rw [show 2 * Real.pi * 3 / 8 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
              Real.cos_pi_div_four]; ring
          · norm_num; rw [show 2 * Real.pi * 4 / 8 = Real.pi by ring, Real.cos_pi]; ring
          · norm_num; rw [show 2 * Real.pi * 5 / 8 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
              Real.cos_pi_div_four]; ring
          · norm_num; rw [show 2 * Real.pi * 6 / 8 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
              Real.cos_pi_div_two]; simp
          · norm_num; rw [show 2 * Real.pi * 7 / 8 = 2 * Real.pi - Real.pi / 4 by ring, Real.cos_two_pi_sub,
              Real.cos_pi_div_four]; ring
        simp_rw [heval8, Finset.sum_add_distrib, ← Finset.sum_mul] at hreal
        set p : ℤ := 2 * ((Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val = 0)).card : ℤ) -
            2 * ((Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val = 4)).card : ℤ)
        set q : ℤ := ((Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val = 1 ∨ (f u).val = 7)).card : ℤ) -
            ((Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val = 3 ∨ (f u).val = 5)).card : ℤ)
        have hp_eq : ∑ u : (GF2 5)ˣ, (if (f u).val = 0 then (2 : ℝ) else if (f u).val = 4 then -2 else 0) = (p : ℝ) := by
          have h1 : ∀ u : (GF2 5)ˣ, (if (f u).val = 0 then (2 : ℝ) else if (f u).val = 4 then -2 else 0) =
              (if (f u).val = 0 then (2 : ℝ) else 0) - (if (f u).val = 4 then (2 : ℝ) else 0) := by
            intro u
            by_cases h0 : (f u).val = 0
            · simp [h0]
            · by_cases h4 : (f u).val = 4
              · simp [h4]
              · simp [h0, h4]
          simp_rw [h1]
          rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_ite]
          simp only [Finset.sum_const, nsmul_eq_mul, p]
          push_cast; ring
        have hq_eq : ∑ u : (GF2 5)ˣ, (if (f u).val = 1 ∨ (f u).val = 7 then (1 : ℝ) else
            if (f u).val = 3 ∨ (f u).val = 5 then -1 else 0) = (q : ℝ) := by
          have h1 : ∀ u : (GF2 5)ˣ, (if (f u).val = 1 ∨ (f u).val = 7 then (1 : ℝ) else
              if (f u).val = 3 ∨ (f u).val = 5 then -1 else 0) =
              (if (f u).val = 1 ∨ (f u).val = 7 then (1 : ℝ) else 0) -
              (if (f u).val = 3 ∨ (f u).val = 5 then (1 : ℝ) else 0) := by
            intro u
            by_cases h17 : (f u).val = 1 ∨ (f u).val = 7
            · have hnot : ¬ ((f u).val = 3 ∨ (f u).val = 5) := by omega
              simp [h17, hnot]
            · by_cases h35 : (f u).val = 3 ∨ (f u).val = 5
              · simp [h17, h35]
              · simp [h17, h35]
          simp_rw [h1]
          rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_ite]
          simp only [Finset.sum_const, nsmul_eq_mul, q]
          push_cast; ring
        rw [hp_eq, hq_eq] at hreal
        have hp_ne : p ≠ 0 := by
          have hsum_04 : (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val = 0)).card +
              (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val = 4)).card +
              (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 4 = 2)).card = 15 := by
            rw [← h15_even]
            have hdisj1 : Disjoint (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val = 0))
                (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val = 4)) := by
              rw [Finset.disjoint_filter]; intro u _ h0 h4; omega
            have hdisj2 : Disjoint ((Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val = 0)) ∪
                (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val = 4)))
                (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 4 = 2)) := by
              rw [Finset.disjoint_left]; intro u hu1 hu2
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hu1
              rw [Finset.mem_filter] at hu2
              rcases hu1 with ⟨_, h0⟩ | ⟨_, h4⟩ <;> omega
            rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
            congr 1; ext u
            have hlt : (f u).val < 8 := ZMod.val_lt (f u)
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          rcases hC_card with h6 | h10 <;> omega
        by_cases hq0 : q = 0
        · rw [hq0, Int.cast_zero, zero_mul, add_zero] at hreal
          exact hp_ne (Int.cast_injective (α := ℝ) (by simpa using hreal))
        · apply irrational_sqrt_two
          refine ⟨(-(p : ℚ) / (q : ℚ)), ?_⟩
          have hq_ne : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq0
          push_cast
          exact (eq_div_of_mul_eq hq_ne (by linarith)).symm
      · have ht4 : 4 ≤ t' := by omega
        have hsum_sq_16 : ∑ u : (GF2 5)ˣ, (((f u).val : ZMod 16)) ^ 2 = 0 := by
          have h0 := congr_arg (fun z : WittVector 2 (ZMod 2) =>
            (TruncatedWittVector.zmodEquivTrunc 2 4).symm (WittVector.truncate 4 z))
            (padic_sum_wittTraceZ2_sq_eq_zero U)
          rw [map_zero, map_zero, map_sum, map_sum] at h0
          rw [← h0]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [map_pow, map_pow]
          congr 1
          apply (TruncatedWittVector.zmodEquivTrunc 2 4).injective
          rw [RingEquiv.apply_symm_apply, map_natCast]
          have htr_t' : WittVector.truncate t' ((f u).val : WittVector 2 (ZMod 2)) =
              WittVector.truncate t' (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * U)) := by
            have h1 := RingEquiv.apply_symm_apply (TruncatedWittVector.zmodEquivTrunc 2 t')
              (WittVector.truncate t' (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * U)))
            rw [← h1]
            change WittVector.truncate t' ((f u).val : WittVector 2 (ZMod 2)) =
              TruncatedWittVector.zmodEquivTrunc 2 t' (f u)
            calc WittVector.truncate t' ((f u).val : WittVector 2 (ZMod 2))
                = ((f u).val : TruncatedWittVector 2 t' (ZMod 2)) := map_natCast _ _
              _ = TruncatedWittVector.zmodEquivTrunc 2 t' ((f u).val : ZMod (2 ^ t')) := (map_natCast _ _).symm
              _ = TruncatedWittVector.zmodEquivTrunc 2 t' (f u) := by rw [ZMod.natCast_zmod_val]
          ext i
          have hi : i.val < t' := by omega
          have hcoeff := congr_arg (fun z : TruncatedWittVector 2 t' (ZMod 2) => z.coeff ⟨i.val, hi⟩) htr_t'
          rw [WittVector.coeff_truncate, WittVector.coeff_truncate] at hcoeff
          rw [WittVector.coeff_truncate]
          have hnat4 : (((f u).val : TruncatedWittVector 2 4 (ZMod 2))).coeff i =
              ((f u).val : WittVector 2 (ZMod 2)).coeff i.val := by
            have : ((f u).val : TruncatedWittVector 2 4 (ZMod 2)) =
                WittVector.truncate 4 ((f u).val : WittVector 2 (ZMod 2)) := (map_natCast _ _).symm
            rw [this, WittVector.coeff_truncate]
          rw [hnat4, hcoeff]
        set A := (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 8 = 1 ∨ (f u).val % 8 = 7)).card
        set B := (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 8 = 3 ∨ (f u).val % 8 = 5)).card
        set C := (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 4 = 2)).card
        have hAB : A + B = 16 := by
          have hdisj : Disjoint
              (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 8 = 1 ∨ (f u).val % 8 = 7))
              (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 8 = 3 ∨ (f u).val % 8 = 5)) := by
            rw [Finset.disjoint_filter]; intro u _ h1 h2; omega
          have hunion : (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 8 = 1 ∨ (f u).val % 8 = 7)) ∪
              (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 8 = 3 ∨ (f u).val % 8 = 5)) =
              Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 2 = 1) := by
            ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have hodd_card : (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 2 = 1)).card = 16 := by
            have hd2 : Disjoint (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 2 = 0))
                (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 2 = 1)) := by
              rw [Finset.disjoint_filter]; intro u _ h0 h1; omega
            have hu2 : (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 2 = 0)) ∪
                (Finset.univ.filter (fun u : (GF2 5)ˣ => (f u).val % 2 = 1)) = Finset.univ := by
              ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              omega
            have h31 : (Finset.univ : Finset (GF2 5)ˣ).card = 31 := by
              rw [Finset.card_univ, ← Nat.card_eq_fintype_card, gf2_units_card (d := 5) (by norm_num)]
              norm_num
            rw [← hu2, Finset.card_union_of_disjoint hd2, h15_even] at h31
            omega
          rw [← hodd_card, ← hunion, Finset.card_union_of_disjoint hdisj]
        have hsq_mod16 : ∀ u : (GF2 5)ˣ, (((f u).val : ZMod 16)) ^ 2 =
            (if (f u).val % 8 = 1 ∨ (f u).val % 8 = 7 then (1 : ZMod 16) else 0) +
            (if (f u).val % 8 = 3 ∨ (f u).val % 8 = 5 then (9 : ZMod 16) else 0) +
            (if (f u).val % 4 = 2 then (4 : ZMod 16) else 0) := by
          intro u
          have hm16 : ∀ k : ℕ, ((k : ZMod 16)) ^ 2 = (((k % 16 : ℕ) : ZMod 16)) ^ 2 := fun k => by
            congr 1; exact (ZMod.natCast_mod k 16).symm
          rw [hm16]
          have hlt : (f u).val % 16 < 16 := Nat.mod_lt _ (by norm_num)
          have h8 : (f u).val % 8 = ((f u).val % 16) % 8 := by omega
          have h4 : (f u).val % 4 = ((f u).val % 16) % 4 := by omega
          rw [h8, h4]
          generalize (f u).val % 16 = r at hlt
          interval_cases r <;> decide
        simp_rw [hsq_mod16] at hsum_sq_16
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_ite, Finset.sum_ite] at hsum_sq_16
        simp only [Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero] at hsum_sq_16
        have h16_dvd : 16 ∣ A * 1 + B * 9 + C * 4 := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          exact hsum_sq_16
        have hoddA : Odd A := by
          rcases h16_dvd with ⟨k, hk⟩
          rcases hC_card with h6 | h10
          · exact ⟨(A - 1) / 2, by omega⟩
          · exact ⟨(A - 1) / 2, by omega⟩
        exact cyclotomic_two_pow_sum_ne_zero ht4 f hoddA

/-- Master non-vanishing theorem for degree-62 character sums on `H_n`:
for every `n ≥ 1` and `a, b : RingR2 n`, the character sum
`∑ u : (GF2 5)ˣ, (e_{2^n}(Tr([u] b a)) + e_{2^n}(Tr(-[u] b a)))` is nonzero! -/
theorem padic_cosine_sum_ne_zero {n : ℕ} (_hn : 1 ≤ n) (b a : RingR2 n) :
    ∑ u : (GF2 5)ˣ,
      (Complex.exp (2 * Real.pi * Complex.I *
          ((ringR2Trace n (c62ToRingR2 n (1, u) * (b * a))).val : ℂ) / (2 ^ n : ℂ)) +
       Complex.exp (2 * Real.pi * Complex.I *
          ((ringR2Trace n (c62ToRingR2 n (-1, u) * (b * a))).val : ℂ) / (2 ^ n : ℂ))) ≠ 0 := by
  by_cases hba : b * a = 0
  · rw [hba]
    simp only [mul_zero, map_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div,
      Complex.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card, gf2_units_card (d := 5) (by norm_num)]
    norm_num
  · obtain ⟨x, hx⟩ := WittVector.truncateFun_surjective (p := 2) (n := n) (R := GF2 5) (b * a)
    have hx' : WittVector.truncate n x = b * a := hx
    have hex_nz : ∃ k : ℕ, k < n ∧ x.coeff k ≠ 0 := by
      by_contra hall; push Not at hall; apply hba; rw [← hx']
      ext i; rw [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate]; exact hall i.val i.isLt
    classical
    obtain ⟨v, hvn, hxv_ne, hlt_zero⟩ : ∃ v : ℕ, v < n ∧ x.coeff v ≠ 0 ∧ ∀ i < v, x.coeff i = 0 := by
      refine ⟨Nat.find hex_nz, (Nat.find_spec hex_nz).1, (Nat.find_spec hex_nz).2, fun i hi => ?_⟩
      by_contra hni
      exact Nat.find_min hex_nz hi ⟨lt_trans hi (Nat.find_spec hex_nz).1, hni⟩
    obtain ⟨U₀, hU₀⟩ := witt_exists_mul_two_pow_of_coeff_zero hlt_zero
    have hU₀_0 : U₀.coeff 0 ≠ 0 := by
      intro h0
      have hcv : x.coeff v = (U₀.coeff 0) ^ (2 ^ v) := by
        rw [hU₀]; simpa using WittVector.mul_pow_charP_coeff_succ (p := 2) U₀ (m := 0) (n := v)
      rw [h0, zero_pow (pow_ne_zero v (by norm_num))] at hcv
      exact hxv_ne hcv
    obtain ⟨u₀, W, hU_form⟩ : ∃ (u₀ : (GF2 5)ˣ) (W : WittVector 2 (GF2 5)),
        WittVector.teichmuller 2 (u₀ : GF2 5) * U₀ = 1 + 2 * W := by
      let u₀' : (GF2 5)ˣ := (Units.mk0 (U₀.coeff 0) hU₀_0)⁻¹
      have hU_0 : (WittVector.teichmuller 2 (u₀' : GF2 5) * U₀).coeff 0 = 1 := by
        rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
        change (U₀.coeff 0)⁻¹ * U₀.coeff 0 = 1
        exact inv_mul_cancel₀ hU₀_0
      have hsub0 : (WittVector.teichmuller 2 (u₀' : GF2 5) * U₀ - 1).coeff 0 = 0 := by
        rw [witt_sub_coeff_zero, hU_0, WittVector.one_coeff_zero, sub_self]
      refine ⟨u₀', wittDivTwo (WittVector.teichmuller 2 (u₀' : GF2 5) * U₀ - 1), ?_⟩
      have h1 := wittDivTwo_mul_two hsub0
      linear_combination -h1
    obtain ⟨t', ht'_pos, hn_eq⟩ : ∃ t' : ℕ, 1 ≤ t' ∧ n = v + t' := ⟨n - v, by omega, by omega⟩
    let f : (GF2 5)ˣ → ZMod (2 ^ t') := fun u =>
      (TruncatedWittVector.zmodEquivTrunc 2 t').symm
        (WittVector.truncate t' (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * (1 + 2 * W))))
    have hterm_eq : ∀ u : (GF2 5)ˣ,
        Complex.exp (2 * Real.pi * Complex.I *
            ((ringR2Trace n (c62ToRingR2 n (1, u * u₀) * (b * a))).val : ℂ) / (2 ^ n : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I *
            ((ringR2Trace n (c62ToRingR2 n (-1, u * u₀) * (b * a))).val : ℂ) / (2 ^ n : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((f u).val : ℂ) / (2 ^ t' : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * (((-f u).val : ℕ) : ℂ) / (2 ^ t' : ℂ)) := by
      intro u
      have htr_pos : ringR2Trace n (c62ToRingR2 n (1, u * u₀) * (b * a)) =
          ((2 ^ v * (f u).val : ℕ) : ZMod (2 ^ n)) := by
        have harg : c62ToRingR2 n (1, u * u₀) * (b * a) =
            WittVector.truncate n ((WittVector.teichmuller 2 (u : GF2 5) * (1 + 2 * W)) * 2 ^ v) := by
          rw [← hx', hU₀, ← hU_form]
          have hc1 : c62ToRingR2 n (1, u * u₀) =
              WittVector.truncate n (WittVector.teichmuller 2 ((u * u₀ : (GF2 5)ˣ) : GF2 5)) := by
            simp [c62ToRingR2]
          rw [hc1, ← map_mul (WittVector.truncate n)]
          congr 1
          rw [Units.val_mul, map_mul (WittVector.teichmuller 2)]
          ring
        rw [harg, ringR2Trace_truncate]
        have hmul_tr : wittTraceZ2 ((WittVector.teichmuller 2 (u : GF2 5) * (1 + 2 * W)) * 2 ^ v) =
            wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * (1 + 2 * W)) *
              ((2 : ℕ) : WittVector 2 (ZMod 2)) ^ v := by
          have := wittTraceZ2_mul_nat (2 ^ v) (WittVector.teichmuller 2 (u : GF2 5) * (1 + 2 * W))
          simpa [Nat.cast_pow] using this
        rw [hmul_tr]
        apply (TruncatedWittVector.zmodEquivTrunc 2 n).injective
        rw [RingEquiv.apply_symm_apply]
        have hcompat : WittVector.truncate t' ((f u).val : WittVector 2 (ZMod 2)) =
            WittVector.truncate t' (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * (1 + 2 * W))) := by
          have h1 := RingEquiv.apply_symm_apply (TruncatedWittVector.zmodEquivTrunc 2 t')
            (WittVector.truncate t' (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * (1 + 2 * W))))
          rw [← h1]
          change WittVector.truncate t' ((f u).val : WittVector 2 (ZMod 2)) =
            TruncatedWittVector.zmodEquivTrunc 2 t' (f u)
          calc WittVector.truncate t' ((f u).val : WittVector 2 (ZMod 2))
              = ((f u).val : TruncatedWittVector 2 t' (ZMod 2)) := map_natCast _ _
            _ = TruncatedWittVector.zmodEquivTrunc 2 t' ((f u).val : ZMod (2 ^ t')) := (map_natCast _ _).symm
            _ = TruncatedWittVector.zmodEquivTrunc 2 t' (f u) := by rw [ZMod.natCast_zmod_val]
        have hdiff_zero : ∀ i < t',
            (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * (1 + 2 * W)) -
              ((f u).val : WittVector 2 (ZMod 2))).coeff i = 0 := by
          intro i hi
          have h0 : WittVector.truncate t'
              (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * (1 + 2 * W)) -
                ((f u).val : WittVector 2 (ZMod 2))) = 0 := by
            rw [map_sub, hcompat, sub_self]
          have := congr_arg (fun z : TruncatedWittVector 2 t' (ZMod 2) => z.coeff ⟨i, hi⟩) h0
          rwa [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate] at this
        have htr_mul_eq : WittVector.truncate n
            (wittTraceZ2 (WittVector.teichmuller 2 (u : GF2 5) * (1 + 2 * W)) *
              ((2 : ℕ) : WittVector 2 (ZMod 2)) ^ v) =
            WittVector.truncate n (((f u).val : WittVector 2 (ZMod 2)) *
              ((2 : ℕ) : WittVector 2 (ZMod 2)) ^ v) := by
          apply sub_eq_zero.mp
          rw [← map_sub, ← sub_mul]
          ext i
          rw [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate]
          by_cases hiv : i.val < v
          · exact WittVector.mul_pow_charP_coeff_zero (p := 2) _ hiv
          · have hsub_i : i.val = (i.val - v) + v := by omega
            rw [hsub_i, WittVector.mul_pow_charP_coeff_succ, hdiff_zero (i.val - v) (by omega),
              zero_pow (pow_ne_zero v (by norm_num))]
        rw [htr_mul_eq, map_mul, map_pow, map_natCast, map_natCast, map_natCast]
        push_cast; ring
      have htr_neg : ringR2Trace n (c62ToRingR2 n (-1, u * u₀) * (b * a)) =
          -(ringR2Trace n (c62ToRingR2 n (1, u * u₀) * (b * a))) := by
        have hneg : c62ToRingR2 n (-1, u * u₀) * (b * a) = -(c62ToRingR2 n (1, u * u₀) * (b * a)) := by
          simp [c62ToRingR2]
        rw [hneg, map_neg]
      have hval_pos : (ringR2Trace n (c62ToRingR2 n (1, u * u₀) * (b * a))).val = 2 ^ v * (f u).val := by
        rw [htr_pos]
        have hlt : 2 ^ v * (f u).val < 2 ^ n := by
          rw [hn_eq, pow_add]
          exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (f u)) (pow_pos (by norm_num) v)
        exact ZMod.val_natCast_of_lt hlt
      have hval_neg : (ringR2Trace n (c62ToRingR2 n (-1, u * u₀) * (b * a))).val = 2 ^ v * (-f u).val := by
        rw [htr_neg, htr_pos]
        have heq_neg : -((2 ^ v * (f u).val : ℕ) : ZMod (2 ^ n)) =
            ((2 ^ v * (-f u).val : ℕ) : ZMod (2 ^ n)) := by
          have h1 : ((2 ^ v * (f u).val : ℕ) : ZMod (2 ^ n)) +
              ((2 ^ v * (-f u).val : ℕ) : ZMod (2 ^ n)) = 0 := by
            rw [← Nat.cast_add, ← mul_add]
            by_cases hfu0 : f u = 0
            · simp [hfu0]
            · have hpos : 0 < (f u).val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero (f u)).not.mpr hfu0)
              have hneg : (-f u).val = 2 ^ t' - (f u).val := by
                rw [ZMod.neg_val' (f u), Nat.mod_eq_of_lt (by have := ZMod.val_lt (f u); omega)]
              rw [hneg, Nat.add_sub_of_le (le_of_lt (ZMod.val_lt (f u))),
                ← pow_add, ← hn_eq, ZMod.natCast_self]
          exact (eq_neg_of_add_eq_zero_right h1).symm
        rw [heq_neg]
        have hlt : 2 ^ v * (-f u).val < 2 ^ n := by
          rw [hn_eq, pow_add]
          exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (-f u)) (pow_pos (by norm_num) v)
        exact ZMod.val_natCast_of_lt hlt
      rw [hval_pos, hval_neg]
      have h2v_ne : (2 ^ v : ℂ) ≠ 0 := pow_ne_zero v (by norm_num)
      have h2t_ne : (2 ^ t' : ℂ) ≠ 0 := pow_ne_zero t' (by norm_num)
      have h2n_split : (2 ^ n : ℂ) = (2 ^ v : ℂ) * (2 ^ t' : ℂ) := by
        rw [hn_eq, pow_add]
      congr 1 <;> congr 1 <;> (rw [h2n_split]; push_cast; field_simp [h2v_ne, h2t_ne])
    rw [← Fintype.sum_equiv (Equiv.mulRight u₀) _ _ (fun u => (hterm_eq u).symm)]
    exact padic_cosine_sum_level_ne_zero t' ht'_pos W

end MoretoZeros.Proofs
