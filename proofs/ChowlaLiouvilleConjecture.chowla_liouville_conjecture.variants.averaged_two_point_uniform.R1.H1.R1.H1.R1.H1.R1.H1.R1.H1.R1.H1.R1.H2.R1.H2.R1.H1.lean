import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @chunter18

/-!
# Sieve density of the intervals `[P_j, Q_j]` (H1 of the split of Proposition 1)

For `[P_j, Q_j] = [⌊exp(j^{4j} L^{2j-1})⌋, ⌊exp(j^{4j+2} L^{2j})⌋]` we show
`∑_j ∏_{P_j ≤ p ≤ Q_j} (1 - 1/p) → 0` as `L → ∞`, uniformly in the number of intervals.

* Mertens' first theorem with explicit constants:
  `log n - 7 ≤ ∑_{p ≤ n} log p / p ≤ log n + log 4`. The upper bound comes from Legendre's
  formula `v_p(n!) ≥ ⌊n/p⌋`, `log n! ≤ n log n` and Chebyshev's `θ(n) ≤ n log 4` (Mathlib). The
  lower bound comes from `v_p(n!) ≤ n/(p-1)`, `log n! ≥ n log n - n` and the telescoping bound
  `∑ log m/(m(m-1)) ≤ 6`.
* Squaring blocks: `∑_{y < p ≤ y²} 1/p ≥ 1/2 - 5/log y`, hence over `y < p ≤ y^{2^K}` the sum is
  at least `K/2 - 1` once `log y ≥ 10`.
* `∏ (1 - 1/p) ≤ exp(-∑ 1/p)` gives, for `log Q / log P = r`,
  `∏_{P ≤ p ≤ Q} (1 - 1/p) ≤ e (r/2)^{-7/10}` (using `e^{-1/2} ≤ 2^{-7/10}`).
* With `r = j² L`, the sum over `j` is at most `e (L/2)^{-7/10} ∑ j^{-7/5} → 0`.
-/

namespace OMA.P1SV

open Finset Real

lemma logfact (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ p ∈ Nat.primesLE n, ((n.factorial).factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  rw [Finsupp.sum_of_support_subset _ (s := Nat.primesLE n)]
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩
  · intro p _; simp

lemma fact_lower (p n : ℕ) (hp : p.Prime) : ((n / p : ℕ) : ℝ) ≤ ((n.factorial).factorization p : ℝ) := by
  have h := Nat.factorization_factorial hp (b := Nat.log p n + 2) (n := n) (by omega)
  rw [h]
  have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
  have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) hmem
  simp only [pow_one] at this
  exact_mod_cast this

lemma fact_upper (p n : ℕ) (hp : p.Prime) :
    ((n.factorial).factorization p : ℝ) ≤ (n : ℝ) / (p - 1) := by
  have h := Nat.factorization_factorial_le_div_pred hp n
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  calc ((n.factorial).factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    _ = (n : ℝ) / (p - 1) := by rw [Nat.cast_sub hp.one_le]; simp

/-- Mertens, upper: `∑_{p ≤ n} log p / p ≤ log n + log 4`. -/
lemma S_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast Nat.factorial_le_pow n)
  have h2 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p ≤ Real.log (n.factorial : ℝ) := by
    rw [logfact]
    apply Finset.sum_le_sum; intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have := fact_lower p n hpp
    have h3 : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have := Nat.lt_div_mul_add hpp.pos (a := n)
      rw [sub_le_iff_le_add, div_le_iff₀ hp0]
      have : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast this
      linarith
    linarith
  have h3 : Chebyshev.theta n ≤ Real.log 4 * n := Chebyshev.theta_le_log4_mul_x (by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at h3
  have e : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p =
      n * ∑ p ∈ Nat.primesLE n, Real.log p / p - ∑ p ∈ Nat.primesLE n, Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _; ring
  rw [e] at h2
  have : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ n * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left this hn0

lemma tele_pt (m : ℝ) (hm : 2 ≤ m) :
    Real.log m / (m * (m - 1)) ≤ 6 * (1 / Real.sqrt (m - 1) - 1 / Real.sqrt m) := by
  set a := Real.sqrt (m - 1) with ha
  set b := Real.sqrt m with hb
  have ha2 : a ^ 2 = m - 1 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = m := Real.sq_sqrt (by linarith)
  have ha1 : 1 ≤ a := by rw [ha]; exact Real.one_le_sqrt.mpr (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hb2a : b ≤ 2 * a := by nlinarith
  have hlog : Real.log m ≤ 2 * b := by
    have : Real.log m = 2 * Real.log b := by
      rw [← hb2, Real.log_pow]; norm_num
    rw [this]
    have := Real.log_le_sub_one_of_pos hb0
    linarith
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hsum : b - a = 1 / (a + b) := by
    field_simp; nlinarith
  have hrhs : 6 * (1 / a - 1 / b) = 6 / (a * b * (a + b)) := by
    rw [show 1 / a - 1 / b = (b - a) / (a * b) by field_simp, hsum]; field_simp
  rw [hrhs, show m * (m - 1) = b ^ 2 * a ^ 2 by rw [hb2, ha2]]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : Real.log m * (a * b * (a + b)) ≤ 2 * b * (a * b * (a + b)) :=
    mul_le_mul_of_nonneg_right hlog (by positivity)
  have h2 : 2 * b * (a * b * (a + b)) ≤ 6 * (b ^ 2 * a ^ 2) := by
    have : a + b ≤ 3 * a := by linarith
    have hp : 0 ≤ 2 * b * (a * b) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hp]
  linarith

lemma tele (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 2 n, Real.log m / (m * (m - 1)) ≤ 6 - 6 / Real.sqrt n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have := ih hk
      have hpt := tele_pt ((k + 1 : ℕ) : ℝ) (by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast; linarith)
      have e : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
      rw [e] at hpt ⊢
      have e2 : 6 * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) =
          6 / Real.sqrt (k : ℝ) - 6 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by ring
      rw [e2] at hpt
      linarith

lemma E_bound (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Real.log p / (p * (p - 1)) ≤ 6 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hsub : Nat.primesLE n ⊆ Finset.Icc 2 n := by
    intro p hp
    have := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨this.2.two_le, this.1⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun m : ℕ => Real.log m / (m * (m - 1))) (fun m hm _ => by
      have := (Finset.mem_Icc.mp hm).1
      have h2 : (2 : ℝ) ≤ m := by exact_mod_cast this
      apply div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith))
  have := tele n hn
  have : 0 ≤ 6 / Real.sqrt n := by positivity
  linarith

/-- Mertens, lower: `log n - 7 ≤ ∑_{p ≤ n} log p / p`. -/
lemma S_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log n - 7 ≤ ∑ p ∈ Nat.primesLE n, Real.log p / p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : n * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hn0.le n
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have := Real.log_le_log (by positivity) h
    rw [Real.log_exp, Real.log_div (by positivity) hf.ne', Real.log_pow] at this
    linarith
  have h2 : Real.log (n.factorial : ℝ) ≤ ∑ p ∈ Nat.primesLE n, (n : ℝ) / (p - 1) * Real.log p := by
    rw [logfact]
    apply Finset.sum_le_sum; intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    exact mul_le_mul_of_nonneg_right (fact_upper p n hpp) (Real.log_nonneg (by exact_mod_cast hpp.one_le))
  have e : ∑ p ∈ Nat.primesLE n, (n : ℝ) / (p - 1) * Real.log p =
      n * (∑ p ∈ Nat.primesLE n, Real.log p / p + ∑ p ∈ Nat.primesLE n, Real.log p / (p * (p - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have h3 := E_bound n
  rw [e] at h2
  have : (n : ℝ) * (Real.log n - 7) ≤ n * ∑ p ∈ Nat.primesLE n, Real.log p / p := by nlinarith
  exact le_of_mul_le_mul_left this hn0

noncomputable def Tp (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p

lemma primesLE_mono {m n : ℕ} (h : m ≤ n) : Nat.primesLE m ⊆ Nat.primesLE n := by
  intro p hp
  have := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨this.1.trans h, this.2⟩

lemma block (y : ℝ) (hy : Real.exp 10 ≤ y) :
    1 / 2 - 5 / Real.log y ≤ Tp ⌊y ^ 2⌋₊ - Tp ⌊y⌋₊ := by
  have hy1 : 1 ≤ y := le_trans (Real.one_le_exp (by norm_num)) hy
  have hly : 10 ≤ Real.log y := by rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) hy
  have hyy : y ≤ y ^ 2 := by nlinarith
  have hfl : ⌊y⌋₊ ≤ ⌊y ^ 2⌋₊ := Nat.floor_le_floor hyy
  have hsub := primesLE_mono hfl
  -- floors
  have hf1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hf2 : 1 ≤ ⌊y ^ 2⌋₊ := le_trans hf1 hfl
  have hfy : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hfy2 : y ^ 2 / 2 ≤ (⌊y ^ 2⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (y ^ 2)
    have h2 : (2 : ℝ) ≤ y := le_trans (by have := Real.add_one_le_exp 10; linarith) hy
    nlinarith
  have hS1 := S_upper ⌊y⌋₊ hf1
  have hS2 := S_lower ⌊y ^ 2⌋₊ hf2
  have hl1 : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y := Real.log_le_log (by exact_mod_cast hf1) hfy
  have hl2 : Real.log (y ^ 2) - Real.log 2 ≤ Real.log (⌊y ^ 2⌋₊ : ℝ) := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    exact Real.log_le_log (by positivity) hfy2
  have hlog2 := Real.log_two_lt_d9
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hly2 : Real.log (y ^ 2) = 2 * Real.log y := by rw [Real.log_pow]; norm_num
  -- the sum over the new primes
  have hdiff : Tp ⌊y ^ 2⌋₊ - Tp ⌊y⌋₊ = ∑ p ∈ Nat.primesLE ⌊y ^ 2⌋₊ \ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / p := by
    unfold Tp; rw [Finset.sum_sdiff_eq_sub hsub]
  have hdiffS : ∑ p ∈ Nat.primesLE ⌊y ^ 2⌋₊ \ Nat.primesLE ⌊y⌋₊, Real.log p / p =
      ∑ p ∈ Nat.primesLE ⌊y ^ 2⌋₊, Real.log p / p - ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log p / p :=
    Finset.sum_sdiff_eq_sub hsub
  have hpt : ∀ p ∈ Nat.primesLE ⌊y ^ 2⌋₊ \ Nat.primesLE ⌊y⌋₊,
      Real.log p / p / (2 * Real.log y) ≤ (1 : ℝ) / p := by
    intro p hp
    have hp' := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.2.pos
    have hpy : (p : ℝ) ≤ y ^ 2 := by
      have : (p : ℝ) ≤ (⌊y ^ 2⌋₊ : ℝ) := by exact_mod_cast hp'.1
      exact this.trans (Nat.floor_le (by positivity))
    have hlp : Real.log p ≤ 2 * Real.log y := by
      rw [← hly2]; exact Real.log_le_log hp0 hpy
    rw [div_div, div_le_div_iff₀ (by positivity) hp0]
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp'.2.one_le)]
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.sum_div, hdiffS] at hsum
  rw [hdiff]
  refine le_trans ?_ hsum
  rw [le_div_iff₀ (by linarith)]
  have : 5 / Real.log y * (2 * Real.log y) = 10 := by field_simp; ring
  nlinarith

lemma chain (y : ℝ) (hy : Real.exp 10 ≤ y) (K : ℕ) :
    (K : ℝ) / 2 - 10 / Real.log y * (1 - (1 / 2) ^ K) ≤ Tp ⌊y ^ (2 ^ K)⌋₊ - Tp ⌊y⌋₊ := by
  have hy1 : 1 ≤ y := le_trans (Real.one_le_exp (by norm_num)) hy
  have hly : 10 ≤ Real.log y := by rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) hy
  induction K with
  | zero => simp
  | succ K ih =>
    set z := y ^ (2 ^ K) with hz
    have hzy : y ≤ z := by
      rw [hz]; calc y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ (2 ^ K) := pow_le_pow_right₀ hy1 (Nat.one_le_two_pow)
    have hb := block z (hy.trans hzy)
    have hz2 : y ^ (2 ^ (K + 1)) = z ^ 2 := by rw [hz, ← pow_mul, pow_succ]
    have hlz : Real.log z = 2 ^ K * Real.log y := by rw [hz, Real.log_pow]; push_cast; ring
    rw [hz2]
    have e : 5 / Real.log z = 5 / Real.log y * (1 / 2) ^ K := by
      rw [hlz]; field_simp; rw [← mul_pow]; norm_num
    rw [e] at hb
    have : (1 / 2 : ℝ) ^ (K + 1) = (1 / 2) ^ K / 2 := by rw [pow_succ]; ring
    rw [this]
    push_cast
    have h10 : 10 / Real.log y = 2 * (5 / Real.log y) := by ring
    rw [h10] at ih ⊢
    linarith [ih, hb]

lemma prod_le_exp (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    ∏ p ∈ s, (1 - (1 : ℝ) / p) ≤ Real.exp (-∑ p ∈ s, (1 : ℝ) / p) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    have : (1 : ℝ) ≤ p := by exact_mod_cast hs p hp
    have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; exact this
    linarith
  · intro p _
    have := Real.add_one_le_exp (-((1 : ℝ) / p))
    linarith

lemma prod_mono (A B : Finset ℕ) (hBA : B ⊆ A) (hA : ∀ p ∈ A, 1 ≤ p) :
    ∏ p ∈ A, (1 - (1 : ℝ) / p) ≤ ∏ p ∈ B, (1 - (1 : ℝ) / p) := by
  have h01 : ∀ p ∈ A, 0 ≤ 1 - (1 : ℝ) / p ∧ 1 - (1 : ℝ) / p ≤ 1 := by
    intro p hp
    have : (1 : ℝ) ≤ p := by exact_mod_cast hA p hp
    have h1 : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; exact this
    have h2 : 0 ≤ (1 : ℝ) / p := by positivity
    constructor <;> linarith
  rw [← Finset.prod_sdiff hBA]
  have hle : ∏ p ∈ A \ B, (1 - (1 : ℝ) / p) ≤ 1 :=
    Finset.prod_le_one (fun p hp => (h01 p (Finset.mem_sdiff.mp hp).1).1)
      (fun p hp => (h01 p (Finset.mem_sdiff.mp hp).1).2)
  have hnn : 0 ≤ ∏ p ∈ B, (1 - (1 : ℝ) / p) :=
    Finset.prod_nonneg (fun p hp => (h01 p (hBA hp)).1)
  nlinarith

lemma interval_bound (a b : ℝ) (ha : 10 ≤ a) (hab : a ≤ b) :
    ∏ p ∈ (Finset.Icc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p) ≤
      Real.exp 1 * (b / a / 2) ^ (-(7 / 10 : ℝ)) := by
  have ha0 : 0 < a := by linarith
  set y := Real.exp a with hy
  have hy10 : Real.exp 10 ≤ y := Real.exp_le_exp.mpr ha
  have hy1 : 1 ≤ y := Real.one_le_exp (by linarith)
  have hly : Real.log y = a := Real.log_exp a
  set r := b / a with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ ha0]; linarith
  set K := Nat.log 2 ⌊r⌋₊ with hK
  have hfr : ⌊r⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by exact_mod_cast hr1)
    omega
  have hK1 : ((2 ^ K : ℕ) : ℝ) ≤ r := by
    have := Nat.pow_log_le_self 2 hfr
    exact (by exact_mod_cast this : ((2 ^ K : ℕ) : ℝ) ≤ ⌊r⌋₊).trans (Nat.floor_le (by linarith))
  have hK2 : r / 2 < (2 : ℝ) ^ K := by
    have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊r⌋₊
    have h2 : (⌊r⌋₊ : ℝ) + 1 ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 := Nat.lt_floor_add_one r
    push_cast at h2
    rw [pow_succ] at h2
    linarith
  have hK1' : (2 : ℝ) ^ K ≤ r := by exact_mod_cast hK1
  -- y^(2^K) ≤ exp b
  have hyK : y ^ (2 ^ K) ≤ Real.exp b := by
    rw [hy, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : ((2 ^ K : ℕ) : ℝ) * a ≤ b := by
      have := mul_le_mul_of_nonneg_right hK1 ha0.le
      rwa [hr, div_mul_cancel₀ _ ha0.ne'] at this
    simpa using this
  have hyyK : y ≤ y ^ (2 ^ K) := by
    calc y = y ^ 1 := (pow_one y).symm
      _ ≤ y ^ (2 ^ K) := pow_le_pow_right₀ hy1 Nat.one_le_two_pow
  have hsub : Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊y ^ (2 ^ K)⌋₊ := primesLE_mono (Nat.floor_le_floor hyyK)
  set B := Nat.primesLE ⌊y ^ (2 ^ K)⌋₊ \ Nat.primesLE ⌊y⌋₊ with hB
  have hBA : B ⊆ (Finset.Icc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime := by
    intro p hp
    rw [hB, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, hp.1.1.trans (Nat.floor_le_floor hyK)⟩, hp.1.2⟩
    by_contra hc; push Not at hc
    exact hp.2 ⟨hc.le, hp.1.2⟩
  have hA1 : ∀ p ∈ (Finset.Icc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime, 1 ≤ p :=
    fun p hp => (Finset.mem_filter.mp hp).2.one_le
  have hB1 : ∀ p ∈ B, 1 ≤ p := fun p hp => hA1 p (hBA hp)
  have hsumB : ∑ p ∈ B, (1 : ℝ) / p = Tp ⌊y ^ (2 ^ K)⌋₊ - Tp ⌊y⌋₊ := by
    rw [hB]; unfold Tp; rw [Finset.sum_sdiff_eq_sub hsub]
  have hch := chain y hy10 K
  rw [hly] at hch
  have hq : 0 ≤ 1 - (1 / 2 : ℝ) ^ K ∧ 1 - (1 / 2 : ℝ) ^ K ≤ 1 := by
    constructor
    · have : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · have : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
      linarith
  have h10 : 10 / a ≤ 1 := by rw [div_le_one ha0]; exact ha
  have hsumlow : (K : ℝ) / 2 - 1 ≤ ∑ p ∈ B, (1 : ℝ) / p := by
    rw [hsumB]
    have : 10 / a * (1 - (1 / 2 : ℝ) ^ K) ≤ 1 := by
      have h0 : 0 ≤ 10 / a := by positivity
      nlinarith [hq.1, hq.2]
    linarith
  calc ∏ p ∈ (Finset.Icc ⌊Real.exp a⌋₊ ⌊Real.exp b⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p)
      ≤ ∏ p ∈ B, (1 - (1 : ℝ) / p) := prod_mono _ _ hBA hA1
    _ ≤ Real.exp (-∑ p ∈ B, (1 : ℝ) / p) := prod_le_exp B hB1
    _ ≤ Real.exp (1 - (K : ℝ) / 2) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 1 * Real.exp (-((K : ℝ) / 2)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp 1 * (2 : ℝ) ^ (-(7 / 10 : ℝ) * K) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
        rw [Real.rpow_def_of_pos (by norm_num)]
        apply Real.exp_le_exp.mpr
        have := Real.log_two_lt_d9
        have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        nlinarith
    _ = Real.exp 1 * ((2 : ℝ) ^ K) ^ (-(7 / 10 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    _ ≤ Real.exp 1 * (r / 2) ^ (-(7 / 10 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hK2.le (by norm_num)

lemma per_j (L : ℝ) (hL : 10 ≤ L) (j : ℕ) (hj : 1 ≤ j) :
    ∏ p ∈ (Finset.Icc ⌊Real.exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊
      ⌊Real.exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
      Real.exp 1 * (L / 2) ^ (-(7 / 10 : ℝ)) * (j : ℝ) ^ (-(14 / 10 : ℝ)) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hL1 : (1 : ℝ) ≤ L := by linarith
  set a := (j : ℝ) ^ (4 * j) * L ^ (2 * j - 1) with ha
  have hb : (j : ℝ) ^ (4 * j + 2) * L ^ (2 * j) = a * ((j : ℝ) ^ 2 * L) := by
    rw [ha]
    have : L ^ (2 * j) = L ^ (2 * j - 1) * L := by rw [← pow_succ]; congr 1; omega
    rw [this, pow_add]; ring
  have ha10 : 10 ≤ a := by
    have h1 : 1 ≤ (j : ℝ) ^ (4 * j) := one_le_pow₀ hj'
    have h2 : L ≤ L ^ (2 * j - 1) := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (2 * j - 1) := pow_le_pow_right₀ hL1 (by omega)
    nlinarith
  have ha0 : 0 < a := by linarith
  have hjL : 1 ≤ (j : ℝ) ^ 2 * L := by nlinarith
  rw [hb]
  have hab : a ≤ a * ((j : ℝ) ^ 2 * L) := by nlinarith
  refine (interval_bound a _ ha10 hab).trans (le_of_eq ?_)
  rw [show a * ((j : ℝ) ^ 2 * L) / a / 2 = (j : ℝ) ^ 2 * (L / 2) by field_simp,
    Real.mul_rpow (by positivity) (by positivity)]
  rw [show ((j : ℝ) ^ 2) ^ (-(7 / 10 : ℝ)) = (j : ℝ) ^ (-(14 / 10 : ℝ)) by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num]
  ring

theorem H1_holds : ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ n : ℕ,
    ((List.range' 1 n).map fun j : ℕ => ∏ p ∈ (Finset.Icc ⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊
      ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))).sum ≤ ε := by
  intro ε hε
  set Z : ℝ := ∑' j : ℕ, (j : ℝ) ^ (-(14 / 10 : ℝ)) with hZ
  have hsumm : Summable (fun j : ℕ => (j : ℝ) ^ (-(14 / 10 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hZ0 : 0 ≤ Z := tsum_nonneg (fun j => by positivity)
  have ht : Filter.Tendsto (fun L : ℝ => Real.exp 1 * Z * (L / 2) ^ (-(7 / 10 : ℝ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun L : ℝ => (L / 2) ^ (-(7 / 10 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp (Filter.tendsto_id.atTop_div_const (by norm_num))
    simpa using h1.const_mul (Real.exp 1 * Z)
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨max L₁ 10, fun L hL n => ?_⟩
  have hL10 : 10 ≤ L := le_trans (le_max_right _ _) hL
  have hLL : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hpt : ∀ j ∈ List.range' 1 n,
      ∏ p ∈ (Finset.Icc ⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊
        ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) ≤
      Real.exp 1 * (L / 2) ^ (-(7 / 10 : ℝ)) * (j : ℝ) ^ (-(14 / 10 : ℝ)) :=
    fun j hj => per_j L hL10 j (List.mem_range'_1.mp hj).1
  refine (List.sum_le_sum hpt).trans ?_
  have hnd : (List.range' 1 n).Nodup := List.nodup_range'
  rw [← List.sum_toFinset _ hnd, ← Finset.mul_sum]
  have hfin : ∑ j ∈ (List.range' 1 n).toFinset, (j : ℝ) ^ (-(14 / 10 : ℝ)) ≤ Z :=
    hsumm.sum_le_tsum _ (fun j _ => by positivity)
  have hc : 0 ≤ Real.exp 1 * (L / 2) ^ (-(7 / 10 : ℝ)) := by positivity
  calc Real.exp 1 * (L / 2) ^ (-(7 / 10 : ℝ)) * ∑ j ∈ (List.range' 1 n).toFinset, (j : ℝ) ^ (-(14 / 10 : ℝ))
      ≤ Real.exp 1 * (L / 2) ^ (-(7 / 10 : ℝ)) * Z := mul_le_mul_of_nonneg_left hfin hc
    _ = Real.exp 1 * Z * (L / 2) ^ (-(7 / 10 : ℝ)) := by ring
    _ ≤ ε := (hL₁ L hLL).le

end OMA.P1SV

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := OMA.P1SV.H1_holds
