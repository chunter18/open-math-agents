import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @chunter18

/-!
# The mean value theorem for Dirichlet polynomials (sharp form)

`∫_{-T}^{T} |∑_{n≤N} b_n n^{-it}|² dt ≤ 560 (T + N) ∑ |b_n|²` for `T ≥ 1`.

The square is smoothed with the weight `1 + cos(πu/(2T))` on `[-2T, 2T]`. That weight is at least
`1` on `[-T, T]`, and its transform is an explicit combination of three exponential integrals,
decaying like `1/θ²` away from `0`. With `|log m - log n| ≥ |m - n|/N`, a dyadic-shell row sum
bounds every row and column of the resulting quadratic form by `48T + 512(N+1)`.
-/

namespace OMA.DirichletMVT


open Finset Complex

/-- `n^{-it}` for `n ≥ 1` as an exponential -/
lemma cpow_eq_exp (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * I) = exp ((-(Real.log n : ℂ) * I) * t) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [cpow_def_of_ne_zero hn0, ← ofReal_natCast, ← ofReal_log (Nat.cast_nonneg n)]
  congr 1; ring

lemma normsq_expand (a : ℕ → ℂ) (N : ℕ) (t : ℝ) :
    (((‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, a m * (starRingEnd ℂ) (a n) *
        exp ((-((Real.log m - Real.log n : ℝ) : ℂ) * I) * t) := by
  rw [ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
  apply sum_congr rfl; intro m hm
  apply sum_congr rfl; intro n hn
  rw [cpow_eq_exp m (mem_Icc.mp hm).1, cpow_eq_exp n (mem_Icc.mp hn).1, map_mul, ← exp_conj]
  have : (starRingEnd ℂ) ((-(Real.log n : ℂ) * I) * t) = ((Real.log n : ℂ) * I) * t := by
    rw [map_mul, map_mul, map_neg, conj_ofReal, conj_I, conj_ofReal]; ring
  rw [this]
  have e : exp ((-(Real.log m : ℂ) * I) * t) * exp (((Real.log n : ℂ) * I) * t) =
      exp ((-((Real.log m - Real.log n : ℝ) : ℂ) * I) * t) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [← e]; ring

/-- the integral of `e^{-iθt}` over `[-T, T]` -/
lemma norm_integral_exp (θ T : ℝ) (hT : 0 ≤ T) :
    ‖∫ t in (-T)..T, exp ((-(θ : ℂ) * I) * t)‖ ≤ 2 * T ∧
    (θ ≠ 0 → ‖∫ t in (-T)..T, exp ((-(θ : ℂ) * I) * t)‖ ≤ 2 / |θ|) := by
  constructor
  · calc ‖∫ t in (-T)..T, exp ((-(θ : ℂ) * I) * t)‖ ≤ 1 * |T - -T| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro t _
          rw [show (-(θ : ℂ) * I) * t = ((-θ * t : ℝ) : ℂ) * I by push_cast; ring]
          rw [norm_exp_ofReal_mul_I]
      _ = 2 * T := by rw [abs_of_nonneg (by linarith)]; ring
  · intro hθ
    have hc : (-(θ : ℂ) * I) ≠ 0 := by
      simp [hθ, I_ne_zero]
    rw [integral_exp_mul_complex hc, norm_div]
    have h1 : ‖exp ((-(θ : ℂ) * I) * T) - exp ((-(θ : ℂ) * I) * ((-T : ℝ) : ℂ))‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [show (-(θ : ℂ) * I) * T = ((-θ * T : ℝ) : ℂ) * I by push_cast; ring,
        show (-(θ : ℂ) * I) * ((-T : ℝ) : ℂ) = ((θ * T : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]
      norm_num
    have h2 : ‖(-(θ : ℂ) * I)‖ = |θ| := by
      rw [norm_mul, norm_neg, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    rw [h2]
    exact div_le_div_of_nonneg_right h1 (abs_nonneg θ)

lemma inv_abs_log_sub_le (m n N : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmN : m ≤ N) (hnN : n ≤ N)
    (hmn : m ≠ n) : 1 / |Real.log m - Real.log n| ≤ N / |(m : ℝ) - n| := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  -- `|log x - log y| ≥ |x - y| / max x y`
  have key : ∀ x y : ℝ, 0 < y → y < x → x ≤ N → (x - y) / N ≤ Real.log x - Real.log y := by
    intro x y hy hxy hxN
    have hx : 0 < x := by linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne', inv_div] at h1
    have h2 : (x - y) / N ≤ (x - y) / x :=
      div_le_div_of_nonneg_left (by linarith) hx hxN
    have h3 : (x - y) / x = 1 - y / x := by field_simp
    linarith
  rcases lt_or_gt_of_ne hmn with h | h
  · have h' : (m : ℝ) < n := by exact_mod_cast h
    have k := key n m hmr h' hnN'
    have hpos : 0 < ((n : ℝ) - m) / N := div_pos (by linarith) (by linarith)
    rw [abs_sub_comm, abs_of_pos (by linarith : (0:ℝ) < Real.log n - Real.log m),
      abs_sub_comm, abs_of_pos (by linarith : (0:ℝ) < n - m)]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : ((n : ℝ) - m) ≤ N * (Real.log n - Real.log m) := by
      rw [div_le_iff₀ (by linarith)] at k; linarith
    linarith
  · have h' : (n : ℝ) < m := by exact_mod_cast h
    have k := key m n hnr h' hmN'
    rw [abs_of_pos (by linarith [div_pos (by linarith : (0:ℝ) < m - n) (by linarith : (0:ℝ) < N)] :
        (0:ℝ) < Real.log m - Real.log n), abs_of_pos (by linarith : (0:ℝ) < m - n)]
    rw [div_le_div_iff₀ (by linarith [div_pos (by linarith : (0:ℝ) < m - n) (by linarith : (0:ℝ) < N)]) (by linarith)]
    have : ((m : ℝ) - n) ≤ N * (Real.log m - Real.log n) := by
      rw [div_le_iff₀ (by linarith)] at k; linarith
    linarith

lemma harmonic_real (N : ℕ) : (harmonic N : ℝ) = ∑ k ∈ Icc 1 N, (1 : ℝ) / k := by
  rw [harmonic_eq_sum_Icc]; push_cast; simp

lemma sum_inv_dist_le (m N : ℕ) (hm : m ∈ Icc 1 N) :
    ∑ n ∈ Icc 1 N, (if m ≠ n then 1 / |(m : ℝ) - n| else 0) ≤ 2 * harmonic N := by
  have hm' := mem_Icc.mp hm
  rw [← sum_filter]
  have hsplit : (Icc 1 N).filter (fun n => m ≠ n) =
      (Icc 1 N).filter (fun n => n < m) ∪ (Icc 1 N).filter (fun n => m < n) := by
    ext n; simp only [mem_filter, mem_union, mem_Icc]; omega
  have hdisj : Disjoint ((Icc 1 N).filter (fun n => n < m)) ((Icc 1 N).filter (fun n => m < n)) := by
    rw [disjoint_filter]; intro n _ h1 h2; omega
  rw [hsplit, sum_union hdisj, two_mul, harmonic_real]
  gcongr
  · -- n < m, k = m - n
    have e : ∑ n ∈ (Icc 1 N).filter (fun n => n < m), 1 / |(m : ℝ) - n| =
        ∑ k ∈ ((Icc 1 N).filter (fun n => n < m)).image (fun n => m - n), (1 : ℝ) / k := by
      rw [sum_image (fun x hx y hy h => by
        have hx' := (mem_filter.mp (mem_coe.mp hx)).2
        have hy' := (mem_filter.mp (mem_coe.mp hy)).2
        omega)]
      apply sum_congr rfl; intro n hn
      simp only [mem_filter] at hn
      rw [Nat.cast_sub hn.2.le, abs_of_pos (by
        have : (n : ℝ) < m := by exact_mod_cast hn.2
        linarith)]
    rw [e]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [mem_image, mem_filter, mem_Icc] at hk ⊢
      obtain ⟨n, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hk
      omega
    · intros; positivity
  · have e : ∑ n ∈ (Icc 1 N).filter (fun n => m < n), 1 / |(m : ℝ) - n| =
        ∑ k ∈ ((Icc 1 N).filter (fun n => m < n)).image (fun n => n - m), (1 : ℝ) / k := by
      rw [sum_image (fun x hx y hy h => by
        have hx' := (mem_filter.mp (mem_coe.mp hx)).2
        have hy' := (mem_filter.mp (mem_coe.mp hy)).2
        omega)]
      apply sum_congr rfl; intro n hn
      simp only [mem_filter] at hn
      rw [Nat.cast_sub hn.2.le, abs_sub_comm, abs_of_pos (by
        have : (m : ℝ) < n := by exact_mod_cast hn.2
        linarith)]
    rw [e]
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [mem_image, mem_filter, mem_Icc] at hk ⊢
      obtain ⟨n, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hk
      omega
    · intros; positivity

/-- **Mean value theorem for Dirichlet polynomials** (elementary form). -/
theorem mean_value (a : ℕ → ℂ) (N : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (-T)..T, ‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      (2 * T + 4 * N * harmonic N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  set θ : ℕ → ℕ → ℝ := fun m n => Real.log m - Real.log n with hθ
  set J : ℕ → ℕ → ℂ := fun m n => ∫ t in (-T)..T, exp ((-(θ m n : ℂ) * I) * t) with hJ
  -- the integral as a double sum
  have hint : ((∫ t in (-T)..T, ‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, a m * (starRingEnd ℂ) (a n) * J m n := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [normsq_expand]
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl; intro m _
      rw [intervalIntegral.integral_finsetSum]
      · apply sum_congr rfl; intro n _
        rw [intervalIntegral.integral_const_mul]
      · intro n _; apply Continuous.intervalIntegrable; fun_prop
    · intro m _; apply Continuous.intervalIntegrable; fun_prop
  have hnn : 0 ≤ ∫ t in (-T)..T, ‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => by positivity)
  have hnorm : ∫ t in (-T)..T, ‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 =
      ‖∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, a m * (starRingEnd ℂ) (a n) * J m n‖ := by
    rw [← hint, norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [hnorm]
  -- pairwise bound
  have hpair : ∀ m ∈ Icc 1 N, ∀ n ∈ Icc 1 N, ‖a m * (starRingEnd ℂ) (a n) * J m n‖ ≤
      (if m = n then 2 * T * ‖a m‖ ^ 2 else 0) +
      (if m ≠ n then (‖a m‖ ^ 2 + ‖a n‖ ^ 2) * (1 / |θ m n|) else 0) := by
    intro m hm n hn
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    by_cases h : m = n
    · subst h
      rw [if_pos rfl, if_neg (not_not.mpr rfl), add_zero]
      have := (norm_integral_exp (θ m m) T hT).1
      calc ‖a m‖ * ‖a m‖ * ‖J m m‖ ≤ ‖a m‖ * ‖a m‖ * (2 * T) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 * T * ‖a m‖ ^ 2 := by ring
    · rw [if_neg h, if_pos h, zero_add]
      have hθ0 : θ m n ≠ 0 := by
        simp only [hθ]
        intro h0
        have hm1 := (mem_Icc.mp hm).1
        have hn1 := (mem_Icc.mp hn).1
        have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast hm1 : (0:ℝ) < m))
          (Set.mem_Ioi.mpr (by exact_mod_cast hn1 : (0:ℝ) < n)) (by linarith)
        exact h (by exact_mod_cast this)
      have hJ' := (norm_integral_exp (θ m n) T hT).2 hθ0
      have hab : ‖a m‖ * ‖a n‖ ≤ (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
      calc ‖a m‖ * ‖a n‖ * ‖J m n‖ ≤ ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) * (2 / |θ m n|) :=
            mul_le_mul hab hJ' (norm_nonneg _) (by positivity)
        _ = (‖a m‖ ^ 2 + ‖a n‖ ^ 2) * (1 / |θ m n|) := by
            field_simp
  have hsym : ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
      (if m ≠ n then ‖a n‖ ^ 2 * (1 / |θ m n|) else 0) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (if m ≠ n then ‖a m‖ ^ 2 * (1 / |θ m n|) else 0) := by
    rw [sum_comm]
    apply sum_congr rfl; intro m _
    apply sum_congr rfl; intro n _
    by_cases h : m = n
    · simp [h]
    · rw [if_pos (Ne.symm h), if_pos h]
      simp only [hθ]
      rw [abs_sub_comm]
  have hrow : ∀ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (if m ≠ n then ‖a m‖ ^ 2 * (1 / |θ m n|) else 0) ≤
      ‖a m‖ ^ 2 * (N * (2 * harmonic N)) := by
    intro m hm
    have hm' := mem_Icc.mp hm
    calc ∑ n ∈ Icc 1 N, (if m ≠ n then ‖a m‖ ^ 2 * (1 / |θ m n|) else 0)
        ≤ ∑ n ∈ Icc 1 N, ‖a m‖ ^ 2 * (N * (if m ≠ n then 1 / |(m : ℝ) - n| else 0)) := by
          apply sum_le_sum; intro n hn
          have hn' := mem_Icc.mp hn
          by_cases h : m ≠ n
          · rw [if_pos h, if_pos h]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := inv_abs_log_sub_le m n N hm'.1 hn'.1 hm'.2 hn'.2 h
            calc 1 / |θ m n| ≤ N / |(m : ℝ) - n| := this
              _ = N * (1 / |(m : ℝ) - n|) := by ring
          · rw [if_neg h, if_neg h]; simp
      _ = ‖a m‖ ^ 2 * (N * ∑ n ∈ Icc 1 N, (if m ≠ n then 1 / |(m : ℝ) - n| else 0)) := by
          rw [← mul_sum, ← mul_sum]
      _ ≤ ‖a m‖ ^ 2 * (N * (2 * harmonic N)) := by
          gcongr
          exact sum_inv_dist_le m N hm
  calc ‖∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, a m * (starRingEnd ℂ) (a n) * J m n‖
      ≤ ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, ‖a m * (starRingEnd ℂ) (a n) * J m n‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => norm_sum_le _ _)
    _ ≤ ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, ((if m = n then 2 * T * ‖a m‖ ^ 2 else 0) +
          (if m ≠ n then (‖a m‖ ^ 2 + ‖a n‖ ^ 2) * (1 / |θ m n|) else 0)) :=
        sum_le_sum fun m hm => sum_le_sum fun n hn => hpair m hm n hn
    _ = 2 * T * ∑ m ∈ Icc 1 N, ‖a m‖ ^ 2 +
          2 * ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (if m ≠ n then ‖a m‖ ^ 2 * (1 / |θ m n|) else 0) := by
        simp only [sum_add_distrib]
        have h1 : ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (if m = n then 2 * T * ‖a m‖ ^ 2 else 0) =
            2 * T * ∑ m ∈ Icc 1 N, ‖a m‖ ^ 2 := by
          rw [mul_sum]; apply sum_congr rfl; intro m hm; rw [sum_ite_eq, if_pos hm]
        have h2 : ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
            (if m ≠ n then (‖a m‖ ^ 2 + ‖a n‖ ^ 2) * (1 / |θ m n|) else 0) =
            2 * ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (if m ≠ n then ‖a m‖ ^ 2 * (1 / |θ m n|) else 0) := by
          rw [two_mul]; nth_rewrite 2 [← hsym]; rw [← sum_add_distrib]
          apply sum_congr rfl; intro m _; rw [← sum_add_distrib]
          apply sum_congr rfl; intro n _; split_ifs <;> ring
        rw [h1, h2]
    _ ≤ 2 * T * ∑ m ∈ Icc 1 N, ‖a m‖ ^ 2 +
          2 * ∑ m ∈ Icc 1 N, ‖a m‖ ^ 2 * (N * (2 * harmonic N)) := by
        gcongr with m hm
        exact hrow m hm
    _ = (2 * T + 4 * N * harmonic N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
        rw [← sum_mul]; ring

lemma harmonic_le_log (N : ℕ) : (4 : ℝ) * N * harmonic N ≤ 10 * N * Real.log (N + 1) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · have h1 := harmonic_le_one_add_log N
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast h
    have h2 : Real.log N ≤ Real.log (N + 1) := Real.log_le_log (by linarith) (by linarith)
    have h3 : Real.log 2 ≤ Real.log (N + 1) := Real.log_le_log (by norm_num) (by linarith)
    have h4 := Real.log_two_gt_d9
    have h5 : (harmonic N : ℝ) ≤ 5 / 2 * Real.log (N + 1) := by linarith
    have hN0 : (0 : ℝ) ≤ N := by linarith
    nlinarith

/-- **Mean value theorem for Dirichlet polynomials**, logarithmic form with `C = 10`. -/
theorem mean_value_log (a : ℕ → ℂ) (N : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (-T)..T, ‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      (2 * T + 10 * N * Real.log (N + 1)) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  refine (mean_value a N T hT).trans ?_
  have h := harmonic_le_log N
  have h0 : (0 : ℝ) ≤ ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  exact mul_le_mul_of_nonneg_right (by linarith) h0

lemma card_Icc_ceil_floor_le (A B : ℝ) (h : A ≤ B) :
    ((Icc ⌈A⌉ ⌊B⌋).card : ℝ) ≤ B - A + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le B
  have h2 := Int.le_ceil A
  rcases le_or_gt (⌊B⌋ + 1 - ⌈A⌉) 0 with hx | hx
  · rw [Int.toNat_of_nonpos hx]; push_cast; linarith
  · have h3 : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℝ) = ((⌊B⌋ + 1 - ⌈A⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hx.le]
    rw [h3]; push_cast
    linarith


lemma shell_pt (X C δ δ₀ : ℝ) (hX0 : 0 ≤ X) (hXC : X ≤ C) (hXδ : X * δ ^ 2 ≤ C * δ₀ ^ 2)
    (hδ₀ : 0 < δ₀) (S : ℕ) (hS : δ ≤ 2 ^ S * δ₀) :
    X ≤ C * ∑ s ∈ range (S + 1), 4 * (1 / 4 : ℝ) ^ s * (if δ ≤ 2 ^ s * δ₀ then 1 else 0) := by
  have hC : 0 ≤ C := hX0.trans hXC
  have hnn : ∀ s ∈ range (S + 1), (0 : ℝ) ≤ 4 * (1 / 4 : ℝ) ^ s * (if δ ≤ 2 ^ s * δ₀ then 1 else 0) :=
    fun s _ => by positivity
  induction S with
  | zero => simp at hS; simp [hS]; linarith
  | succ S ih =>
    rw [sum_range_succ, mul_add]
    by_cases h : δ ≤ 2 ^ S * δ₀
    · have := ih h (fun s hs => hnn s (by simp at hs ⊢; omega))
      have : 0 ≤ C * (4 * (1 / 4 : ℝ) ^ (S + 1) * (if δ ≤ 2 ^ (S + 1) * δ₀ then 1 else 0)) := by
        positivity
      linarith
    · push Not at h
      rw [if_pos hS]
      have h0 : 0 ≤ C * ∑ s ∈ range (S + 1), 4 * (1 / 4 : ℝ) ^ s *
          (if δ ≤ 2 ^ s * δ₀ then 1 else 0) :=
        mul_nonneg hC (sum_nonneg fun s hs => hnn s (by simp at hs ⊢; omega))
      have hp : (0 : ℝ) < 2 ^ S * δ₀ := by positivity
      have h2 : (2 ^ S * δ₀) ^ 2 < δ ^ 2 := by nlinarith
      have h3 : X * (2 ^ S * δ₀) ^ 2 ≤ C * δ₀ ^ 2 := by nlinarith
      have h4 : X * (4 : ℝ) ^ S ≤ C := by
        have e : (2 ^ S * δ₀) ^ 2 = (4 : ℝ) ^ S * δ₀ ^ 2 := by
          rw [mul_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 S]
        rw [e] at h3
        have hδ2 : 0 < δ₀ ^ 2 := by positivity
        nlinarith
      have h5 : X ≤ C * (4 * (1 / 4 : ℝ) ^ (S + 1) * 1) := by
        have e : 4 * (1 / 4 : ℝ) ^ (S + 1) * 1 = 1 / 4 ^ S := by
          rw [pow_succ]; field_simp; rw [← mul_pow]; norm_num
        rw [e, mul_one_div, le_div_iff₀ (by positivity)]
        exact h4
      linarith


lemma geom4 (n : ℕ) : ∑ s ∈ range n, (1 / 4 : ℝ) ^ s ≤ 4 / 3 := by
  rw [geom_sum_eq (by norm_num)]
  have : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith


/-! ## Sharp form, via the weight `1 + cos(π u / (2T))` on `[-2T, 2T]` -/

/-- Dyadic-shell summation, for a general bound `δ ≤ Δ`. -/
lemma shell_sum' (S : Finset ℕ) (X δ : ℕ → ℝ) (C δ₀ A B Δ : ℝ) (hδ₀ : 0 < δ₀)
    (hX0 : ∀ p ∈ S, 0 ≤ X p) (hXC : ∀ p ∈ S, X p ≤ C)
    (hXδ : ∀ p ∈ S, X p * δ p ^ 2 ≤ C * δ₀ ^ 2) (hδ : ∀ p ∈ S, δ p ≤ Δ)
    (hcount : ∀ s : ℕ, ((S.filter (fun p => δ p ≤ 2 ^ s * δ₀)).card : ℝ) ≤ A + B * 2 ^ s)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∑ p ∈ S, X p ≤ C * (6 * A + 8 * B) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Δ / δ₀) (by norm_num : (1 : ℝ) < 2)
  have hn' : ∀ p ∈ S, δ p ≤ 2 ^ n * δ₀ := by
    intro p hp
    have : Δ ≤ 2 ^ n * δ₀ := by rw [div_lt_iff₀ hδ₀] at hn; linarith
    linarith [hδ p hp]
  set w : ℕ → ℝ := fun s => 4 * (1 / 4 : ℝ) ^ s
  calc ∑ p ∈ S, X p ≤ ∑ p ∈ S, C * ∑ s ∈ range (n + 1), w s *
        (if δ p ≤ 2 ^ s * δ₀ then 1 else 0) :=
        sum_le_sum fun p hp => shell_pt _ _ _ _ (hX0 p hp) (hXC p hp) (hXδ p hp) hδ₀ n (hn' p hp)
    _ = C * ∑ s ∈ range (n + 1), w s * ((S.filter (fun p => δ p ≤ 2 ^ s * δ₀)).card : ℝ) := by
        rw [← mul_sum, sum_comm]
        congr 1
        apply sum_congr rfl; intro s _
        rw [← mul_sum, sum_boole]
    _ ≤ C * ∑ s ∈ range (n + 1), w s * (A + B * 2 ^ s) := by
        gcongr with s
        exact hcount s
    _ ≤ C * (6 * A + 8 * B) := by
        gcongr
        have e : ∑ s ∈ range (n + 1), w s * (A + B * 2 ^ s) =
            4 * A * ∑ s ∈ range (n + 1), (1 / 4 : ℝ) ^ s +
              4 * B * ∑ s ∈ range (n + 1), (1 / 2 : ℝ) ^ s := by
          simp only [w, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl; intro s _
          have : (1 / 4 : ℝ) ^ s * 2 ^ s = (1 / 2) ^ s := by
            rw [← mul_pow]; norm_num
          rw [← this]; ring
        rw [e]
        have h1 := geom4 (n + 1)
        have h2 := sum_geometric_two_le (n + 1)
        nlinarith

/-- `∫_{-L}^{L} e^{-iφu} du` -/
noncomputable def E (L φ : ℝ) : ℂ := ∫ u in (-L)..L, exp ((-(φ : ℂ) * I) * u)

lemma E_eq (L φ : ℝ) (hφ : φ ≠ 0) :
    E L φ = (exp ((-(φ : ℂ) * I) * L) - exp ((φ : ℂ) * I * L)) / (-(φ : ℂ) * I) := by
  unfold E
  rw [integral_exp_mul_complex (by simp [hφ, I_ne_zero])]
  congr 2; push_cast; ring

/-- the transform of the weight `1 + cos(α u)` on `[-L, L]` -/
noncomputable def Kw (L α θ : ℝ) : ℂ := E L θ + (E L (θ - α) + E L (θ + α)) / 2

lemma Kw_norm_le (L α θ : ℝ) (hL : 0 ≤ L) : ‖Kw L α θ‖ ≤ 4 * L := by
  unfold Kw
  have h1 := (norm_integral_exp θ L hL).1
  have h2 := (norm_integral_exp (θ - α) L hL).1
  have h3 := (norm_integral_exp (θ + α) L hL).1
  unfold E
  calc _ ≤ ‖∫ u in (-L)..L, exp ((-(θ : ℂ) * I) * u)‖ +
        (‖∫ u in (-L)..L, exp ((-((θ - α : ℝ) : ℂ) * I) * u)‖ +
          ‖∫ u in (-L)..L, exp ((-((θ + α : ℝ) : ℂ) * I) * u)‖) / 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_div, Complex.norm_two]
        gcongr
        exact norm_add_le _ _
    _ ≤ 2 * L + (2 * L + 2 * L) / 2 := by gcongr
    _ = 4 * L := by ring

lemma Kw_decay (L α θ : ℝ) (hα : 0 < α) (hαL : α * L = Real.pi) (hθ : 2 * α ≤ |θ|) :
    ‖Kw L α θ‖ * θ ^ 2 ≤ 4 / 3 * α := by
  have hθ0 : θ ≠ 0 := by intro h; rw [h, abs_zero] at hθ; linarith
  have hθ1 : θ - α ≠ 0 := by
    intro h; have : θ = α := by linarith
    rw [this, abs_of_pos hα] at hθ; linarith
  have hθ2 : θ + α ≠ 0 := by
    intro h; have : θ = -α := by linarith
    rw [this, abs_neg, abs_of_pos hα] at hθ; linarith
  set W : ℂ := exp ((-(θ : ℂ) * I) * L) - exp ((θ : ℂ) * I * L)
  have hpi : (α : ℂ) * L = Real.pi := by exact_mod_cast hαL
  have e1 : exp ((-((θ - α : ℝ) : ℂ) * I) * L) = -exp ((-(θ : ℂ) * I) * L) := by
    rw [show (-((θ - α : ℝ) : ℂ) * I) * L = (-(θ : ℂ) * I) * L + Real.pi * I by
      push_cast; rw [← hpi]; ring, exp_add, exp_pi_mul_I]; ring
  have e2 : exp (((θ - α : ℝ) : ℂ) * I * L) = -exp ((θ : ℂ) * I * L) := by
    rw [show ((θ - α : ℝ) : ℂ) * I * L = (θ : ℂ) * I * L - Real.pi * I by
      push_cast; rw [← hpi]; ring, exp_sub, exp_pi_mul_I]; field_simp
  have e3 : exp ((-((θ + α : ℝ) : ℂ) * I) * L) = -exp ((-(θ : ℂ) * I) * L) := by
    rw [show (-((θ + α : ℝ) : ℂ) * I) * L = (-(θ : ℂ) * I) * L - Real.pi * I by
      push_cast; rw [← hpi]; ring, exp_sub, exp_pi_mul_I]; field_simp
  have e4 : exp (((θ + α : ℝ) : ℂ) * I * L) = -exp ((θ : ℂ) * I * L) := by
    rw [show ((θ + α : ℝ) : ℂ) * I * L = (θ : ℂ) * I * L + Real.pi * I by
      push_cast; rw [← hpi]; ring, exp_add, exp_pi_mul_I]; ring
  have hK : Kw L α θ = W * I * ((-(α ^ 2 / (θ * (θ - α) * (θ + α))) : ℝ) : ℂ) := by
    unfold Kw
    rw [E_eq L θ hθ0, E_eq L (θ - α) hθ1, E_eq L (θ + α) hθ2, e1, e2, e3, e4]
    have c0 : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ0
    have c1 : ((θ - α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hθ1
    have c2 : ((θ + α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hθ2
    have c1' : (θ : ℂ) - α ≠ 0 := by push_cast at c1; exact c1
    have c2' : (θ : ℂ) + α ≠ 0 := by push_cast at c2; exact c2
    simp only [W]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have hW : ‖W‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [show (-(θ : ℂ) * I) * L = ((-θ * L : ℝ) : ℂ) * I by push_cast; ring,
      show (θ : ℂ) * I * L = ((θ * L : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]; norm_num
  have hθa : 2 * α ≤ |θ| := hθ
  have hsq : 3 / 4 * θ ^ 2 ≤ |(θ - α) * (θ + α)| := by
    have : (2 * α) ^ 2 ≤ θ ^ 2 := by
      rw [← sq_abs θ]; exact pow_le_pow_left₀ (by linarith) hθa 2
    rw [show (θ - α) * (θ + α) = θ ^ 2 - α ^ 2 by ring, abs_of_nonneg (by nlinarith)]
    nlinarith
  rw [hK, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have habs : |(-(α ^ 2 / (θ * (θ - α) * (θ + α))))| = α ^ 2 / (|θ| * |(θ - α) * (θ + α)|) := by
    rw [abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < α ^ 2), mul_assoc, abs_mul]
  rw [habs]
  have hθp : 0 < |θ| := abs_pos.mpr hθ0
  have hden : 0 < |θ| * |(θ - α) * (θ + α)| := by
    have : 0 < |(θ - α) * (θ + α)| := abs_pos.mpr (mul_ne_zero hθ1 hθ2)
    positivity
  have h1 : ‖W‖ * (α ^ 2 / (|θ| * |(θ - α) * (θ + α)|)) * θ ^ 2 ≤
      2 * (α ^ 2 / (|θ| * (3 / 4 * θ ^ 2))) * θ ^ 2 := by
    gcongr
  have h2 : 2 * (α ^ 2 / (|θ| * (3 / 4 * θ ^ 2))) * θ ^ 2 = 8 / 3 * α ^ 2 / |θ| := by
    rw [← sq_abs θ]; field_simp; ring
  have h3 : 8 / 3 * α ^ 2 / |θ| ≤ 4 / 3 * α := by
    rw [div_le_iff₀ hθp]; nlinarith
  linarith

lemma Kw_bounds (T θ : ℝ) (hT : 0 < T) :
    ‖Kw (2 * T) (Real.pi / (2 * T)) θ‖ ≤ 8 * T ∧
    ‖Kw (2 * T) (Real.pi / (2 * T)) θ‖ * θ ^ 2 ≤ 80 / T := by
  set α := Real.pi / (2 * T) with hα
  have hα0 : 0 < α := by positivity
  have hαL : α * (2 * T) = Real.pi := by rw [hα]; field_simp
  have hn := Kw_norm_le (2 * T) α θ (by linarith)
  refine ⟨by linarith, ?_⟩
  have hpi := Real.pi_lt_d2
  rcases le_or_gt (2 * α) |θ| with h | h
  · have := Kw_decay (2 * T) α θ hα0 hαL h
    have : 4 / 3 * α ≤ 80 / T := by
      have e : 4 / 3 * α = (2 * Real.pi / 3) / T := by rw [hα]; field_simp; ring
      rw [e]; apply div_le_div_of_nonneg_right _ hT.le; linarith
    linarith
  · have hθ2 : θ ^ 2 ≤ (2 * α) ^ 2 := by
      rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg θ) h.le 2
    have h3 : ‖Kw (2 * T) α θ‖ * θ ^ 2 ≤ 8 * T * (2 * α) ^ 2 := by
      gcongr; linarith
    have h4 : 8 * T * (2 * α) ^ 2 = 8 * Real.pi ^ 2 / T := by rw [hα]; field_simp
    have h5 : 8 * Real.pi ^ 2 / T ≤ 80 / T := by
      apply div_le_div_of_nonneg_right _ hT.le; nlinarith [Real.pi_pos]
    linarith

lemma weight_transform (L α θ : ℝ) :
    ∫ u in (-L)..L, ((1 + Real.cos (α * u) : ℝ) : ℂ) * exp ((-(θ : ℂ) * I) * u) = Kw L α θ := by
  have hpt : ∀ u : ℝ, ((1 + Real.cos (α * u) : ℝ) : ℂ) * exp ((-(θ : ℂ) * I) * u) =
      exp ((-(θ : ℂ) * I) * u) + (exp ((-((θ - α : ℝ) : ℂ) * I) * u) +
        exp ((-((θ + α : ℝ) : ℂ) * I) * u)) / 2 := by
    intro u
    have hc : ((Real.cos (α * u) : ℝ) : ℂ) = (exp ((α * u : ℝ) * I) + exp (-((α * u : ℝ) : ℂ) * I)) / 2 := by
      rw [ofReal_cos, ← two_cos]; ring
    push_cast at hc ⊢
    rw [hc, add_mul, one_mul, div_mul_eq_mul_div, add_mul, ← exp_add, ← exp_add]
    congr 3 <;> ring
  simp_rw [hpt]
  unfold Kw E
  rw [intervalIntegral.integral_add, intervalIntegral.integral_div, intervalIntegral.integral_add]
  all_goals exact (Continuous.intervalIntegrable (by fun_prop) _ _)

lemma count_near (m N : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (((Icc 1 N).filter (fun n : ℕ => |(m : ℝ) - (n : ℝ)| ≤ r)).card : ℝ) ≤ 1 + 2 * r := by
  have hinj : Set.InjOn (fun n : ℕ => (n : ℤ)) ((Icc 1 N).filter (fun n : ℕ => |(m : ℝ) - (n : ℝ)| ≤ r) : Set ℕ) :=
    fun x _ y _ h => by simpa using h
  have hmaps : ∀ n ∈ (Icc 1 N).filter (fun n : ℕ => |(m : ℝ) - (n : ℝ)| ≤ r),
      (n : ℤ) ∈ Icc ⌈(m : ℝ) - r⌉ ⌊(m : ℝ) + r⌋ := by
    intro n hn
    rw [mem_filter] at hn
    have h := abs_le.mp hn.2
    rw [mem_Icc, Int.ceil_le, Int.le_floor]
    push_cast
    constructor <;> linarith [h.1, h.2]
  have := card_le_card_of_injOn _ hmaps hinj
  calc (((Icc 1 N).filter (fun n : ℕ => |(m : ℝ) - (n : ℝ)| ≤ r)).card : ℝ)
      ≤ (Icc ⌈(m : ℝ) - r⌉ ⌊(m : ℝ) + r⌋).card := by exact_mod_cast this
    _ ≤ ((m : ℝ) + r) - ((m : ℝ) - r) + 1 := card_Icc_ceil_floor_le _ _ (by linarith)
    _ = 1 + 2 * r := by ring

lemma row_bound (T : ℝ) (hT : 0 < T) (N m : ℕ) (hm : m ∈ Icc 1 N) (g : ℕ → ℝ)
    (hg0 : ∀ n, 0 ≤ g n) (hgC : ∀ n, g n ≤ 8 * T)
    (hgd : ∀ n ∈ Icc 1 N, g n * ((m : ℝ) - n) ^ 2 ≤ 80 * (N : ℝ) ^ 2 / T) :
    ∑ n ∈ Icc 1 N, g n ≤ 8 * T * (6 + 16 * (4 * (N + 1) / T)) := by
  have hm' := mem_Icc.mp hm
  set δ₀ : ℝ := 4 * (N + 1) / T with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  have key := shell_sum' (Icc 1 N) g (fun n => |(m : ℝ) - n|) (8 * T) δ₀ 1 (2 * δ₀) N hδ₀0
    (fun n _ => hg0 n) (fun n _ => hgC n)
    (by
      intro n hn
      rw [sq_abs]
      refine (hgd n hn).trans ?_
      rw [hδ₀, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have e : 8 * T * (4 * (↑N + 1)) ^ 2 = 128 * T * (N + 1) ^ 2 := by ring
      rw [div_mul_eq_mul_div, div_le_iff₀ hT, e]
      nlinarith [sq_nonneg (T : ℝ), mul_pos hT hT])
    (by
      intro n hn
      have hn' := mem_Icc.mp hn
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm'.1
      have h2 : (m : ℝ) ≤ N := by exact_mod_cast hm'.2
      have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn'.1
      have h4 : (n : ℝ) ≤ N := by exact_mod_cast hn'.2
      rw [abs_le]; constructor <;> linarith)
    (fun s => by
      have := count_near m N (2 ^ s * δ₀) (by positivity)
      linarith)
    (by positivity) (by norm_num) (by positivity)
  calc ∑ n ∈ Icc 1 N, g n ≤ 8 * T * (6 * 1 + 8 * (2 * δ₀)) := key
    _ = 8 * T * (6 + 16 * (4 * (N + 1) / T)) := by rw [hδ₀]; ring

lemma K_dist (T : ℝ) (hT : 0 < T) (N m n : ℕ) (hm : m ∈ Icc 1 N) (hn : n ∈ Icc 1 N) :
    ‖Kw (2 * T) (Real.pi / (2 * T)) (Real.log m - Real.log n)‖ * ((m : ℝ) - n) ^ 2 ≤
      80 * (N : ℝ) ^ 2 / T := by
  have hm' := mem_Icc.mp hm
  have hn' := mem_Icc.mp hn
  obtain ⟨_, hK2⟩ := Kw_bounds T (Real.log m - Real.log n) hT
  by_cases h : m = n
  · subst h; simp; positivity
  · have hinv := inv_abs_log_sub_le m n N hm'.1 hn'.1 hm'.2 hn'.2 h
    have hmn : (m : ℝ) ≠ n := by exact_mod_cast h
    have hd : 0 < |(m : ℝ) - n| := abs_pos.mpr (sub_ne_zero.mpr hmn)
    have hθ : 0 < |Real.log m - Real.log n| := by
      apply abs_pos.mpr; intro h0
      have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast hm'.1 : (0:ℝ) < m))
        (Set.mem_Ioi.mpr (by exact_mod_cast hn'.1 : (0:ℝ) < n)) (by linarith)
      exact hmn this
    have h1 : |(m : ℝ) - n| ≤ N * |Real.log m - Real.log n| := by
      rw [div_le_div_iff₀ hθ hd] at hinv; linarith
    have h2 : ((m : ℝ) - n) ^ 2 ≤ (N : ℝ) ^ 2 * (Real.log m - Real.log n) ^ 2 := by
      rw [← sq_abs, ← sq_abs (Real.log m - Real.log n), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc _ ≤ ‖Kw (2 * T) (Real.pi / (2 * T)) (Real.log m - Real.log n)‖ *
          ((N : ℝ) ^ 2 * (Real.log m - Real.log n) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = (N : ℝ) ^ 2 * (‖Kw (2 * T) (Real.pi / (2 * T)) (Real.log m - Real.log n)‖ *
          (Real.log m - Real.log n) ^ 2) := by ring
      _ ≤ (N : ℝ) ^ 2 * (80 / T) := mul_le_mul_of_nonneg_left hK2 (by positivity)
      _ = 80 * (N : ℝ) ^ 2 / T := by ring

/-- **Mean value theorem for Dirichlet polynomials**, sharp up to the constant. -/
theorem mean_value_sharp (a : ℕ → ℂ) (N : ℕ) (T : ℝ) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      560 * (T + N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  have hT0 : 0 < T := by linarith
  set α : ℝ := Real.pi / (2 * T) with hα
  set F : ℝ → ℂ := fun t => ∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I) with hFdef
  set K : ℕ → ℕ → ℂ := fun m n => Kw (2 * T) α (Real.log m - Real.log n) with hKdef
  have hFe : F = fun t : ℝ => ∑ n ∈ Icc 1 N, a n * exp ((-(Real.log n : ℂ) * I) * (t : ℂ)) := by
    funext t; apply sum_congr rfl; intro n hn; rw [cpow_eq_exp n (mem_Icc.mp hn).1]
  have hFc : Continuous F := by rw [hFe]; fun_prop
  set g : ℝ → ℝ := fun u => (1 + Real.cos (α * u)) * ‖F u‖ ^ 2 with hg
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hv0 : ∀ u, 0 ≤ 1 + Real.cos (α * u) := fun u => by linarith [Real.neg_one_le_cos (α * u)]
  have hg0 : ∀ u, 0 ≤ g u := fun u => mul_nonneg (hv0 u) (by positivity)
  -- step 1
  have step1 : ∫ t in (-T)..T, ‖F t‖ ^ 2 ≤ ∫ u in (-(2 * T))..(2 * T), g u := by
    have hii : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b :=
      fun a b => hgc.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii _ (-T)) (hii (-T) (2 * T)),
      ← intervalIntegral.integral_add_adjacent_intervals (hii (-T) T) (hii T (2 * T))]
    have h1 : 0 ≤ ∫ u in (-(2 * T))..(-T), g u :=
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => hg0 u)
    have h2 : 0 ≤ ∫ u in T..(2 * T), g u :=
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => hg0 u)
    have h3 : ∫ t in (-T)..T, ‖F t‖ ^ 2 ≤ ∫ u in (-T)..T, g u := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((hFc.norm.pow 2).intervalIntegrable _ _) (hii _ _)
      intro u hu
      have hcos : 0 ≤ Real.cos (α * u) := by
        apply Real.cos_nonneg_of_mem_Icc
        have hαT : α * T = Real.pi / 2 := by rw [hα]; field_simp
        have hα0 : 0 < α := by positivity
        constructor
        · nlinarith [hu.1]
        · nlinarith [hu.2]
      show ‖F u‖ ^ 2 ≤ (1 + Real.cos (α * u)) * ‖F u‖ ^ 2
      nlinarith [norm_nonneg (F u), sq_nonneg ‖F u‖]
    linarith
  -- step 2
  have step2 : ((∫ u in (-(2 * T))..(2 * T), g u : ℝ) : ℂ) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, a m * (starRingEnd ℂ) (a n) * K m n := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ u : ℝ, ((g u : ℝ) : ℂ) = ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, a m * (starRingEnd ℂ) (a n) *
        (((1 + Real.cos (α * u) : ℝ) : ℂ) * exp ((-((Real.log m - Real.log n : ℝ) : ℂ) * I) * u)) := by
      intro u
      simp only [hg]
      rw [ofReal_mul, normsq_expand, mul_sum]
      apply sum_congr rfl; intro m _
      rw [mul_sum]; apply sum_congr rfl; intro n _; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_congr rfl; intro m _
      rw [intervalIntegral.integral_finsetSum]
      · apply sum_congr rfl; intro n _
        rw [intervalIntegral.integral_const_mul, weight_transform]
      · intro n _; apply Continuous.intervalIntegrable; fun_prop
    · intro m _; apply Continuous.intervalIntegrable; fun_prop
  have hgi0 : 0 ≤ ∫ u in (-(2 * T))..(2 * T), g u :=
    intervalIntegral.integral_nonneg (by linarith) (fun u _ => hg0 u)
  have step3 : ∫ u in (-(2 * T))..(2 * T), g u =
      ‖∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, a m * (starRingEnd ℂ) (a n) * K m n‖ := by
    rw [← step2, norm_real, Real.norm_eq_abs, abs_of_nonneg hgi0]
  set R : ℝ := 8 * T * (6 + 16 * (4 * (N + 1) / T)) with hR
  have hrow1 : ∀ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, ‖K m n‖ ≤ R := fun m hm =>
    row_bound T hT0 N m hm (fun n => ‖K m n‖) (fun _ => norm_nonneg _)
      (fun n => (Kw_bounds T _ hT0).1) (fun n hn => K_dist T hT0 N m n hm hn)
  have hrow2 : ∀ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N, ‖K m n‖ ≤ R := fun n hn =>
    row_bound T hT0 N n hn (fun m => ‖K m n‖) (fun _ => norm_nonneg _)
      (fun m => (Kw_bounds T _ hT0).1)
      (fun m hm => by
        have := K_dist T hT0 N m n hm hn
        rw [show ((n : ℝ) - m) ^ 2 = ((m : ℝ) - n) ^ 2 by ring]; exact this)
  have step4 : ‖∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, a m * (starRingEnd ℂ) (a n) * K m n‖ ≤
      R * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
    calc _ ≤ ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, ‖a m * (starRingEnd ℂ) (a n) * K m n‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun m _ => norm_sum_le _ _)
      _ ≤ ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 N, (‖a m‖ ^ 2 / 2 * ‖K m n‖ + ‖a n‖ ^ 2 / 2 * ‖K m n‖) := by
          apply sum_le_sum; intro m _; apply sum_le_sum; intro n _
          rw [norm_mul, norm_mul, RCLike.norm_conj]
          have := norm_nonneg (K m n)
          nlinarith [sq_nonneg (‖a m‖ - ‖a n‖), mul_nonneg this (sq_nonneg (‖a m‖ - ‖a n‖))]
      _ = ∑ m ∈ Icc 1 N, ‖a m‖ ^ 2 / 2 * ∑ n ∈ Icc 1 N, ‖K m n‖ +
          ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 / 2 * ∑ m ∈ Icc 1 N, ‖K m n‖ := by
          simp only [sum_add_distrib, mul_sum]
          congr 1
          rw [sum_comm]
      _ ≤ ∑ m ∈ Icc 1 N, ‖a m‖ ^ 2 / 2 * R + ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 / 2 * R := by
          gcongr with m hm n hn
          · exact hrow1 m hm
          · exact hrow2 n hn
      _ = R * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
          rw [← sum_mul, ← sum_div]; ring
  have hRle : R ≤ 560 * (T + N) := by
    rw [hR]
    have e : 8 * T * (6 + 16 * (4 * (N + 1) / T)) = 48 * T + 512 * (N + 1) := by
      field_simp; ring
    rw [e]; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hsum0 : 0 ≤ ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  calc ∫ t in (-T)..T, ‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2
      = ∫ t in (-T)..T, ‖F t‖ ^ 2 := rfl
    _ ≤ ∫ u in (-(2 * T))..(2 * T), g u := step1
    _ ≤ R * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by rw [step3]; exact step4
    _ ≤ 560 * (T + N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := mul_le_mul_of_nonneg_right hRle hsum0



/-! ## Discrete mean value theorem (Gallagher–Sobolev) -/

/-- Sobolev at a point: `f(t₀) ≤ ∫_{I} f + ∫_{I} |f'|` on `I = [t₀ - 1/2, t₀ + 1/2]`. -/
lemma sobolev_point (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x) (hf'c : Continuous f')
    (t₀ : ℝ) :
    f t₀ ≤ (∫ u in (t₀ - 1 / 2)..(t₀ + 1 / 2), f u) + ∫ u in (t₀ - 1 / 2)..(t₀ + 1 / 2), |f' u| := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  set D := ∫ u in (t₀ - 1 / 2)..(t₀ + 1 / 2), |f' u|
  have habs : ∀ a b : ℝ, IntervalIntegrable (fun u => |f' u|) MeasureTheory.volume a b :=
    fun a b => (hf'c.abs).intervalIntegrable a b
  have hpt : ∀ u ∈ Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2), f t₀ ≤ f u + D := by
    intro u hu
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := t₀)
      (fun x _ => hf x) (hf'c.intervalIntegrable _ _)
    have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (t₀ - 1 / 2) (t₀ + 1 / 2))]
        (fun u => |f' u|) := Filter.Eventually.of_forall fun _ => abs_nonneg _
    rcases le_total u t₀ with h | h
    · have h1 := intervalIntegral.abs_integral_le_integral_abs (f := f') (μ := MeasureTheory.volume) h
      have h2 := intervalIntegral.integral_mono_interval hu.1 h (by linarith) hnn (habs _ _)
      have h3 := le_abs_self (∫ x in u..t₀, f' x)
      linarith
    · have h1 := intervalIntegral.abs_integral_le_integral_abs (f := f') (μ := MeasureTheory.volume) h
      have h2 := intervalIntegral.integral_mono_interval (by linarith) h hu.2 hnn (habs _ _)
      rw [intervalIntegral.integral_symm] at hftc
      have h3 := neg_abs_le (∫ x in t₀..u, f' x)
      linarith
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := t₀ - 1 / 2) (b := t₀ + 1 / 2)
    (f := fun _ => f t₀) (g := fun u => f u + D) (by linarith)
    (continuous_const.intervalIntegrable _ _) ((hfc.add continuous_const).intervalIntegrable _ _) hpt
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [intervalIntegral.integral_add (hfc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have e : t₀ + 1 / 2 - (t₀ - 1 / 2) = 1 := by ring
  rw [e, one_mul, one_mul] at hmono
  exact hmono

/-- Disjoint unit intervals around well-spaced points. -/
lemma sum_disjoint_intervals (h : ℝ → ℝ) (hc : Continuous h) (h0 : ∀ u, 0 ≤ h u)
    (S : Finset ℝ) (T : ℝ) (hT : 0 ≤ T) (hS : ∀ t ∈ S, |t| ≤ T)
    (hsep : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) :
    ∑ t ∈ S, ∫ u in (t - 1 / 2)..(t + 1 / 2), h u ≤ ∫ u in (-(T + 1 / 2))..(T + 1 / 2), h u := by
  have e1 : ∀ t ∈ S, ∫ u in (t - 1 / 2)..(t + 1 / 2), h u =
      ∫ u in Set.Ioc (t - 1 / 2) (t + 1 / 2), h u := fun t _ =>
    intervalIntegral.integral_of_le (by linarith)
  rw [sum_congr rfl e1, ← MeasureTheory.integral_biUnion_finset S
    (fun t _ => measurableSet_Ioc)
    (by
      intro t ht t' ht' hne
      have hs := hsep t ht t' ht' hne
      simp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [Set.mem_Ioc] at hx hx'
      rcases le_total t t' with h1 | h1
      · rw [abs_of_nonpos (by linarith)] at hs; linarith
      · rw [abs_of_nonneg (by linarith)] at hs; linarith)
    (fun t _ => (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self),
    intervalIntegral.integral_of_le (by linarith)]
  apply MeasureTheory.setIntegral_mono_set
    ((hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (Filter.Eventually.of_forall fun u => h0 u)
  refine (Set.iUnion₂_subset fun t ht => ?_).eventuallyLE
  have := abs_le.mp (hS t ht)
  exact Set.Ioc_subset_Ioc (by linarith [this.1]) (by linarith [this.2])

/-- **Discrete mean value theorem** for well-spaced points, with one extra logarithm. -/
theorem mean_value_discrete (a : ℕ → ℂ) (N : ℕ) (T : ℝ) (hT : 1 / 2 ≤ T) (S : Finset ℝ)
    (hS : ∀ t ∈ S, |t| ≤ T) (hsep : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) :
    ∑ t ∈ S, ‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      560 * (T + 1 / 2 + N) * (3 + 2 * Real.log N) * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
  set Λ : ℝ := Real.log N with hΛ
  have hΛ0 : 0 ≤ Λ := Real.log_natCast_nonneg N
  set c : ℕ → ℂ := fun n => -(Real.log n : ℂ) * I with hc
  set F : ℝ → ℂ := fun t => ∑ n ∈ Icc 1 N, a n * exp (c n * t) with hF
  set F' : ℝ → ℂ := fun t => ∑ n ∈ Icc 1 N, (a n * c n) * exp (c n * t) with hF'
  have hFeq : ∀ t : ℝ, ∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I) = F t := by
    intro t; apply sum_congr rfl; intro n hn; rw [cpow_eq_exp n (mem_Icc.mp hn).1]
  have hF'eq : ∀ t : ℝ, ∑ n ∈ Icc 1 N, (a n * c n) * (n : ℂ) ^ (-(t : ℂ) * I) = F' t := by
    intro t; apply sum_congr rfl; intro n hn; rw [cpow_eq_exp n (mem_Icc.mp hn).1]
  have hFd : ∀ t, HasDerivAt F (F' t) t := by
    intro t
    simp only [hF, hF']
    apply HasDerivAt.fun_sum
    intro n _
    have h1 : HasDerivAt (fun s : ℝ => c n * (s : ℂ)) (c n) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (c n)
    have h2 := h1.cexp
    have h3 := h2.const_mul (a n)
    rwa [show a n * (cexp (c n * (t : ℂ)) * c n) = a n * c n * cexp (c n * (t : ℂ)) by ring] at h3
  have hFc : Continuous F := by simp only [hF]; fun_prop
  have hF'c : Continuous F' := by simp only [hF']; fun_prop
  set f : ℝ → ℝ := fun t => ‖F t‖ ^ 2 with hf
  set f' : ℝ → ℝ := fun t => 2 * inner ℝ (F t) (F' t) with hf'
  have hfd : ∀ x, HasDerivAt f (f' x) x := fun x => (hFd x).norm_sq
  have hfcont : Continuous f := by simp only [hf]; fun_prop
  have hf0 : ∀ u, 0 ≤ f u := fun u => by simp only [hf]; positivity
  have hf'c : Continuous f' := by simp only [hf']; fun_prop
  have hf'le : ∀ x, |f' x| ≤ (Λ + 1) * ‖F x‖ ^ 2 + ‖F' x‖ ^ 2 / (Λ + 1) := by
    intro x
    simp only [hf']
    rw [abs_mul, abs_two]
    have h1 := abs_real_inner_le_norm (F x) (F' x)
    have hl : 0 < Λ + 1 := by linarith
    have h2 : 2 * (‖F x‖ * ‖F' x‖) ≤ (Λ + 1) * ‖F x‖ ^ 2 + ‖F' x‖ ^ 2 / (Λ + 1) := by
      rw [← sub_nonneg]
      have : (Λ + 1) * ‖F x‖ ^ 2 + ‖F' x‖ ^ 2 / (Λ + 1) - 2 * (‖F x‖ * ‖F' x‖) =
          ((Λ + 1) * ‖F x‖ - ‖F' x‖) ^ 2 / (Λ + 1) := by field_simp; ring
      rw [this]; positivity
    linarith
  -- pointwise Sobolev, then the disjoint intervals
  have hT0 : 0 ≤ T := by linarith
  set T' : ℝ := T + 1 / 2 with hT'
  have hT'1 : 1 ≤ T' := by linarith
  have step1 : ∑ t ∈ S, f t ≤ ∫ u in (-T')..T', (f u + |f' u|) := by
    calc ∑ t ∈ S, f t ≤ ∑ t ∈ S, ∫ u in (t - 1 / 2)..(t + 1 / 2), (f u + |f' u|) := by
          apply sum_le_sum; intro t _
          have := sobolev_point f f' hfd hf'c t
          rw [intervalIntegral.integral_add (hfcont.intervalIntegrable _ _)
            (hf'c.abs.intervalIntegrable _ _)]
          exact this
      _ ≤ _ := sum_disjoint_intervals _ (hfcont.add hf'c.abs)
          (fun u => add_nonneg (hf0 u) (abs_nonneg _)) S T hT0 hS hsep
  -- the two mean values
  have hMa := mean_value_sharp a N T' hT'1
  have hMb := mean_value_sharp (fun n => a n * c n) N T' hT'1
  simp_rw [hFeq] at hMa
  simp_rw [hF'eq] at hMb
  have hb : ∑ n ∈ Icc 1 N, ‖a n * c n‖ ^ 2 ≤ Λ ^ 2 * ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := by
    rw [mul_sum]; apply sum_le_sum; intro n hn
    have hn' := mem_Icc.mp hn
    rw [norm_mul, mul_pow, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [hc, norm_mul, norm_neg, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    rw [sq_abs]
    have h1 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have h2 : Real.log n ≤ Λ := Real.log_le_log (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2)
    nlinarith
  have hsum0 : 0 ≤ ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  have hl : 0 < Λ + 1 := by linarith
  have hfi : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g MeasureTheory.volume (-T') T' :=
    fun g hg => hg.intervalIntegrable _ _
  have step2 : ∫ u in (-T')..T', (f u + |f' u|) ≤
      (∫ u in (-T')..T', f u) + ((Λ + 1) * ∫ u in (-T')..T', f u) +
        (∫ u in (-T')..T', ‖F' u‖ ^ 2) / (Λ + 1) := by
    rw [intervalIntegral.integral_add (hfi _ hfcont) (hfi _ hf'c.abs)]
    have : ∫ u in (-T')..T', |f' u| ≤
        ∫ u in (-T')..T', ((Λ + 1) * ‖F u‖ ^ 2 + ‖F' u‖ ^ 2 / (Λ + 1)) :=
      intervalIntegral.integral_mono_on (by linarith) (hfi _ hf'c.abs)
        (hfi _ (by fun_prop)) (fun u _ => hf'le u)
    rw [intervalIntegral.integral_add (hfi _ (by fun_prop)) (hfi _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div] at this
    simp only [hf]
    linarith
  set Sa := ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2
  set M := 560 * (T' + N) with hM
  have hM0 : 0 ≤ M := by positivity
  have hb2 : ∫ u in (-T')..T', ‖F' u‖ ^ 2 ≤ M * (Λ ^ 2 * Sa) :=
    hMb.trans (mul_le_mul_of_nonneg_left hb hM0)
  have hfa : ∫ u in (-T')..T', f u ≤ M * Sa := hMa
  have hfa0 : 0 ≤ ∫ u in (-T')..T', f u :=
    intervalIntegral.integral_nonneg (by linarith) (fun u _ => hf0 u)
  have hdiv : (∫ u in (-T')..T', ‖F' u‖ ^ 2) / (Λ + 1) ≤ M * Sa * Λ := by
    rw [div_le_iff₀ hl]
    have : M * (Λ ^ 2 * Sa) ≤ M * Sa * Λ * (Λ + 1) := by
      have : 0 ≤ M * Sa := mul_nonneg hM0 hsum0
      nlinarith
    linarith
  have hmid : (Λ + 1) * ∫ u in (-T')..T', f u ≤ (Λ + 1) * (M * Sa) :=
    mul_le_mul_of_nonneg_left hfa hl.le
  simp_rw [hFeq]
  calc ∑ t ∈ S, ‖F t‖ ^ 2 = ∑ t ∈ S, f t := rfl
    _ ≤ _ := step1
    _ ≤ _ := step2
    _ ≤ M * Sa + (Λ + 1) * (M * Sa) + M * Sa * Λ := by linarith
    _ = M * Sa * (2 + 2 * Λ) := by ring
    _ ≤ M * Sa * (3 + 2 * Λ) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hM0 hsum0)
    _ = 560 * (T + 1 / 2 + N) * (3 + 2 * Real.log N) * Sa := by
        rw [hM, hT', hΛ]; ring

end OMA.DirichletMVT

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 :=
  ⟨560, by norm_num, fun b N T hT => OMA.DirichletMVT.mean_value_sharp b N T hT⟩
