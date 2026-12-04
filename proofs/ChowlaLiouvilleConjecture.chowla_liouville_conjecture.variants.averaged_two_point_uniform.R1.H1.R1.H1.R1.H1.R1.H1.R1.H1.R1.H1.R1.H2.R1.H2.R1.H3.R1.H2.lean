import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @chunter18

/-!
# Lemma 12 of Matomäki–Radziwiłł for the interval `[exp((log X)^{47/48}), exp(log X / log log X)]`

* `OMA.DirichletMVT`: the mean value theorem for Dirichlet polynomials (constant 560).
* `OMA.L12`: Lemma 12 (Ramaré-type decomposition) in general form, with error
  `≪ (T/X + 1)(1/H + 1/X + 1/P + X⁻¹ ∑_{X ≤ n ≤ 4X, (n, ∏_{P ≤ p ≤ Q} p) = 1} |a_n|²)`.
* `OMA.U1`: the application. The factorisation `a_{mp} = a_m f(p)` holds since the sieving
  intervals lie below `exp(√(log X)) < P`. The number of prime factors in `[P, Q]` written with
  `primeFactors` agrees with the one in Lemma 12. The coprime term is bounded by a
  Turán–Kubilius second-moment argument, `#{n ≤ N : (n, ∏_{p ∈ S} p) = 1} ≤ (N + 2|S|)/∑_{p ∈ S} 1/p`,
  where `∑_{P ≤ p ≤ Q} 1/p → ∞` by Mertens' theorem (proved here from Chebyshev's bound) through
  squaring blocks, since `log Q / log P = (log X)^{1/48}/log log X → ∞`. The remaining errors
  `1/H`, `1/X`, `1/P` tend to zero.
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

namespace OMA.L12

open Finset Real MeasureTheory

/-- number of primes of `[Pn, Qn]` dividing `m` -/
noncomputable def om (Pn Qn m : ℕ) : ℕ := ((Finset.Icc Pn Qn).filter (fun q => q.Prime ∧ q ∣ m)).card

noncomputable def vb (H : ℝ) (p : ℕ) : ℕ := ⌊H * Real.log p⌋₊

lemma block_iff (H : ℝ) (hH : 0 < H) (p : ℕ) (hp : 1 ≤ p) (v : ℕ) :
    (Real.exp (v / H) ≤ p ∧ (p : ℝ) < Real.exp ((v + 1) / H)) ↔ vb H p = v := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hlog : 0 ≤ H * Real.log p := mul_nonneg hH.le (Real.log_nonneg (by exact_mod_cast hp))
  unfold vb
  rw [Nat.floor_eq_iff hlog]
  constructor
  · rintro ⟨h1, h2⟩
    have a1 : (v : ℝ) / H ≤ Real.log p := by rw [Real.le_log_iff_exp_le hp0]; exact h1
    have a2 : Real.log p < (v + 1) / H := by rw [Real.log_lt_iff_lt_exp hp0]; exact h2
    rw [div_le_iff₀ hH] at a1; rw [lt_div_iff₀ hH] at a2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor
    · rw [← Real.le_log_iff_exp_le hp0, div_le_iff₀ hH]; linarith
    · rw [← Real.log_lt_iff_lt_exp hp0, lt_div_iff₀ hH]; linarith

/-- the coefficient of `∑_v Q_v R_v` -/
lemma gamma_formula (X Pn Qn : ℕ) (hPn : 1 ≤ Pn) (H : ℝ) (hH : 0 < H) (c β : ℕ → ℂ) (n : ℕ) :
    ∑ v ∈ Finset.Icc ⌊H * Real.log Pn⌋₊ ⌊H * Real.log Qn⌋₊,
      ∑ p ∈ (Finset.Icc Pn Qn).filter (fun p : ℕ => p.Prime ∧ Real.exp (v / H) ≤ p ∧
          (p : ℝ) < Real.exp ((v + 1) / H)),
        ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊,
          (if p * m = n then c p * β m else 0) =
    ∑ p ∈ (Finset.Icc Pn Qn).filter Nat.Prime,
      (if p ∣ n ∧ n / p ∈ Finset.Icc ⌈X * Real.exp (-(vb H p / H))⌉₊ ⌊4 * X * Real.exp (-(vb H p / H))⌋₊
        then c p * β (n / p) else 0) := by
  -- inner sum over m
  have inner : ∀ p : ℕ, 1 ≤ p → ∀ v : ℕ,
      ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊,
        (if p * m = n then c p * β m else 0) =
      if p ∣ n ∧ n / p ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊
        then c p * β (n / p) else 0 := by
    intro p hp v
    have e : ∀ m, (p * m = n) ↔ (p ∣ n ∧ m = n / p) := by
      intro m; constructor
      · rintro rfl; exact ⟨dvd_mul_right p m, by rw [Nat.mul_div_cancel_left m (by omega)]⟩
      · rintro ⟨hd, rfl⟩; exact Nat.mul_div_cancel' hd
    simp_rw [e]
    by_cases hd : p ∣ n
    · simp only [hd, true_and]
      rw [Finset.sum_ite_eq']
    · simp [hd]
  -- regroup v and p
  have hsub : ∀ v : ℕ, (Finset.Icc Pn Qn).filter (fun p : ℕ => p.Prime ∧ Real.exp (v / H) ≤ p ∧
      (p : ℝ) < Real.exp ((v + 1) / H)) =
      ((Finset.Icc Pn Qn).filter Nat.Prime).filter (fun p => vb H p = v) := by
    intro v; ext p
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hI, hp, hb⟩; exact ⟨⟨hI, hp⟩, (block_iff H hH p (by omega) v).mp hb⟩
    · rintro ⟨⟨hI, hp⟩, hb⟩; exact ⟨hI, hp, (block_iff H hH p (by omega) v).mpr hb⟩
  simp_rw [hsub]
  rw [Finset.sum_comm' (t' := (Finset.Icc Pn Qn).filter Nat.Prime)
    (s' := fun p => {vb H p})]
  · apply Finset.sum_congr rfl; intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1.trans' hPn
    rw [Finset.sum_singleton, inner p hp1]
  · intro v p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    have key : ∀ p, (Pn ≤ p ∧ p ≤ Qn) → ⌊H * Real.log Pn⌋₊ ≤ vb H p ∧ vb H p ≤ ⌊H * Real.log Qn⌋₊ := by
      intro p hI
      constructor
      · unfold vb; apply Nat.floor_le_floor
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hPn) (by exact_mod_cast hI.1)) hH.le
      · unfold vb; apply Nat.floor_le_floor
        have : (1 : ℝ) ≤ p := by exact_mod_cast hI.1.trans' hPn
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by exact_mod_cast hI.2)) hH.le
    constructor
    · intro h
      exact ⟨h.2.2.symm, h.2.1⟩
    · intro h
      have hv : v = vb H p := h.1
      subst hv
      exact ⟨key p h.2.1, h.2, rfl⟩

lemma exp_inv_H_le (H : ℝ) (hH : 1 ≤ H) : Real.exp (1 / H) ≤ 11 / 4 := by
  have h1 : 1 / H ≤ 1 := by rw [div_le_one (by linarith)]; exact hH
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp (1 / H) ≤ Real.exp 1 := Real.exp_le_exp.mpr h1
  linarith

/-- product expansion of `∑_v Q_v R_v` -/
lemma QR_expand (X Pn Qn : ℕ) (hX : 1 ≤ X) (H : ℝ) (hH : 1 ≤ H) (c β : ℕ → ℂ) (s : ℂ) :
    ∑ v ∈ Finset.Icc ⌊H * Real.log Pn⌋₊ ⌊H * Real.log Qn⌋₊,
      (∑ p ∈ (Finset.Icc Pn Qn).filter (fun p : ℕ => p.Prime ∧ Real.exp (v / H) ≤ p ∧
          (p : ℝ) < Real.exp ((v + 1) / H)), c p * (p : ℂ) ^ (-s)) *
      (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊, β m * (m : ℂ) ^ (-s)) =
    ∑ n ∈ Finset.Icc 1 (11 * X),
      (∑ v ∈ Finset.Icc ⌊H * Real.log Pn⌋₊ ⌊H * Real.log Qn⌋₊,
        ∑ p ∈ (Finset.Icc Pn Qn).filter (fun p : ℕ => p.Prime ∧ Real.exp (v / H) ≤ p ∧
            (p : ℝ) < Real.exp ((v + 1) / H)),
          ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊,
            (if p * m = n then c p * β m else 0)) * (n : ℂ) ^ (-s) := by
  have hH0 : 0 < H := by linarith
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  -- every product lies in `[1, 11X]`
  have hmem : ∀ v : ℕ, ∀ p ∈ (Finset.Icc Pn Qn).filter (fun p : ℕ => p.Prime ∧ Real.exp (v / H) ≤ p ∧
      (p : ℝ) < Real.exp ((v + 1) / H)),
      ∀ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊,
      p * m ∈ Finset.Icc 1 (11 * X) := by
    intro v p hp m hm
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_Icc] at hm
    have hp1 := hp.2.1.one_lt
    have hm1 : 1 ≤ m := by
      refine le_trans ?_ hm.1
      rw [Nat.one_le_ceil_iff]; positivity
    have hmr : (m : ℝ) ≤ 4 * X * Real.exp (-(v / H)) :=
      (Nat.le_floor_iff (by positivity)).mp hm.2
    have hpr : (p : ℝ) < Real.exp ((v + 1) / H) := hp.2.2.2
    have hprod : ((p * m : ℕ) : ℝ) ≤ 11 * X := by
      push_cast
      have e : Real.exp ((v + 1) / H) * Real.exp (-(v / H)) = Real.exp (1 / H) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
      have := exp_inv_H_le H hH
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      calc (p : ℝ) * m ≤ Real.exp ((v + 1) / H) * (4 * X * Real.exp (-(v / H))) :=
            mul_le_mul hpr.le hmr hm0 (Real.exp_pos _).le
        _ = 4 * X * Real.exp (1 / H) := by rw [← e]; ring
        _ ≤ 11 * X := by nlinarith
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by exact_mod_cast hprod⟩
  -- expand each product and insert the `n`-sum
  have hterm : ∀ v : ℕ,
      (∑ p ∈ (Finset.Icc Pn Qn).filter (fun p : ℕ => p.Prime ∧ Real.exp (v / H) ≤ p ∧
          (p : ℝ) < Real.exp ((v + 1) / H)), c p * (p : ℂ) ^ (-s)) *
      (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊, β m * (m : ℂ) ^ (-s)) =
      ∑ p ∈ (Finset.Icc Pn Qn).filter (fun p : ℕ => p.Prime ∧ Real.exp (v / H) ≤ p ∧
          (p : ℝ) < Real.exp ((v + 1) / H)),
        ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊,
          ∑ n ∈ Finset.Icc 1 (11 * X), (if p * m = n then c p * β m else 0) * (n : ℂ) ^ (-s) := by
    intro v
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro p hp
    apply Finset.sum_congr rfl; intro m hm
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (hmem v p hp m hm)]
    push_cast
    rw [Complex.natCast_mul_natCast_cpow]; ring
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.Icc 1 (11 * X))]
  apply Finset.sum_congr rfl; intro v _
  rw [Finset.sum_comm (s := Finset.Icc 1 (11 * X))]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm (s := Finset.Icc 1 (11 * X))]

noncomputable def gam (X Pn Qn : ℕ) (H : ℝ) (c b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ (Finset.Icc Pn Qn).filter Nat.Prime,
    (if p ∣ n ∧ n / p ∈ Finset.Icc ⌈X * Real.exp (-(vb H p / H))⌉₊ ⌊4 * X * Real.exp (-(vb H p / H))⌋₊
      then c p * (b (n / p) / ((om Pn Qn (n / p) : ℂ) + 1)) else 0)

lemma om_div_ge (Pn Qn n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) :
    om Pn Qn n ≤ om Pn Qn (n / p) + 1 := by
  unfold om
  have hsub : (Finset.Icc Pn Qn).filter (fun q => q.Prime ∧ q ∣ n) ⊆
      insert p ((Finset.Icc Pn Qn).filter (fun q => q.Prime ∧ q ∣ n / p)) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases hqp : q = p
    · left; exact hqp
    · right
      refine ⟨hq.1, hq.2.1, ?_⟩
      have hn' : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
      have h2 := hq.2.2
      rw [hn'] at h2
      rcases (Nat.Prime.dvd_mul hq.2.1).mp h2 with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq.2.1 hp).mp h) hqp
      · exact h
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

lemma om_div_eq (Pn Qn n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) (hpI : p ∈ Finset.Icc Pn Qn)
    (hpn : p ∣ n) (hsq : ¬ p ∣ n / p) : om Pn Qn (n / p) + 1 = om Pn Qn n := by
  unfold om
  have heq : (Finset.Icc Pn Qn).filter (fun q => q.Prime ∧ q ∣ n) =
      insert p ((Finset.Icc Pn Qn).filter (fun q => q.Prime ∧ q ∣ n / p)) := by
    ext q
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    have hn' : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
    constructor
    · intro hq
      by_cases hqp : q = p
      · left; exact hqp
      · right
        refine ⟨hq.1, hq.2.1, ?_⟩
        have h2 := hq.2.2
        rw [hn'] at h2
        rcases (Nat.Prime.dvd_mul hq.2.1).mp h2 with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq.2.1 hp).mp h) hqp
        · exact h
    · rintro (rfl | hq)
      · exact ⟨hpI, hp, hpn⟩
      · exact ⟨hq.1, hq.2.1, hq.2.2.trans (Nat.div_dvd_of_dvd hpn)⟩
  rw [heq, Finset.card_insert_of_notMem]
  rw [Finset.mem_filter]; intro h; exact hsq h.2.2

lemma gam_norm_le (X Pn Qn : ℕ) (H : ℝ) (c b : ℕ → ℂ) (hc : ∀ p, ‖c p‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    (n : ℕ) (hn : n ≠ 0) : ‖gam X Pn Qn H c b n‖ ≤ 1 := by
  unfold gam
  refine (norm_sum_le _ _).trans ?_
  set D := (Finset.Icc Pn Qn).filter (fun q => q.Prime ∧ q ∣ n) with hD
  have hpt : ∀ p ∈ (Finset.Icc Pn Qn).filter Nat.Prime,
      ‖(if p ∣ n ∧ n / p ∈ Finset.Icc ⌈X * Real.exp (-(vb H p / H))⌉₊ ⌊4 * X * Real.exp (-(vb H p / H))⌋₊
        then c p * (b (n / p) / ((om Pn Qn (n / p) : ℂ) + 1)) else 0)‖ ≤
      if p ∣ n then 1 / (om Pn Qn n : ℝ) else 0 := by
    intro p hp
    have hpp := (Finset.mem_filter.mp hp).2
    split_ifs with h1 h2 h2
    · rw [norm_mul, norm_div]
      have hk := om_div_ge Pn Qn n p hn hpp h2
      have hden : ‖((om Pn Qn (n / p) : ℂ) + 1)‖ = (om Pn Qn (n / p) : ℝ) + 1 := by
        rw [show ((om Pn Qn (n / p) : ℂ) + 1) = ((om Pn Qn (n / p) + 1 : ℕ) : ℂ) by push_cast; ring,
          Complex.norm_natCast]; push_cast; ring
      rw [hden]
      have hk' : (om Pn Qn n : ℝ) ≤ om Pn Qn (n / p) + 1 := by exact_mod_cast hk
      have hpos : (0 : ℝ) < om Pn Qn n := by
        have : p ∈ D := by
          rw [hD, Finset.mem_filter]; exact ⟨(Finset.mem_filter.mp hp).1, hpp, h2⟩
        have := Finset.card_pos.mpr ⟨p, this⟩
        exact_mod_cast this
      calc ‖c p‖ * (‖b (n / p)‖ / ((om Pn Qn (n / p) : ℝ) + 1))
          ≤ 1 * (1 / ((om Pn Qn (n / p) : ℝ) + 1)) := by
            apply mul_le_mul (hc p) (div_le_div_of_nonneg_right (hb _) (by positivity))
              (by positivity) zero_le_one
        _ ≤ 1 / (om Pn Qn n : ℝ) := by
            rw [one_mul]; exact one_div_le_one_div_of_le hpos hk'
    · exact absurd h1.1 h2
    · simp
    · simp
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.sum_filter]
  have hDeq : ((Finset.Icc Pn Qn).filter Nat.Prime).filter (fun p => p ∣ n) = D := by
    rw [hD, Finset.filter_filter]
  rw [hDeq, Finset.sum_const, nsmul_eq_mul]
  have : (D.card : ℝ) = om Pn Qn n := by rw [hD]; rfl
  rw [this]
  rcases Nat.eq_zero_or_pos (om Pn Qn n) with h0 | h0
  · rw [h0]; simp
  · have : (0 : ℝ) < om Pn Qn n := by exact_mod_cast h0
    rw [mul_one_div_cancel this.ne']

lemma block_bounds (H : ℝ) (hH : 0 < H) (p : ℕ) (hp : 1 ≤ p) :
    Real.exp (vb H p / H) ≤ p ∧ (p : ℝ) < Real.exp ((vb H p + 1) / H) :=
  (block_iff H hH p hp (vb H p)).mpr rfl

lemma gam_support (X Pn Qn : ℕ) (hX : 1 ≤ X) (hPn : 1 ≤ Pn) (H : ℝ) (hH : 0 < H) (c b : ℕ → ℂ) (n : ℕ)
    (h : gam X Pn Qn H c b n ≠ 0) : (X : ℝ) ≤ n ∧ (n : ℝ) < 4 * X * Real.exp (1 / H) := by
  unfold gam at h
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hcond : p ∣ n ∧ n / p ∈ Finset.Icc ⌈X * Real.exp (-(vb H p / H))⌉₊
      ⌊4 * X * Real.exp (-(vb H p / H))⌋₊ := by
    by_contra hc; rw [if_neg hc] at hne; exact hne rfl
  have hp1 : 1 ≤ p := le_trans hPn (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
  obtain ⟨hb1, hb2⟩ := block_bounds H hH p hp1
  obtain ⟨hd, hm⟩ := hcond
  rw [Finset.mem_Icc] at hm
  have hn : (n : ℝ) = p * ((n / p : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
  have hm1 : X * Real.exp (-(vb H p / H)) ≤ ((n / p : ℕ) : ℝ) := Nat.ceil_le.mp hm.1
  have hm2 : ((n / p : ℕ) : ℝ) ≤ 4 * X * Real.exp (-(vb H p / H)) :=
    (Nat.le_floor_iff (by positivity)).mp hm.2
  have e1 : Real.exp (vb H p / H) * Real.exp (-(vb H p / H)) = 1 := by
    rw [← Real.exp_add]; simp
  have e2 : Real.exp ((vb H p + 1) / H) * Real.exp (-(vb H p / H)) = Real.exp (1 / H) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hq0 : (0 : ℝ) ≤ ((n / p : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · rw [hn]
    calc (X : ℝ) = Real.exp (vb H p / H) * (X * Real.exp (-(vb H p / H))) := by
          rw [show Real.exp (vb H p / H) * (X * Real.exp (-(vb H p / H))) =
            X * (Real.exp (vb H p / H) * Real.exp (-(vb H p / H))) by ring, e1, mul_one]
      _ ≤ p * ((n / p : ℕ) : ℝ) := mul_le_mul hb1 hm1 (by positivity) hp0.le
  · rw [hn]
    have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    rcases eq_or_lt_of_le hq0 with h0 | h0
    · rw [← h0, mul_zero]
      have : (0 : ℝ) < X := by exact_mod_cast hX
      positivity
    · calc (p : ℝ) * ((n / p : ℕ) : ℝ) < Real.exp ((vb H p + 1) / H) * ((n / p : ℕ) : ℝ) :=
          mul_lt_mul_of_pos_right hb2 h0
        _ ≤ Real.exp ((vb H p + 1) / H) * (4 * X * Real.exp (-(vb H p / H))) :=
          mul_le_mul_of_nonneg_left hm2 (Real.exp_pos _).le
        _ = 4 * X * Real.exp (1 / H) := by rw [← e2]; ring

lemma gam_noprime (X Pn Qn : ℕ) (H : ℝ) (c b : ℕ → ℂ) (n : ℕ) (h : om Pn Qn n = 0) :
    gam X Pn Qn H c b n = 0 := by
  unfold gam
  apply Finset.sum_eq_zero
  intro p hp
  rw [if_neg]
  rintro ⟨hd, _⟩
  have : p ∈ (Finset.Icc Pn Qn).filter (fun q => q.Prime ∧ q ∣ n) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, hd⟩
  have := Finset.card_pos.mpr ⟨p, this⟩
  unfold om at h; omega

lemma gam_good (X Pn Qn : ℕ) (hPn : 1 ≤ Pn) (H : ℝ) (hH : 0 < H) (a b c : ℕ → ℂ)
    (hfac : ∀ m p, p.Prime → p ∈ Finset.Icc Pn Qn → ¬ p ∣ m → a (m * p) = b m * c p)
    (n : ℕ) (hn0 : n ≠ 0) (hlo : (X : ℝ) * Real.exp (1 / H) ≤ n) (hhi : n ≤ 4 * X)
    (hom : 1 ≤ om Pn Qn n) (hsq : ∀ p ∈ Finset.Icc Pn Qn, p.Prime → p ∣ n → ¬ p ∣ n / p) :
    gam X Pn Qn H c b n = a n := by
  unfold gam
  have hpt : ∀ p ∈ (Finset.Icc Pn Qn).filter Nat.Prime,
      (if p ∣ n ∧ n / p ∈ Finset.Icc ⌈X * Real.exp (-(vb H p / H))⌉₊ ⌊4 * X * Real.exp (-(vb H p / H))⌋₊
        then c p * (b (n / p) / ((om Pn Qn (n / p) : ℂ) + 1)) else 0) =
      if p ∣ n then a n / (om Pn Qn n : ℂ) else 0 := by
    intro p hp
    have hpI := (Finset.mem_filter.mp hp).1
    have hpp := (Finset.mem_filter.mp hp).2
    have hp1 : 1 ≤ p := le_trans hPn (Finset.mem_Icc.mp hpI).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1
    by_cases hd : p ∣ n
    · have hmem : n / p ∈ Finset.Icc ⌈X * Real.exp (-(vb H p / H))⌉₊ ⌊4 * X * Real.exp (-(vb H p / H))⌋₊ := by
        obtain ⟨hb1, hb2⟩ := block_bounds H hH p hp1
        have hq : ((n / p : ℕ) : ℝ) = n / p := Nat.cast_div hd (by positivity)
        rw [Finset.mem_Icc]
        constructor
        · apply Nat.ceil_le.mpr
          rw [hq, le_div_iff₀ hp0]
          have e2 : Real.exp ((vb H p + 1) / H) * Real.exp (-(vb H p / H)) = Real.exp (1 / H) := by
            rw [← Real.exp_add]; congr 1; field_simp; ring
          have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
          calc (X : ℝ) * Real.exp (-(vb H p / H)) * p
              ≤ X * Real.exp (-(vb H p / H)) * Real.exp ((vb H p + 1) / H) :=
                mul_le_mul_of_nonneg_left hb2.le (by positivity)
            _ = X * Real.exp (1 / H) := by rw [← e2]; ring
            _ ≤ n := hlo
        · apply (Nat.le_floor_iff (by positivity)).mpr
          rw [hq, div_le_iff₀ hp0]
          have e1 : Real.exp (-(vb H p / H)) * Real.exp (vb H p / H) = 1 := by
            rw [← Real.exp_add]; simp
          have hn4 : (n : ℝ) ≤ 4 * X := by exact_mod_cast hhi
          calc (n : ℝ) ≤ 4 * X := hn4
            _ = 4 * X * Real.exp (-(vb H p / H)) * Real.exp (vb H p / H) := by rw [mul_assoc, e1, mul_one]
            _ ≤ 4 * X * Real.exp (-(vb H p / H)) * p :=
                mul_le_mul_of_nonneg_left hb1 (by positivity)
      rw [if_pos ⟨hd, hmem⟩, if_pos hd]
      have hns := hsq p hpI hpp hd
      have hk := om_div_eq Pn Qn n p hn0 hpp hpI hd hns
      have ha : a n = b (n / p) * c p := by
        rw [← hfac (n / p) p hpp hpI hns, Nat.div_mul_cancel hd]
      rw [ha, ← hk]
      push_cast
      have : ((om Pn Qn (n / p) : ℂ) + 1) ≠ 0 := by
        rw [show ((om Pn Qn (n / p) : ℂ) + 1) = ((om Pn Qn (n / p) + 1 : ℕ) : ℂ) by push_cast; ring]
        exact_mod_cast Nat.succ_ne_zero (om Pn Qn (n / p))
      field_simp
    · rw [if_neg (fun h => hd h.1), if_neg hd]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : ((((Finset.Icc Pn Qn).filter (fun p => p.Prime ∧ p ∣ n)).card : ℕ) : ℂ) = (om Pn Qn n : ℂ) := rfl
  rw [hc]
  have : (om Pn Qn n : ℂ) ≠ 0 := by exact_mod_cast (show om Pn Qn n ≠ 0 by omega)
  field_simp

open Classical in
lemma rho_bound (X Pn Qn : ℕ) (hX : 1 ≤ X) (hPn : 1 ≤ Pn) (H : ℝ) (hH : 1 ≤ H) (a b c : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1) (hc : ∀ p, ‖c p‖ ≤ 1)
    (hfac : ∀ m p, p.Prime → p ∈ Finset.Icc Pn Qn → ¬ p ∣ m → a (m * p) = b m * c p)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖(if X ≤ n ∧ n ≤ 4 * X then a n else 0) - gam X Pn Qn H c b n‖ ^ 2 ≤
      4 * (if ((X ≤ n ∧ (n : ℝ) < X * Real.exp (1 / H)) ∨ (4 * X < n ∧ (n : ℝ) < 4 * X * Real.exp (1 / H)) ∨
          (X ≤ n ∧ n ≤ 11 * X ∧ ∃ p ∈ Finset.Icc Pn Qn, p.Prime ∧ p * p ∣ n)) then (1 : ℝ) else 0) +
      (if X ≤ n ∧ n ≤ 4 * X ∧ om Pn Qn n = 0 then ‖a n‖ ^ 2 else 0) := by
  have hH0 : 0 < H := by linarith
  have hn0 : n ≠ 0 := by omega
  have hg1 := gam_norm_le X Pn Qn H c b hc hb n hn0
  have hsupp := gam_support X Pn Qn hX hPn H hH0 c b n
  have he := exp_inv_H_le H hH
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  -- generic bound by 4
  have h4 : ‖(if X ≤ n ∧ n ≤ 4 * X then a n else 0) - gam X Pn Qn H c b n‖ ^ 2 ≤ 4 := by
    have : ‖(if X ≤ n ∧ n ≤ 4 * X then a n else 0)‖ ≤ 1 := by
      split_ifs
      · exact ha n
      · simp
    have h2 := norm_sub_le (if X ≤ n ∧ n ≤ 4 * X then a n else 0) (gam X Pn Qn H c b n)
    have h0 := norm_nonneg ((if X ≤ n ∧ n ≤ 4 * X then a n else 0) - gam X Pn Qn H c b n)
    nlinarith
  have hB3nn : (0 : ℝ) ≤ (if X ≤ n ∧ n ≤ 4 * X ∧ om Pn Qn n = 0 then ‖a n‖ ^ 2 else 0) := by
    split_ifs <;> positivity
  have hBdnn : (0 : ℝ) ≤ (if ((X ≤ n ∧ (n : ℝ) < X * Real.exp (1 / H)) ∨ (4 * X < n ∧ (n : ℝ) < 4 * X * Real.exp (1 / H)) ∨
          (X ≤ n ∧ n ≤ 11 * X ∧ ∃ p ∈ Finset.Icc Pn Qn, p.Prime ∧ p * p ∣ n)) then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  by_cases hlow : X ≤ n
  · by_cases hhi : n ≤ 4 * X
    · rw [if_pos ⟨hlow, hhi⟩]
      by_cases hom : om Pn Qn n = 0
      · rw [gam_noprime X Pn Qn H c b n hom, sub_zero,
          if_pos (show X ≤ n ∧ n ≤ 4 * X ∧ om Pn Qn n = 0 from ⟨hlow, hhi, hom⟩)]
        linarith
      · by_cases hgood : (X : ℝ) * Real.exp (1 / H) ≤ n ∧
            ∀ p ∈ Finset.Icc Pn Qn, p.Prime → p ∣ n → ¬ p ∣ n / p
        · rw [gam_good X Pn Qn hPn H hH0 a b c hfac n hn0 hgood.1 hhi (by omega) hgood.2, sub_self,
            norm_zero]
          have : (0 : ℝ) ^ 2 = 0 := by norm_num
          linarith
        · have hbad : ((X ≤ n ∧ (n : ℝ) < X * Real.exp (1 / H)) ∨ (4 * X < n ∧ (n : ℝ) < 4 * X * Real.exp (1 / H)) ∨
              (X ≤ n ∧ n ≤ 11 * X ∧ ∃ p ∈ Finset.Icc Pn Qn, p.Prime ∧ p * p ∣ n)) := by
            by_cases hlo : (X : ℝ) * Real.exp (1 / H) ≤ n
            · right; right
              refine ⟨hlow, by omega, ?_⟩
              push Not at hgood
              obtain ⟨p, hpI, hpp, hpn, hpp2⟩ := hgood hlo
              refine ⟨p, hpI, hpp, ?_⟩
              have := Nat.mul_dvd_mul_left p hpp2
              rwa [Nat.mul_div_cancel' hpn] at this
            · left; exact ⟨hlow, by linarith⟩
          have h4' := h4
          rw [if_pos (show X ≤ n ∧ n ≤ 4 * X from ⟨hlow, hhi⟩)] at h4'
          rw [if_pos hbad]; linarith
    · rw [if_neg (fun h => hhi h.2), zero_sub, norm_neg]
      by_cases hg : gam X Pn Qn H c b n = 0
      · rw [hg, norm_zero]
        have : (0 : ℝ) ^ 2 = 0 := by norm_num
        linarith
      · have hs := hsupp hg
        have hbad : ((X ≤ n ∧ (n : ℝ) < X * Real.exp (1 / H)) ∨ (4 * X < n ∧ (n : ℝ) < 4 * X * Real.exp (1 / H)) ∨
              (X ≤ n ∧ n ≤ 11 * X ∧ ∃ p ∈ Finset.Icc Pn Qn, p.Prime ∧ p * p ∣ n)) := by
          right; left; exact ⟨by omega, hs.2⟩
        rw [if_pos hbad]
        have : ‖gam X Pn Qn H c b n‖ ^ 2 ≤ 1 := by
          have := norm_nonneg (gam X Pn Qn H c b n); nlinarith
        linarith
  · rw [if_neg (fun h => hlow h.1)]
    have hg : gam X Pn Qn H c b n = 0 := by
      by_contra hg
      have := (hsupp hg).1
      exact hlow (by exact_mod_cast this)
    rw [hg, sub_zero, norm_zero]
    have : (0 : ℝ) ^ 2 = 0 := by norm_num
    linarith

lemma inv_sq_tail (N K : ℕ) (hN : 1 ≤ N) : ∑ k ∈ Finset.Icc N K, (1 : ℝ) / ((k : ℝ) * k) ≤ 2 / N := by
  have key : ∀ K : ℕ, ∑ k ∈ Finset.Icc N K, (1 : ℝ) / ((k : ℝ) * k) ≤ 2 / N - 1 / (max K N : ℕ) := by
    intro K
    induction K with
    | zero =>
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have : (max 0 N : ℕ) = N := by omega
      rw [this]
      have : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_sub_div_same]; norm_num
    | succ k ih =>
      by_cases hk : N ≤ k + 1
      · rw [Finset.sum_Icc_succ_top hk]
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
        by_cases hkN : N ≤ k
        · have e1 : (max k N : ℕ) = k := by omega
          have e2 : (max (k + 1) N : ℕ) = k + 1 := by omega
          rw [e1] at ih; rw [e2]
          have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans hN hkN
          have : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
            push_cast
            rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
        · have hNk : N = k + 1 := by omega
          rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_add]
          have e2 : (max (k + 1) N : ℕ) = N := by omega
          rw [e2, hNk]
          have hN1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := hk1
          rw [div_le_iff₀ (by positivity)]
          rw [show (2 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))
            = ((k + 1 : ℕ) : ℝ) by field_simp; ring]
          linarith
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        have e2 : (max (k + 1) N : ℕ) = N := by omega
        rw [e2]
        have : (0 : ℝ) < N := by exact_mod_cast hN
        rw [div_sub_div_same]; norm_num
  have := key K
  have : (0 : ℝ) ≤ 1 / (max K N : ℕ) := by positivity
  linarith

lemma card_dvd_le (M d : ℕ) (hd : 1 ≤ d) :
    (((Finset.Icc 1 M).filter (fun n => d ∣ n)).card : ℝ) ≤ M / d := by
  have h : (Finset.Icc 1 M) = Finset.Ioc 0 M := by ext n; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h, Nat.Ioc_filter_dvd_card_eq_div]
  exact Nat.cast_div_le

open Classical in
lemma count_bad (X Pn Qn : ℕ) (hX : 1 ≤ X) (hPn : 1 ≤ Pn) (H : ℝ) (hH : 1 ≤ H) :
    ∑ n ∈ Finset.Icc 1 (11 * X),
      (if ((X ≤ n ∧ (n : ℝ) < X * Real.exp (1 / H)) ∨ (4 * X < n ∧ (n : ℝ) < 4 * X * Real.exp (1 / H)) ∨
          (X ≤ n ∧ n ≤ 11 * X ∧ ∃ p ∈ Finset.Icc Pn Qn, p.Prime ∧ p * p ∣ n)) then (1 : ℝ) else 0) ≤
      2 * X / H + 1 + 8 * X / H + 22 * X / Pn := by
  have hH0 : 0 < H := by linarith
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hexp : Real.exp (1 / H) - 1 ≤ 2 / H := by
    have h1 : |1 / H| ≤ 1 := by rw [abs_of_pos (by positivity), div_le_one hH0]; exact hH
    have := Real.abs_exp_sub_one_le h1
    rw [abs_of_pos (by positivity : (0:ℝ) < 1 / H)] at this
    have h2 := le_abs_self (Real.exp (1 / H) - 1)
    have h3 : 2 * (1 / H) = 2 / H := by ring
    linarith
  have hexp0 : 1 ≤ Real.exp (1 / H) := Real.one_le_exp (by positivity)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  set S1 := (Finset.Icc 1 (11 * X)).filter (fun n => X ≤ n ∧ (n : ℝ) < X * Real.exp (1 / H))
  set S2 := (Finset.Icc 1 (11 * X)).filter (fun n => 4 * X < n ∧ (n : ℝ) < 4 * X * Real.exp (1 / H))
  set S3 := ((Finset.Icc Pn Qn).filter Nat.Prime).biUnion
    (fun p => (Finset.Icc 1 (11 * X)).filter (fun n => p * p ∣ n))
  have hsub : (Finset.Icc 1 (11 * X)).filter (fun n => (X ≤ n ∧ (n : ℝ) < X * Real.exp (1 / H)) ∨
      (4 * X < n ∧ (n : ℝ) < 4 * X * Real.exp (1 / H)) ∨
      (X ≤ n ∧ n ≤ 11 * X ∧ ∃ p ∈ Finset.Icc Pn Qn, p.Prime ∧ p * p ∣ n)) ⊆ S1 ∪ S2 ∪ S3 := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rcases hn.2 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn.1, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn.1, h⟩))
    · obtain ⟨p, hpI, hpp, hpd⟩ := h.2.2
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpI, hpp⟩,
        Finset.mem_filter.mpr ⟨hn.1, hpd⟩⟩)
  have c1 : (S1.card : ℝ) ≤ 2 * X / H + 1 := by
    have hs : S1 ⊆ Finset.Icc X ⌊X * Real.exp (1 / H)⌋₊ := by
      intro n hn
      rw [Finset.mem_filter] at hn
      exact Finset.mem_Icc.mpr ⟨hn.2.1, Nat.le_floor hn.2.2.le⟩
    have := Finset.card_le_card hs
    rw [Nat.card_Icc] at this
    have h2 : ((⌊X * Real.exp (1 / H)⌋₊ + 1 - X : ℕ) : ℝ) ≤ X * Real.exp (1 / H) + 1 - X := by
      have hf := Nat.floor_le (show (0 : ℝ) ≤ X * Real.exp (1 / H) by positivity)
      have : X ≤ ⌊X * Real.exp (1 / H)⌋₊ + 1 := by
        have : X ≤ ⌊X * Real.exp (1 / H)⌋₊ := Nat.le_floor (by nlinarith)
        omega
      rw [Nat.cast_sub this]; push_cast; linarith
    have h3 : (X : ℝ) * Real.exp (1 / H) + 1 - X ≤ 2 * X / H + 1 := by
      have : (X : ℝ) * (Real.exp (1 / H) - 1) ≤ X * (2 / H) := mul_le_mul_of_nonneg_left hexp (by linarith)
      have e : (X : ℝ) * (2 / H) = 2 * X / H := by ring
      linarith
    calc (S1.card : ℝ) ≤ ((⌊X * Real.exp (1 / H)⌋₊ + 1 - X : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ _ := h2.trans h3
  have c2 : (S2.card : ℝ) ≤ 8 * X / H := by
    have hs : S2 ⊆ Finset.Icc (4 * X + 1) ⌊4 * X * Real.exp (1 / H)⌋₊ := by
      intro n hn
      rw [Finset.mem_filter] at hn
      exact Finset.mem_Icc.mpr ⟨hn.2.1, Nat.le_floor hn.2.2.le⟩
    have := Finset.card_le_card hs
    rw [Nat.card_Icc] at this
    have h2 : ((⌊4 * X * Real.exp (1 / H)⌋₊ + 1 - (4 * X + 1) : ℕ) : ℝ) ≤ 4 * X * Real.exp (1 / H) - 4 * X := by
      have hf := Nat.floor_le (show (0 : ℝ) ≤ 4 * X * Real.exp (1 / H) by positivity)
      have : 4 * X ≤ ⌊4 * X * Real.exp (1 / H)⌋₊ := Nat.le_floor (by push_cast; nlinarith)
      rw [show ⌊4 * X * Real.exp (1 / H)⌋₊ + 1 - (4 * X + 1) = ⌊4 * X * Real.exp (1 / H)⌋₊ - 4 * X by omega,
        Nat.cast_sub this]
      push_cast; linarith
    have h3 : 4 * (X : ℝ) * Real.exp (1 / H) - 4 * X ≤ 8 * X / H := by
      have : 4 * (X : ℝ) * (Real.exp (1 / H) - 1) ≤ 4 * X * (2 / H) := mul_le_mul_of_nonneg_left hexp (by linarith)
      have e : 4 * (X : ℝ) * (2 / H) = 8 * X / H := by ring
      linarith
    calc (S2.card : ℝ) ≤ ((⌊4 * X * Real.exp (1 / H)⌋₊ + 1 - (4 * X + 1) : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ _ := h2.trans h3
  have c3 : (S3.card : ℝ) ≤ 22 * X / Pn := by
    have h1 := Finset.card_biUnion_le (s := (Finset.Icc Pn Qn).filter Nat.Prime)
      (t := fun p => (Finset.Icc 1 (11 * X)).filter (fun n => p * p ∣ n))
    have h2 : ∀ p ∈ (Finset.Icc Pn Qn).filter Nat.Prime,
        (((Finset.Icc 1 (11 * X)).filter (fun n => p * p ∣ n)).card : ℝ) ≤ (11 * X : ℕ) * (1 / ((p : ℝ) * p)) := by
      intro p hp
      have hp1 : 1 ≤ p * p := Nat.one_le_iff_ne_zero.mpr (by
        have := (Finset.mem_filter.mp hp).2.pos; positivity)
      have := card_dvd_le (11 * X) (p * p) hp1
      rw [mul_one_div]; push_cast at this ⊢; exact this
    have h3 : ∑ p ∈ (Finset.Icc Pn Qn).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * p) ≤ 2 / Pn := by
      refine le_trans ?_ (inv_sq_tail Pn Qn hPn)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    calc (S3.card : ℝ) ≤ ∑ p ∈ (Finset.Icc Pn Qn).filter Nat.Prime,
          (((Finset.Icc 1 (11 * X)).filter (fun n => p * p ∣ n)).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ p ∈ (Finset.Icc Pn Qn).filter Nat.Prime, (11 * X : ℕ) * (1 / ((p : ℝ) * p)) :=
          Finset.sum_le_sum h2
      _ = (11 * X : ℕ) * ∑ p ∈ (Finset.Icc Pn Qn).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * p) := by
          rw [Finset.mul_sum]
      _ ≤ (11 * X : ℕ) * (2 / Pn) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 22 * X / Pn := by push_cast; ring
  have := Finset.card_le_card hsub
  have h4 : ((S1 ∪ S2 ∪ S3).card : ℝ) ≤ S1.card + S2.card + S3.card := by
    have a1 := Finset.card_union_le (S1 ∪ S2) S3
    have a2 := Finset.card_union_le S1 S2
    exact_mod_cast (le_trans a1 (by omega))
  calc _ ≤ ((S1 ∪ S2 ∪ S3).card : ℝ) := by exact_mod_cast this
    _ ≤ _ := by linarith

lemma cpow_cont_nat (p : ℕ) (hp : p ≠ 0) : Continuous (fun t : ℝ => (p : ℂ) ^ (-(1 + t * Complex.I))) :=
  ((by fun_prop : Continuous fun t : ℝ => -(1 + (t : ℂ) * Complex.I))).const_cpow
    (Or.inl (by exact_mod_cast hp))

lemma poly_cont (S : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ p ∈ S, c p * (p : ℂ) ^ (-(1 + t * Complex.I))) := by
  refine continuous_finsetSum _ (fun p _ => continuous_const.mul ?_)
  by_cases hp : p = 0
  · subst hp
    have : (fun t : ℝ => ((0 : ℕ) : ℂ) ^ (-(1 + t * Complex.I))) = fun _ => 0 := by
      funext t
      rw [Nat.cast_zero, Complex.zero_cpow]
      intro h; have := congrArg Complex.re h; simp at this
    rw [this]; exact continuous_const
  · exact cpow_cont_nat p hp

lemma ind_ii (g : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S) (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (S.indicator g) volume a b :=
  ⟨(hg.intervalIntegrable a b).1.indicator hS, (hg.intervalIntegrable a b).2.indicator hS⟩

open Classical in
/-- **Lemma 12 of Matomäki–Radziwiłł** (Ramaré-type decomposition), for `a` supported on
`[X, 4X]`. -/
theorem lemma12 (C0 : ℝ) (hC0 : 0 < C0) (hmvt : ∀ b : ℕ → ℂ, ∀ N : ℕ, ∀ T : ℝ, 1 ≤ T →
    ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
      C0 * (T + N) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)
    (X Pn Qn : ℕ) (hX : 1 ≤ X) (hPn : 1 ≤ Pn) (H : ℝ) (hH : 1 ≤ H) (a b c : ℕ → ℂ)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1) (hc : ∀ p, ‖c p‖ ≤ 1)
    (hfac : ∀ m p, p.Prime → p ∈ Finset.Icc Pn Qn → ¬ p ∣ m → a (m * p) = b m * c p)
    (T : ℝ) (hT : 1 ≤ T) (W : Set ℝ) (hW : MeasurableSet W) :
    ∫ t in (1 : ℝ)..T, W.indicator (fun t : ℝ =>
        ‖∑ n ∈ Finset.Icc X (4 * X), a n * (n : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t ≤
      2 * ((Finset.Icc ⌊H * Real.log Pn⌋₊ ⌊H * Real.log Qn⌋₊).card : ℝ) *
        (∑ v ∈ Finset.Icc ⌊H * Real.log Pn⌋₊ ⌊H * Real.log Qn⌋₊,
          ∫ t in (1 : ℝ)..T, W.indicator (fun t : ℝ =>
            ‖(∑ p ∈ (Finset.Icc Pn Qn).filter (fun p : ℕ => p.Prime ∧ Real.exp (v / H) ≤ p ∧
                (p : ℝ) < Real.exp ((v + 1) / H)), c p * (p : ℂ) ^ (-(1 + t * Complex.I))) *
              ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊,
                b m / ((om Pn Qn m : ℂ) + 1) * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t) +
      22 * C0 * (T / X + 1) * (40 / H + 8 / X + 88 / Pn +
        (∑ n ∈ Finset.Icc X (4 * X), (if om Pn Qn n = 0 then ‖a n‖ ^ 2 else 0)) / X) := by
  have hH0 : 0 < H := by linarith
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  set V := Finset.Icc ⌊H * Real.log Pn⌋₊ ⌊H * Real.log Qn⌋₊ with hV
  set β : ℕ → ℂ := fun m => b m / ((om Pn Qn m : ℂ) + 1) with hβ
  set α : ℕ → ℂ := fun n => if X ≤ n ∧ n ≤ 4 * X then a n else 0 with hα
  set ρ : ℕ → ℂ := fun n => α n - gam X Pn Qn H c b n with hρ
  set G : ℕ → ℝ → ℂ := fun v t => (∑ p ∈ (Finset.Icc Pn Qn).filter (fun p : ℕ => p.Prime ∧
      Real.exp (v / H) ≤ p ∧ (p : ℝ) < Real.exp ((v + 1) / H)), c p * (p : ℂ) ^ (-(1 + t * Complex.I))) *
      ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊,
        β m * (m : ℂ) ^ (-(1 + t * Complex.I)) with hG
  set Rho : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 (11 * X), ρ n * (n : ℂ) ^ (-(1 + t * Complex.I)) with hRho
  -- the decomposition `A = ∑_v G_v + Rho`
  have hdec : ∀ t : ℝ, ∑ n ∈ Finset.Icc X (4 * X), a n * (n : ℂ) ^ (-(1 + t * Complex.I)) =
      ∑ v ∈ V, G v t + Rho t := by
    intro t
    have h1 : ∑ v ∈ V, G v t = ∑ n ∈ Finset.Icc 1 (11 * X), gam X Pn Qn H c b n * (n : ℂ) ^ (-(1 + t * Complex.I)) := by
      simp only [hG, hV]
      rw [QR_expand X Pn Qn hX H hH c β (1 + t * Complex.I)]
      apply Finset.sum_congr rfl; intro n _
      rw [gamma_formula X Pn Qn hPn H hH0 c β n]
      rfl
    have h2 : ∑ n ∈ Finset.Icc X (4 * X), a n * (n : ℂ) ^ (-(1 + t * Complex.I)) =
        ∑ n ∈ Finset.Icc 1 (11 * X), α n * (n : ℂ) ^ (-(1 + t * Complex.I)) := by
      rw [← Finset.sum_subset (s₁ := Finset.Icc X (4 * X)) (s₂ := Finset.Icc 1 (11 * X))]
      · apply Finset.sum_congr rfl; intro n hn
        have := Finset.mem_Icc.mp hn
        simp only [hα, if_pos this]
      · intro n hn; have := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro n _ hn
        have : ¬ (X ≤ n ∧ n ≤ 4 * X) := fun h => hn (Finset.mem_Icc.mpr h)
        simp only [hα, if_neg this, zero_mul]
    rw [h1, h2, hRho, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _
    simp only [hρ]; ring
  -- pointwise bound
  have hptw : ∀ t : ℝ, W.indicator (fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc X (4 * X), a n * (n : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t ≤
      2 * (V.card : ℝ) * ∑ v ∈ V, W.indicator (fun t => ‖G v t‖ ^ 2) t + 2 * ‖Rho t‖ ^ 2 := by
    intro t
    have hR0 : 0 ≤ 2 * ‖Rho t‖ ^ 2 := by positivity
    by_cases ht : t ∈ W
    · simp only [Set.indicator_of_mem ht]
      rw [hdec t]
      have e1 : ‖∑ v ∈ V, G v t + Rho t‖ ^ 2 ≤ 2 * ‖∑ v ∈ V, G v t‖ ^ 2 + 2 * ‖Rho t‖ ^ 2 := by
        have := norm_add_le (∑ v ∈ V, G v t) (Rho t)
        have h0 := norm_nonneg (∑ v ∈ V, G v t + Rho t)
        nlinarith [norm_nonneg (∑ v ∈ V, G v t), norm_nonneg (Rho t),
          sq_nonneg (‖∑ v ∈ V, G v t‖ - ‖Rho t‖)]
      have e2 : ‖∑ v ∈ V, G v t‖ ^ 2 ≤ (V.card : ℝ) * ∑ v ∈ V, ‖G v t‖ ^ 2 := by
        have h1 := norm_sum_le V (fun v => G v t)
        have h2 := sq_sum_le_card_mul_sum_sq (s := V) (f := fun v => ‖G v t‖)
        have h3 : ‖∑ v ∈ V, G v t‖ ^ 2 ≤ (∑ v ∈ V, ‖G v t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        linarith
      linarith
    · simp only [Set.indicator_of_notMem ht, Finset.sum_const_zero, mul_zero, zero_add]
      exact hR0
  -- continuity
  have hGc : ∀ v, Continuous (fun t => ‖G v t‖ ^ 2) := fun v =>
    ((poly_cont _ _).mul (poly_cont _ _)).norm.pow 2
  have hRc : Continuous (fun t => ‖Rho t‖ ^ 2) := (poly_cont _ _).norm.pow 2
  have hAc : Continuous (fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc X (4 * X), a n * (n : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) :=
    (poly_cont _ _).norm.pow 2
  have hiG : ∀ v ∈ V, IntervalIntegrable (fun t => W.indicator (fun t => ‖G v t‖ ^ 2) t) volume 1 T :=
    fun v _ => ind_ii _ W hW (hGc v) 1 T
  have hiS : IntervalIntegrable (fun t => ∑ v ∈ V, W.indicator (fun t => ‖G v t‖ ^ 2) t) volume 1 T := by
    have := IntervalIntegrable.sum V hiG
    have e : (fun t => ∑ v ∈ V, W.indicator (fun t => ‖G v t‖ ^ 2) t) =
        ∑ v ∈ V, (fun t => W.indicator (fun t => ‖G v t‖ ^ 2) t) := by
      funext t; simp [Finset.sum_apply]
    rw [e]; exact this
  have hint1 : ∫ t in (1 : ℝ)..T, W.indicator (fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc X (4 * X), a n * (n : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t ≤
      2 * (V.card : ℝ) * (∑ v ∈ V, ∫ t in (1 : ℝ)..T, W.indicator (fun t => ‖G v t‖ ^ 2) t) +
        2 * ∫ t in (1 : ℝ)..T, ‖Rho t‖ ^ 2 := by
    have hi := intervalIntegral.integral_mono_on hT (ind_ii _ W hW hAc 1 T)
      ((hiS.const_mul (2 * (V.card : ℝ))).add ((hRc.intervalIntegrable 1 T).const_mul 2)) (fun t _ => hptw t)
    rw [intervalIntegral.integral_add (hiS.const_mul _) ((hRc.intervalIntegrable 1 T).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum hiG] at hi
    exact hi
  -- the error polynomial via the mean value theorem
  have hRrw : ∀ t : ℝ, Rho t = ∑ n ∈ Finset.Icc 1 (11 * X), (ρ n / n) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    intro t
    simp only [hRho]
    apply Finset.sum_congr rfl; intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show n ≠ 0 by omega)
    rw [show (-(1 + (t : ℂ) * Complex.I)) = (-1 : ℂ) + (-(t : ℂ) * Complex.I) by ring,
      Complex.cpow_add _ _ hn0, Complex.cpow_neg_one]
    field_simp
  have hRmvt : ∫ t in (1 : ℝ)..T, ‖Rho t‖ ^ 2 ≤
      C0 * (T + ((11 * X : ℕ) : ℝ)) * ∑ n ∈ Finset.Icc 1 (11 * X), ‖ρ n / n‖ ^ 2 := by
    have hc2 : Continuous (fun t : ℝ =>
        ‖∑ n ∈ Finset.Icc 1 (11 * X), (ρ n / n) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) := by
      have : (fun t : ℝ => ‖∑ n ∈ Finset.Icc 1 (11 * X), (ρ n / n) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) =
          fun t => ‖Rho t‖ ^ 2 := by funext t; rw [hRrw t]
      rw [this]; exact hRc
    calc ∫ t in (1 : ℝ)..T, ‖Rho t‖ ^ 2
        = ∫ t in (1 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 (11 * X), (ρ n / n) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
          congr 1; funext t; rw [hRrw t]
      _ ≤ ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 (11 * X), (ρ n / n) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 :=
          intervalIntegral.integral_mono_interval (by linarith) hT le_rfl
            (Filter.Eventually.of_forall fun t => sq_nonneg _) (hc2.intervalIntegrable _ _)
      _ ≤ _ := hmvt _ _ T hT
  -- the coefficients of the error polynomial
  set B3 : ℝ := ∑ n ∈ Finset.Icc X (4 * X), (if om Pn Qn n = 0 then ‖a n‖ ^ 2 else 0) with hB3
  have hX0 : (0 : ℝ) < X := by linarith
  have hρpt : ∀ n ∈ Finset.Icc 1 (11 * X), ‖ρ n / n‖ ^ 2 ≤
      (4 * (if ((X ≤ n ∧ (n : ℝ) < X * Real.exp (1 / H)) ∨ (4 * X < n ∧ (n : ℝ) < 4 * X * Real.exp (1 / H)) ∨
          (X ≤ n ∧ n ≤ 11 * X ∧ ∃ p ∈ Finset.Icc Pn Qn, p.Prime ∧ p * p ∣ n)) then (1 : ℝ) else 0) +
      (if X ≤ n ∧ n ≤ 4 * X ∧ om Pn Qn n = 0 then ‖a n‖ ^ 2 else 0)) / (X : ℝ) ^ 2 := by
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hrb := rho_bound X Pn Qn hX hPn H hH a b c ha hb hc hfac n hn1
    have hnum0 : 0 ≤ 4 * (if ((X ≤ n ∧ (n : ℝ) < X * Real.exp (1 / H)) ∨ (4 * X < n ∧ (n : ℝ) < 4 * X * Real.exp (1 / H)) ∨
          (X ≤ n ∧ n ≤ 11 * X ∧ ∃ p ∈ Finset.Icc Pn Qn, p.Prime ∧ p * p ∣ n)) then (1 : ℝ) else 0) +
        (if X ≤ n ∧ n ≤ 4 * X ∧ om Pn Qn n = 0 then ‖a n‖ ^ 2 else 0) := by
      have h1 : (0 : ℝ) ≤ (if ((X ≤ n ∧ (n : ℝ) < X * Real.exp (1 / H)) ∨ (4 * X < n ∧ (n : ℝ) < 4 * X * Real.exp (1 / H)) ∨
          (X ≤ n ∧ n ≤ 11 * X ∧ ∃ p ∈ Finset.Icc Pn Qn, p.Prime ∧ p * p ∣ n)) then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ (if X ≤ n ∧ n ≤ 4 * X ∧ om Pn Qn n = 0 then ‖a n‖ ^ 2 else 0) := by
        split_ifs <;> positivity
      linarith
    by_cases hz : ρ n = 0
    · rw [hz, zero_div, norm_zero]
      have : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [this]; positivity
    · have hXn : (X : ℝ) ≤ n := by
        by_contra hlt
        push Not at hlt
        apply hz
        simp only [hρ, hα]
        have h1 : ¬ (X ≤ n ∧ n ≤ 4 * X) := fun h => by
          have : (X : ℝ) ≤ n := by exact_mod_cast h.1
          linarith
        rw [if_neg h1, zero_sub, neg_eq_zero]
        by_contra hg
        have := (gam_support X Pn Qn hX hPn H hH0 c b n hg).1
        linarith
      rw [norm_div, Complex.norm_natCast, div_pow]
      have hn0 : (0 : ℝ) < n := by linarith
      have hrb' : ‖ρ n‖ ^ 2 ≤ _ := hrb
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (X : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hX0.le hXn 2
      exact (mul_le_mul_of_nonneg_right hrb' (by positivity)).trans
        (mul_le_mul_of_nonneg_left hsq hnum0)
  have hsumB3 : ∑ n ∈ Finset.Icc 1 (11 * X),
      (if X ≤ n ∧ n ≤ 4 * X ∧ om Pn Qn n = 0 then ‖a n‖ ^ 2 else 0) = B3 := by
    rw [hB3, ← Finset.sum_subset (s₁ := Finset.Icc X (4 * X)) (s₂ := Finset.Icc 1 (11 * X))]
    · apply Finset.sum_congr rfl; intro n hn
      have := Finset.mem_Icc.mp hn
      by_cases h : om Pn Qn n = 0
      · rw [if_pos ⟨this.1, this.2, h⟩, if_pos h]
      · rw [if_neg (fun h' => h h'.2.2), if_neg h]
    · intro n hn; have := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro n _ hn
      rw [if_neg (fun h => hn (Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩))]
  have hcount := count_bad X Pn Qn hX hPn H hH
  have hsum : ∑ n ∈ Finset.Icc 1 (11 * X), ‖ρ n / n‖ ^ 2 ≤
      (4 * (2 * X / H + 1 + 8 * X / H + 22 * X / Pn) + B3) / (X : ℝ) ^ 2 := by
    have hBdsum := hcount
    calc ∑ n ∈ Finset.Icc 1 (11 * X), ‖ρ n / n‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 (11 * X), (4 * (if ((X ≤ n ∧ (n : ℝ) < X * Real.exp (1 / H)) ∨
            (4 * X < n ∧ (n : ℝ) < 4 * X * Real.exp (1 / H)) ∨
            (X ≤ n ∧ n ≤ 11 * X ∧ ∃ p ∈ Finset.Icc Pn Qn, p.Prime ∧ p * p ∣ n)) then (1 : ℝ) else 0) +
          (if X ≤ n ∧ n ≤ 4 * X ∧ om Pn Qn n = 0 then ‖a n‖ ^ 2 else 0)) / (X : ℝ) ^ 2 :=
          Finset.sum_le_sum hρpt
      _ = (4 * (∑ n ∈ Finset.Icc 1 (11 * X),
          (if ((X ≤ n ∧ (n : ℝ) < X * Real.exp (1 / H)) ∨ (4 * X < n ∧ (n : ℝ) < 4 * X * Real.exp (1 / H)) ∨
            (X ≤ n ∧ n ≤ 11 * X ∧ ∃ p ∈ Finset.Icc Pn Qn, p.Prime ∧ p * p ∣ n)) then (1 : ℝ) else 0)) + B3) /
          (X : ℝ) ^ 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hsumB3]
      _ ≤ (4 * (2 * X / H + 1 + 8 * X / H + 22 * X / Pn) + B3) / (X : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith
  have hB30 : 0 ≤ B3 := Finset.sum_nonneg (fun n _ => by split_ifs <;> positivity)
  have hfin : 2 * (C0 * (T + ((11 * X : ℕ) : ℝ)) * ∑ n ∈ Finset.Icc 1 (11 * X), ‖ρ n / n‖ ^ 2) ≤
      22 * C0 * (T / X + 1) * (40 / H + 8 / X + 88 / Pn + B3 / X) := by
    have hT0 : (0 : ℝ) ≤ T := by linarith
    have hP0 : (0 : ℝ) < Pn := by exact_mod_cast hPn
    have hK0 : 0 ≤ (4 * (2 * X / H + 1 + 8 * X / H + 22 * X / Pn) + B3) := by positivity
    have h1 : 2 * (C0 * (T + ((11 * X : ℕ) : ℝ)) * ∑ n ∈ Finset.Icc 1 (11 * X), ‖ρ n / n‖ ^ 2) ≤
        2 * (C0 * (T + ((11 * X : ℕ) : ℝ)) * ((4 * (2 * X / H + 1 + 8 * X / H + 22 * X / Pn) + B3) / (X : ℝ) ^ 2)) := by
      have : 0 ≤ C0 * (T + ((11 * X : ℕ) : ℝ)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsum this]
    have e0 : 2 * (C0 * (T + ((11 * X : ℕ) : ℝ)) * ((4 * (2 * X / H + 1 + 8 * X / H + 22 * X / Pn) + B3) / (X : ℝ) ^ 2)) =
        2 * C0 * ((T + 11 * X) / X) * ((40 / H + 4 / X + 88 / Pn + B3 / X)) := by
      push_cast; field_simp; ring
    have e1 : 2 * ((T + 11 * X) / X) ≤ 22 * (T / X + 1) := by
      have : T / X + 1 = (T + X) / X := by field_simp
      rw [this, mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hX0]; linarith
    have e2 : 40 / H + 4 / X + 88 / Pn + B3 / X ≤ 40 / H + 8 / X + 88 / Pn + B3 / X := by
      have : (4 : ℝ) / X ≤ 8 / X := div_le_div_of_nonneg_right (by norm_num) hX0.le
      linarith
    have hA0 : 0 ≤ 40 / H + 4 / X + 88 / Pn + B3 / X := by positivity
    have e3 : 2 * C0 * ((T + 11 * X) / X) * (40 / H + 4 / X + 88 / Pn + B3 / X) ≤
        22 * C0 * (T / X + 1) * (40 / H + 8 / X + 88 / Pn + B3 / X) := by
      calc 2 * C0 * ((T + 11 * X) / X) * (40 / H + 4 / X + 88 / Pn + B3 / X)
          = C0 * (2 * ((T + 11 * X) / X)) * (40 / H + 4 / X + 88 / Pn + B3 / X) := by ring
        _ ≤ C0 * (22 * (T / X + 1)) * (40 / H + 8 / X + 88 / Pn + B3 / X) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left e1 hC0.le) e2 hA0
          have : 0 ≤ T / X + 1 := by positivity
          positivity
        _ = 22 * C0 * (T / X + 1) * (40 / H + 8 / X + 88 / Pn + B3 / X) := by ring
    linarith [h1, e0, e3]
  refine le_trans hint1 ?_
  refine add_le_add (le_refl _) ?_
  linarith [hRmvt, hfin]

end OMA.L12

namespace OMA.U1

open Finset Real Filter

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

lemma card_dvd_le (M d : ℕ) (hd : 1 ≤ d) :
    (((Finset.Icc 1 M).filter (fun n => d ∣ n)).card : ℝ) ≤ M / d := by
  have h : (Finset.Icc 1 M) = Finset.Ioc 0 M := by ext n; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h, Nat.Ioc_filter_dvd_card_eq_div]
  exact Nat.cast_div_le

lemma card_dvd_ge (M d : ℕ) (hd : 1 ≤ d) :
    (M : ℝ) / d - 1 ≤ (((Finset.Icc 1 M).filter (fun n => d ∣ n)).card : ℝ) := by
  have h : (Finset.Icc 1 M) = Finset.Ioc 0 M := by ext n; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h, Nat.Ioc_filter_dvd_card_eq_div]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have := Nat.lt_div_mul_add (a := M) (show 0 < d by omega)
  have h2 : (M : ℝ) < ((M / d : ℕ) : ℝ) * d + d := by exact_mod_cast this
  rw [sub_le_iff_le_add, div_le_iff₀ hd0]; linarith

/-- second-moment (Turán–Kubilius) bound for integers free of the primes of `S` -/
lemma rough_count (N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hμ : 0 < ∑ p ∈ S, (1 : ℝ) / p) :
    (((Finset.Icc 1 N).filter (fun n => ∀ p ∈ S, ¬ p ∣ n)).card : ℝ) ≤
      (N + 2 * S.card) / ∑ p ∈ S, (1 : ℝ) / p := by
  set μ := ∑ p ∈ S, (1 : ℝ) / p with hμdef
  set ω : ℕ → ℝ := fun n => ((S.filter (fun p => p ∣ n)).card : ℝ) with hω
  have hpt : ∀ n ∈ Finset.Icc 1 N, (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0) ≤ (1 - ω n / μ) ^ 2 := by
    intro n _
    split_ifs with h
    · have : ω n = 0 := by
        simp only [hω, Nat.cast_eq_zero, Finset.card_eq_zero]
        exact Finset.filter_false_of_mem (fun p hp => h p hp)
      rw [this]; norm_num
    · positivity
  have hcount : (((Finset.Icc 1 N).filter (fun n => ∀ p ∈ S, ¬ p ∣ n)).card : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- first moment
  have hsum1 : ∑ n ∈ Finset.Icc 1 N, ω n =
      ∑ p ∈ S, (((Finset.Icc 1 N).filter (fun n => p ∣ n)).card : ℝ) := by
    simp only [hω, Finset.card_filter]
    push_cast
    rw [Finset.sum_comm]
  have h1 : N * μ - S.card ≤ ∑ n ∈ Finset.Icc 1 N, ω n := by
    rw [hsum1, hμdef, Finset.mul_sum]
    have : ∀ p ∈ S, (N : ℝ) * (1 / p) - 1 ≤ (((Finset.Icc 1 N).filter (fun n => p ∣ n)).card : ℝ) := by
      intro p hp
      have := card_dvd_ge N p (hS p hp).one_lt.le
      rw [mul_one_div]; exact this
    have h2 := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    linarith
  -- second moment
  have hsum2 : ∑ n ∈ Finset.Icc 1 N, ω n ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, (((Finset.Icc 1 N).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ) := by
    have e : ∀ n, ω n ^ 2 = ∑ p ∈ S, ∑ q ∈ S, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) := by
      intro n
      simp only [hω, Finset.card_filter]
      push_cast
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      split_ifs <;> simp_all
    simp_rw [e]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.card_filter]; push_cast; rfl
  have h2 : ∑ n ∈ Finset.Icc 1 N, ω n ^ 2 ≤ N * μ ^ 2 + N * μ := by
    rw [hsum2]
    have hpq : ∀ p ∈ S, ∀ q ∈ S, (((Finset.Icc 1 N).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ) ≤
        (N : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) + (if p = q then (N : ℝ) * (1 / (p : ℝ)) else 0) := by
      intro p hp q hq
      by_cases hpq : p = q
      · subst hpq
        rw [if_pos rfl]
        have : (Finset.Icc 1 N).filter (fun n => p ∣ n ∧ p ∣ n) = (Finset.Icc 1 N).filter (fun n => p ∣ n) := by
          ext n; simp
        rw [this]
        have := card_dvd_le N p (hS p hp).one_lt.le
        have h0 : 0 ≤ (N : ℝ) * (1 / p) * (1 / p) := by positivity
        have e : (N : ℝ) * (1 / p) = N / p := mul_one_div _ _
        linarith
      · rw [if_neg hpq, add_zero]
        have hcop : Nat.Coprime p q := (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq
        have : (Finset.Icc 1 N).filter (fun n => p ∣ n ∧ q ∣ n) = (Finset.Icc 1 N).filter (fun n => p * q ∣ n) := by
          ext n; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, hcop.mul_dvd_of_dvd_of_dvd h2 h3⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, (dvd_mul_right p q).trans h2, (dvd_mul_left q p).trans h2⟩
        rw [this]
        have := card_dvd_le N (p * q) (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (hS p hp).ne_zero (hS q hq).ne_zero))
        push_cast at this
        calc _ ≤ (N : ℝ) / (p * q) := this
          _ = N * (1 / p) * (1 / q) := by field_simp
    calc ∑ p ∈ S, ∑ q ∈ S, (((Finset.Icc 1 N).filter (fun n => p ∣ n ∧ q ∣ n)).card : ℝ)
        ≤ ∑ p ∈ S, ∑ q ∈ S, ((N : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) + (if p = q then (N : ℝ) * (1 / (p : ℝ)) else 0)) :=
          Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun q hq => hpq p hp q hq))
      _ = N * μ ^ 2 + N * μ := by
          rw [Finset.sum_congr rfl (fun p _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
          have A : ∑ p ∈ S, ∑ q ∈ S, (N : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) = N * μ ^ 2 := by
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul, ← Finset.mul_sum, hμdef]; ring
          have B : ∑ p ∈ S, ∑ q ∈ S, (if p = q then (N : ℝ) * (1 / (p : ℝ)) else 0) = N * μ := by
            rw [Finset.sum_congr rfl (fun p hp => by rw [Finset.sum_ite_eq, if_pos hp]), hμdef,
              Finset.mul_sum]
          rw [A, B]
  have hexp : ∑ n ∈ Finset.Icc 1 N, (1 - ω n / μ) ^ 2 =
      N - 2 / μ * ∑ n ∈ Finset.Icc 1 N, ω n + 1 / μ ^ 2 * ∑ n ∈ Finset.Icc 1 N, ω n ^ 2 := by
    have : ∀ n, (1 - ω n / μ) ^ 2 = 1 - 2 / μ * ω n + 1 / μ ^ 2 * ω n ^ 2 := by
      intro n; field_simp; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    simp
  rw [hcount]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [hexp, le_div_iff₀ hμ]
  have a1 : 2 / μ * ∑ n ∈ Finset.Icc 1 N, ω n ≥ 2 / μ * (N * μ - S.card) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have a2 : 1 / μ ^ 2 * ∑ n ∈ Finset.Icc 1 N, ω n ^ 2 ≤ 1 / μ ^ 2 * (N * μ ^ 2 + N * μ) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e1 : 2 / μ * (N * μ - S.card) = 2 * N - 2 * S.card / μ := by field_simp
  have e2 : 1 / μ ^ 2 * (N * μ ^ 2 + N * μ) = N + N / μ := by field_simp
  have : ((N : ℝ) - 2 / μ * ∑ n ∈ Finset.Icc 1 N, ω n + 1 / μ ^ 2 * ∑ n ∈ Finset.Icc 1 N, ω n ^ 2) ≤
      (N + 2 * S.card) / μ := by
    rw [e1] at a1; rw [e2] at a2
    have : (N : ℝ) - (2 * N - 2 * S.card / μ) + (N + N / μ) = (N + 2 * S.card) / μ := by field_simp; ring
    linarith
  rw [le_div_iff₀ hμ] at this
  exact this

/-- the asymptotic facts about `P = exp((log x)^{47/48})`, `Q = exp(log x / log log x)`,
`H = (log x)^{1/48}` -/
lemma asymp (δ : ℝ) (hδ : 0 < δ) (K : ℕ) : ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
    40 / (Real.log x ^ ((1 : ℝ) / 48)) ≤ δ ∧ 8 / x ≤ δ ∧
    88 / Real.exp (Real.log x ^ ((47 : ℝ) / 48)) ≤ δ ∧
    Real.exp 10 ≤ Real.exp (Real.log x ^ ((47 : ℝ) / 48)) ∧
    (2 : ℝ) ^ K * Real.log x ^ ((47 : ℝ) / 48) ≤ Real.log x / Real.log (Real.log x) ∧
    Real.exp (Real.log x / Real.log (Real.log x)) ≤ x ∧
    Real.sqrt (Real.log x) < Real.log x ^ ((47 : ℝ) / 48) ∧
    1 ≤ Real.log x ^ ((1 : ℝ) / 48) ∧ 1 ≤ Real.log x / Real.log (Real.log x) ∧
    Real.exp 1 ≤ Real.log x := by
  have hlog := Real.tendsto_log_atTop
  have hH : Tendsto (fun x : ℝ => Real.log x ^ ((1 : ℝ) / 48)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hlog
  have hP : Tendsto (fun x : ℝ => Real.log x ^ ((47 : ℝ) / 48)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hlog
  have hPe : Tendsto (fun x : ℝ => Real.exp (Real.log x ^ ((47 : ℝ) / 48))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hP
  have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 48 by norm_num)).bound
    (show (0 : ℝ) < 1 / 2 ^ K by positivity)
  have hlo' := hlog.eventually hlo
  have e1 := hH.eventually_ge_atTop (40 / δ)
  have e1' := hH.eventually_ge_atTop 1
  have e2 := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).eventually_ge_atTop (8 / δ)
  have e3 := hPe.eventually_ge_atTop (88 / δ)
  have e4 := hPe.eventually_ge_atTop (Real.exp 10)
  have e5 := hlog.eventually_ge_atTop (Real.exp (Real.exp 1))
  have e6 := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).eventually_ge_atTop 1
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (((((((e1.and e1').and e2).and e3).and e4).and e5).and hlo').and e6)
  refine ⟨max X₀ 1, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h1'⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hX₀ x (le_trans (le_max_left _ _) hx)
  have hx1 : 1 ≤ x := h7
  have hL : Real.exp (Real.exp 1) ≤ Real.log x := h5
  have hLe : Real.exp 1 ≤ Real.log x := le_trans (by
    have := Real.add_one_le_exp (Real.exp 1); linarith) hL
  have hL1 : 1 < Real.log x := lt_of_lt_of_le (by have := Real.exp_one_gt_d9; linarith) hLe
  have hL0 : 0 < Real.log x := by linarith
  have hLL : 1 ≤ Real.log (Real.log x) := by
    rw [Real.le_log_iff_exp_le hL0]; exact hLe
  have hLL0 : 0 < Real.log (Real.log x) := by linarith
  have hLLle : Real.log (Real.log x) ≤ Real.log x := by
    have := Real.log_le_sub_one_of_pos hL0; linarith
  refine ⟨?_, ?_, ?_, h4, ?_, ?_, ?_, h1', ?_, hLe⟩
  · rw [div_le_iff₀ (by linarith)]; rw [div_le_iff₀ hδ] at h1; linarith
  · have h2' : 8 / δ ≤ x := h2
    rw [div_le_iff₀ (by linarith)]; rw [div_le_iff₀ hδ] at h2'; linarith
  · rw [div_le_iff₀ (Real.exp_pos _)]; rw [div_le_iff₀ hδ] at h3; linarith
  · -- the ratio `log Q / log P`
    rw [le_div_iff₀ hLL0]
    have hb : Real.log (Real.log x) ≤ 1 / 2 ^ K * Real.log x ^ ((1 : ℝ) / 48) := by
      have := h6
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hLL0, abs_of_pos (by positivity)] at this
      exact this
    have hsplit : Real.log x ^ ((47 : ℝ) / 48) * Real.log x ^ ((1 : ℝ) / 48) = Real.log x := by
      rw [← Real.rpow_add hL0]; norm_num
    have hpos : 0 ≤ (2 : ℝ) ^ K * Real.log x ^ ((47 : ℝ) / 48) := by positivity
    calc (2 : ℝ) ^ K * Real.log x ^ ((47 : ℝ) / 48) * Real.log (Real.log x)
        ≤ (2 : ℝ) ^ K * Real.log x ^ ((47 : ℝ) / 48) * (1 / 2 ^ K * Real.log x ^ ((1 : ℝ) / 48)) :=
          mul_le_mul_of_nonneg_left hb hpos
      _ = Real.log x ^ ((47 : ℝ) / 48) * Real.log x ^ ((1 : ℝ) / 48) := by field_simp
      _ = Real.log x := hsplit
  · rw [← Real.exp_log (by linarith : (0:ℝ) < x)]
    apply Real.exp_le_exp.mpr
    rw [Real.exp_log (by linarith), div_le_iff₀ hLL0]; nlinarith
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt hL1 (by norm_num)
  · rw [le_div_iff₀ hLL0]; linarith

lemma omega_eq (P Q : ℝ) (hQ : 0 ≤ Q) (m : ℕ) (hm : m ≠ 0) :
    (m.primeFactors.filter (fun q : ℕ => P ≤ q ∧ (q : ℝ) ≤ Q)).card = L12.om ⌈P⌉₊ ⌊Q⌋₊ m := by
  unfold L12.om
  congr 1
  ext q
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hq, hqm, _⟩, h1, h2⟩
    exact ⟨⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩, hq, hqm⟩
  · rintro ⟨⟨h1, h2⟩, hq, hqm⟩
    exact ⟨⟨hq, hqm, hm⟩, Nat.ceil_le.mp h1, (Nat.le_floor_iff hQ).mp h2⟩

set_option maxHeartbeats 4000000 in
theorem U1_holds :
  ∃ C : ℝ, 0 < C ∧
  ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n, Nat.Coprime m n → f (m * n) = f m * f n) → (∀ n, ‖f n‖ ≤ 1) →
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ᶠ Y : ℕ in atTop,
    let I : List (ℕ × ℕ) := ((List.range' 1 Y).map fun j : ℕ =>
      (⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊, ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊)).filter
        (fun pr => 2 * log pr.2 ^ 2 ≤ log Y)
    ∀ X : ℕ, sqrt Y ≤ X → X ≤ Y →
    let P := exp (log X ^ ((47 : ℝ) / 48))
    let Q := exp (log X / log (log X))
    let H := log X ^ ((1 : ℝ) / 48)
    let a : ℕ → ℂ := fun m => if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m) then f m else 0
    ∀ T : ℝ, 1 ≤ T → T ≤ X → ∀ W : Set ℝ, MeasurableSet W →
      ∫ t in (1 : ℝ)..T, W.indicator (fun t : ℝ =>
        ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t ≤
      ε + C * H * log Q * ∑ v ∈ Finset.Icc ⌊H * log P⌋₊ ⌊H * log Q⌋₊,
        ∫ t in (1 : ℝ)..T, W.indicator (fun t : ℝ =>
          ‖(∑ p ∈ (Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ exp (v / H) ≤ p ∧
              (p : ℝ) < exp ((v + 1) / H)), f p * (p : ℂ) ^ (-(1 + t * Complex.I))) *
            ∑ m ∈ Finset.Icc ⌈X * exp (-(v / H))⌉₊ ⌊4 * X * exp (-(v / H))⌋₊,
              a m / ((m.primeFactors.filter (fun q : ℕ => P ≤ q ∧ (q : ℝ) ≤ Q)).card + 1) *
                (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t := by
  refine ⟨4, by norm_num, ?_⟩
  intro f hf1 hfm hfb ε hε
  set δ : ℝ := ε / 123200 with hδ
  have hδ0 : 0 < δ := by positivity
  set K : ℕ := ⌈12 / δ⌉₊ + 2 with hK
  obtain ⟨X₀, hX₀1, hX₀⟩ := asymp δ hδ0 K
  refine ⟨0, fun L _ => ?_⟩
  filter_upwards [eventually_ge_atTop ⌈X₀ ^ 2⌉₊] with Y hY
  intro I X hX1 hX2 P Q H a T hT1 hT2 W hW
  have hYr : X₀ ^ 2 ≤ (Y : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hY)
  have hXX₀ : X₀ ≤ X := by
    have : Real.sqrt (X₀ ^ 2) ≤ Real.sqrt Y := Real.sqrt_le_sqrt hYr
    rw [Real.sqrt_sq (by linarith)] at this; linarith
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hX₀ X hXX₀
  have hXr1 : (1 : ℝ) ≤ X := le_trans hX₀1 hXX₀
  have hX1' : 1 ≤ X := by exact_mod_cast hXr1
  have hP0 : 0 < P := Real.exp_pos _
  have hQ0 : 0 < Q := Real.exp_pos _
  have hPn1 : 1 ≤ ⌈P⌉₊ := by rw [Nat.one_le_ceil_iff]; exact hP0
  have hH1 : 1 ≤ H := a8
  have hlogP : Real.log P = Real.log X ^ ((47 : ℝ) / 48) := Real.log_exp _
  have hlogQ : Real.log Q = Real.log X / Real.log (Real.log X) := Real.log_exp _
  have hP10 : Real.exp 10 ≤ P := a4
  have hQX : Q ≤ X := a6
  have hlogX0 : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) a10
  -- the sieving intervals lie below `P`
  have hY1 : (1 : ℝ) ≤ Y := by
    have : (1 : ℝ) ≤ X₀ ^ 2 := by nlinarith
    linarith
  have hYX : Real.log (Y : ℝ) ≤ 2 * Real.log X := by
    have h1 : (Y : ℝ) ≤ (X : ℝ) ^ 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ Y by linarith)
      nlinarith [Real.sqrt_nonneg (Y : ℝ)]
    have := Real.log_le_log (by linarith) h1
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hIP : ∀ pr ∈ I, (pr.2 : ℝ) < P := by
    intro pr hpr
    have hc : 2 * Real.log (pr.2 : ℝ) ^ 2 ≤ Real.log Y := of_decide_eq_true (List.mem_filter.mp hpr).2
    rcases Nat.eq_zero_or_pos pr.2 with h0 | h0
    · rw [h0]; push_cast; exact hP0
    · have hpr1 : (1 : ℝ) ≤ pr.2 := by exact_mod_cast h0
      have hl0 : 0 ≤ Real.log (pr.2 : ℝ) := Real.log_nonneg hpr1
      have hsq : Real.log (pr.2 : ℝ) ^ 2 ≤ Real.log X := by linarith
      have hle : Real.log (pr.2 : ℝ) ≤ Real.sqrt (Real.log X) := Real.le_sqrt_of_sq_le hsq
      have hlt : Real.log (pr.2 : ℝ) < Real.log P := by rw [hlogP]; linarith
      exact (Real.log_lt_log_iff (by linarith) hP0).mp hlt
  have ha : ∀ n, ‖a n‖ ≤ 1 := by
    intro n; simp only [a]; split_ifs
    · exact hfb n
    · simp
  have hfac : ∀ m p, p.Prime → p ∈ Finset.Icc ⌈P⌉₊ ⌊Q⌋₊ → ¬ p ∣ m → a (m * p) = a m * f p := by
    intro m p hp hpI hpm
    have hpP : P ≤ p := Nat.ceil_le.mp (Finset.mem_Icc.mp hpI).1
    have hiff : (∀ pr ∈ I, ∃ q ∈ Finset.Icc pr.1 pr.2, q.Prime ∧ q ∣ m * p) ↔
        (∀ pr ∈ I, ∃ q ∈ Finset.Icc pr.1 pr.2, q.Prime ∧ q ∣ m) := by
      constructor
      · intro hS pr hpr
        obtain ⟨q, hq, hqp, hqd⟩ := hS pr hpr
        refine ⟨q, hq, hqp, ?_⟩
        have hqlt : (q : ℝ) < p := by
          have : (q : ℝ) ≤ pr.2 := by exact_mod_cast (Finset.mem_Icc.mp hq).2
          linarith [hIP pr hpr]
        have hqne : q ≠ p := by intro h; rw [h] at hqlt; linarith
        rcases (Nat.Prime.dvd_mul hqp).mp hqd with h | h
        · exact h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hp).mp h) hqne
      · intro hT pr hpr
        obtain ⟨q, hq, hqp, hqd⟩ := hT pr hpr
        exact ⟨q, hq, hqp, hqd.mul_right p⟩
    simp only [a]
    by_cases hT : ∀ pr ∈ I, ∃ q ∈ Finset.Icc pr.1 pr.2, q.Prime ∧ q ∣ m
    · rw [if_pos (hiff.mpr hT), if_pos hT]
      exact hfm m p (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm))
    · rw [if_neg (fun h => hT (hiff.mp h)), if_neg hT, zero_mul]
  have hL := L12.lemma12 560 (by norm_num) OMA.DirichletMVT.mean_value_sharp X ⌈P⌉₊ ⌊Q⌋₊ hX1' hPn1
    H hH1 a a f ha ha hfb hfac T hT1 W hW
  refine le_trans hL ?_
  set IU : ℕ → ℝ := fun v => ∫ t in (1 : ℝ)..T, W.indicator (fun t : ℝ =>
          ‖(∑ p ∈ (Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ exp (v / H) ≤ p ∧
              (p : ℝ) < exp ((v + 1) / H)), f p * (p : ℂ) ^ (-(1 + t * Complex.I))) *
            ∑ m ∈ Finset.Icc ⌈X * exp (-(v / H))⌉₊ ⌊4 * X * exp (-(v / H))⌋₊,
              a m / ((m.primeFactors.filter (fun q : ℕ => P ≤ q ∧ (q : ℝ) ≤ Q)).card + 1) *
                (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t with hIU
  have hsumeq : ∑ v ∈ Finset.Icc ⌊H * Real.log (⌈P⌉₊ : ℝ)⌋₊ ⌊H * Real.log (⌊Q⌋₊ : ℝ)⌋₊,
      ∫ t in (1 : ℝ)..T, W.indicator (fun t : ℝ =>
            ‖(∑ p ∈ (Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp (v / H) ≤ p ∧
                (p : ℝ) < Real.exp ((v + 1) / H)), f p * (p : ℂ) ^ (-(1 + t * Complex.I))) *
              ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊,
                a m / ((L12.om ⌈P⌉₊ ⌊Q⌋₊ m : ℂ) + 1) * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t =
      ∑ v ∈ Finset.Icc ⌊H * Real.log (⌈P⌉₊ : ℝ)⌋₊ ⌊H * Real.log (⌊Q⌋₊ : ℝ)⌋₊, IU v := by
    apply Finset.sum_congr rfl; intro v _
    simp only [hIU]
    congr 1; funext t; congr 1; funext t; congr 3
    apply Finset.sum_congr rfl; intro m hm
    have hm1 : 1 ≤ m := le_trans (by rw [Nat.one_le_ceil_iff]; positivity) (Finset.mem_Icc.mp hm).1
    rw [omega_eq P Q hQ0.le m (by omega)]
  rw [hsumeq]
  have hIU0 : ∀ v, 0 ≤ IU v := fun v =>
    intervalIntegral.integral_nonneg hT1 (fun t _ => Set.indicator_nonneg (fun t _ => sq_nonneg _) t)
  have hlogQ1 : 1 ≤ Real.log Q := by rw [hlogQ]; exact a9
  have hHQ : 1 ≤ H * Real.log Q := by nlinarith
  have hQfl : (1 : ℝ) ≤ (⌊Q⌋₊ : ℝ) := by
    have : (1 : ℝ) ≤ Q := by
      rw [← Real.exp_zero]; apply Real.exp_le_exp.mpr; rw [← hlogQ]; linarith
    exact_mod_cast Nat.le_floor (by exact_mod_cast this)
  have hsub : Finset.Icc ⌊H * Real.log (⌈P⌉₊ : ℝ)⌋₊ ⌊H * Real.log (⌊Q⌋₊ : ℝ)⌋₊ ⊆
      Finset.Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊ := by
    apply Finset.Icc_subset_Icc
    · apply Nat.floor_le_floor
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hP0 (Nat.le_ceil P)) (by linarith)
    · apply Nat.floor_le_floor
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (Nat.floor_le hQ0.le)) (by linarith)
  have hS1 : ∑ v ∈ Finset.Icc ⌊H * Real.log (⌈P⌉₊ : ℝ)⌋₊ ⌊H * Real.log (⌊Q⌋₊ : ℝ)⌋₊, IU v ≤
      ∑ v ∈ Finset.Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊, IU v :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hIU0 v)
  have hcard : ((Finset.Icc ⌊H * Real.log (⌈P⌉₊ : ℝ)⌋₊ ⌊H * Real.log (⌊Q⌋₊ : ℝ)⌋₊).card : ℝ) ≤
      2 * (H * Real.log Q) := by
    rw [Nat.card_Icc]
    have h0 : 0 ≤ H * Real.log (⌊Q⌋₊ : ℝ) := mul_nonneg (by linarith) (Real.log_nonneg hQfl)
    have h1 : H * Real.log (⌊Q⌋₊ : ℝ) ≤ H * Real.log Q :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (Nat.floor_le hQ0.le)) (by linarith)
    have := Nat.sub_le (⌊H * Real.log (⌊Q⌋₊ : ℝ)⌋₊ + 1) ⌊H * Real.log (⌈P⌉₊ : ℝ)⌋₊
    have h3 : ((⌊H * Real.log (⌊Q⌋₊ : ℝ)⌋₊ + 1 - ⌊H * Real.log (⌈P⌉₊ : ℝ)⌋₊ : ℕ) : ℝ) ≤
        (⌊H * Real.log (⌊Q⌋₊ : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast this
    linarith [Nat.floor_le h0]
  -- the coprime term
  set S := (Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter Nat.Prime with hSdef
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hlogP10 : 10 ≤ Real.log P := by rw [← Real.log_exp 10]; exact Real.log_le_log (Real.exp_pos _) hP10
  have hPK : P ^ (2 ^ K) ≤ Q := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; exact a5
  have hPle : P ≤ P ^ (2 ^ K) := by
    have : 1 ≤ P := le_trans (Real.one_le_exp (by norm_num)) hP10
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ (2 ^ K) := pow_le_pow_right₀ this Nat.one_le_two_pow
  have hμ : (K : ℝ) / 2 - 1 ≤ ∑ p ∈ S, (1 : ℝ) / p := by
    have hch := chain P hP10 K
    have hsub2 : Nat.primesLE ⌊P⌋₊ ⊆ Nat.primesLE ⌊P ^ (2 ^ K)⌋₊ := primesLE_mono (Nat.floor_le_floor hPle)
    have hdiff : Tp ⌊P ^ (2 ^ K)⌋₊ - Tp ⌊P⌋₊ =
        ∑ p ∈ Nat.primesLE ⌊P ^ (2 ^ K)⌋₊ \ Nat.primesLE ⌊P⌋₊, (1 : ℝ) / p := by
      unfold Tp; rw [Finset.sum_sdiff_eq_sub hsub2]
    have hsubS : Nat.primesLE ⌊P ^ (2 ^ K)⌋₊ \ Nat.primesLE ⌊P⌋₊ ⊆ S := by
      intro p hp
      rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
      rw [hSdef, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, hp.1.1.trans (Nat.floor_le_floor hPK)⟩, hp.1.2⟩
      apply Nat.ceil_le.mpr
      by_contra hc; push Not at hc
      exact hp.2 ⟨Nat.le_floor hc.le, hp.1.2⟩
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsubS (f := fun p : ℕ => (1 : ℝ) / p)
      (fun _ _ _ => by positivity)
    have h4 : 10 / Real.log P * (1 - (1 / 2 : ℝ) ^ K) ≤ 1 := by
      have : (1 / 2 : ℝ) ^ K ≥ 0 := by positivity
      have h5 : 10 / Real.log P ≤ 1 := by rw [div_le_one (by linarith)]; exact hlogP10
      have h6 : (0 : ℝ) ≤ 10 / Real.log P := by positivity
      nlinarith
    linarith
  have hKδ : 6 / δ ≤ (K : ℝ) / 2 - 1 := by
    have : (12 : ℝ) / δ ≤ ⌈12 / δ⌉₊ := Nat.le_ceil _
    rw [hK]; push_cast
    have e : (6 : ℝ) / δ = 12 / δ / 2 := by ring
    linarith
  have hμpos : 0 < ∑ p ∈ S, (1 : ℝ) / p := by
    have : 0 < 6 / δ := by positivity
    linarith
  have hScard : (S.card : ℝ) ≤ X := by
    have h1 : S.card ≤ (Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at h1
    have h2 : (⌊Q⌋₊ : ℝ) ≤ X := (Nat.floor_le hQ0.le).trans hQX
    have h3 : ((⌊Q⌋₊ + 1 - ⌈P⌉₊ : ℕ) : ℝ) ≤ ⌊Q⌋₊ := by
      have : ⌊Q⌋₊ + 1 - ⌈P⌉₊ ≤ ⌊Q⌋₊ := by omega
      exact_mod_cast this
    have : (S.card : ℝ) ≤ ((⌊Q⌋₊ + 1 - ⌈P⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hB3 : ∑ n ∈ Finset.Icc X (4 * X), (if L12.om ⌈P⌉₊ ⌊Q⌋₊ n = 0 then ‖a n‖ ^ 2 else 0) ≤
      6 * X / ∑ p ∈ S, (1 : ℝ) / p := by
    have hrc := rough_count (4 * X) S hSprime hμpos
    have hpt : ∀ n ∈ Finset.Icc 1 (4 * X), (if n ∈ Finset.Icc X (4 * X) then
        (if L12.om ⌈P⌉₊ ⌊Q⌋₊ n = 0 then ‖a n‖ ^ 2 else 0) else 0) ≤
        (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0) := by
      intro n _
      split_ifs with h1 h2 h3
      · have := ha n; nlinarith [norm_nonneg (a n)]
      · exfalso; apply h3
        intro p hp hpn
        have : p ∈ (Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter (fun q => q.Prime ∧ q ∣ n) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, hpn⟩
        have := Finset.card_pos.mpr ⟨p, this⟩
        unfold L12.om at h2; omega
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    have e1 : ∑ n ∈ Finset.Icc X (4 * X), (if L12.om ⌈P⌉₊ ⌊Q⌋₊ n = 0 then ‖a n‖ ^ 2 else 0) =
        ∑ n ∈ Finset.Icc 1 (4 * X), (if n ∈ Finset.Icc X (4 * X) then
          (if L12.om ⌈P⌉₊ ⌊Q⌋₊ n = 0 then ‖a n‖ ^ 2 else 0) else 0) := by
      rw [← Finset.sum_subset (s₁ := Finset.Icc X (4 * X)) (s₂ := Finset.Icc 1 (4 * X))]
      · apply Finset.sum_congr rfl; intro n hn; rw [if_pos hn]
      · intro n hn; have := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      · intro n _ hn; rw [if_neg hn]
    have e2 : (((Finset.Icc 1 (4 * X)).filter (fun n => ∀ p ∈ S, ¬ p ∣ n)).card : ℝ) =
        ∑ n ∈ Finset.Icc 1 (4 * X), (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [e1]
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← e2]
    refine hrc.trans ?_
    apply div_le_div_of_nonneg_right _ hμpos.le
    push_cast; linarith
  have hmain : 2 * ((Finset.Icc ⌊H * Real.log (⌈P⌉₊ : ℝ)⌋₊ ⌊H * Real.log (⌊Q⌋₊ : ℝ)⌋₊).card : ℝ) *
      ∑ v ∈ Finset.Icc ⌊H * Real.log (⌈P⌉₊ : ℝ)⌋₊ ⌊H * Real.log (⌊Q⌋₊ : ℝ)⌋₊, IU v ≤
      4 * H * Real.log Q * ∑ v ∈ Finset.Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊, IU v := by
    have h0 : 0 ≤ ∑ v ∈ Finset.Icc ⌊H * Real.log (⌈P⌉₊ : ℝ)⌋₊ ⌊H * Real.log (⌊Q⌋₊ : ℝ)⌋₊, IU v :=
      Finset.sum_nonneg (fun v _ => hIU0 v)
    have := mul_le_mul (show 2 * ((Finset.Icc ⌊H * Real.log (⌈P⌉₊ : ℝ)⌋₊ ⌊H * Real.log (⌊Q⌋₊ : ℝ)⌋₊).card : ℝ) ≤
      2 * (2 * (H * Real.log Q)) by linarith) hS1 h0 (by positivity)
    linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hB3' : (∑ n ∈ Finset.Icc X (4 * X), (if L12.om ⌈P⌉₊ ⌊Q⌋₊ n = 0 then ‖a n‖ ^ 2 else 0)) / X ≤ δ := by
    rw [div_le_iff₀ hXpos]
    refine hB3.trans ?_
    rw [div_le_iff₀ hμpos]
    have hμ6 : 6 / δ ≤ ∑ p ∈ S, (1 : ℝ) / p := hKδ.trans hμ
    have h6 : 6 ≤ δ * ∑ p ∈ S, (1 : ℝ) / p := by
      have := mul_le_mul_of_nonneg_left hμ6 hδ0.le
      rwa [mul_div_cancel₀ _ hδ0.ne'] at this
    nlinarith
  have hPc : 88 / (⌈P⌉₊ : ℝ) ≤ δ := le_trans (div_le_div_of_nonneg_left (by norm_num) hP0 (Nat.le_ceil P)) a3
  have hTX : T / X + 1 ≤ 2 := by
    have : T / X ≤ 1 := by rw [div_le_one hXpos]; exact hT2
    linarith
  have hH40 : 40 / H ≤ δ := a1
  have h8 : 8 / (X : ℝ) ≤ δ := a2
  have herr : 22 * 560 * (T / X + 1) * (40 / H + 8 / X + 88 / (⌈P⌉₊ : ℝ) +
      (∑ n ∈ Finset.Icc X (4 * X), (if L12.om ⌈P⌉₊ ⌊Q⌋₊ n = 0 then ‖a n‖ ^ 2 else 0)) / X) ≤ ε := by
    have hA : 40 / H + 8 / X + 88 / (⌈P⌉₊ : ℝ) +
        (∑ n ∈ Finset.Icc X (4 * X), (if L12.om ⌈P⌉₊ ⌊Q⌋₊ n = 0 then ‖a n‖ ^ 2 else 0)) / X ≤ 4 * δ := by
      linarith
    have hA0 : 0 ≤ 40 / H + 8 / X + 88 / (⌈P⌉₊ : ℝ) +
        (∑ n ∈ Finset.Icc X (4 * X), (if L12.om ⌈P⌉₊ ⌊Q⌋₊ n = 0 then ‖a n‖ ^ 2 else 0)) / X := by
      have : 0 ≤ ∑ n ∈ Finset.Icc X (4 * X), (if L12.om ⌈P⌉₊ ⌊Q⌋₊ n = 0 then ‖a n‖ ^ 2 else 0) :=
        Finset.sum_nonneg (fun n _ => by split_ifs <;> positivity)
      have : (0 : ℝ) ≤ 40 / H := by positivity
      positivity
    have hT0 : 0 ≤ T / X + 1 := by have : (0:ℝ) ≤ T := by linarith
                                   positivity
    calc 22 * 560 * (T / X + 1) * (40 / H + 8 / X + 88 / (⌈P⌉₊ : ℝ) +
          (∑ n ∈ Finset.Icc X (4 * X), (if L12.om ⌈P⌉₊ ⌊Q⌋₊ n = 0 then ‖a n‖ ^ 2 else 0)) / X)
        ≤ 22 * 560 * 2 * (4 * δ) := by
          rw [mul_assoc (22 * 560 : ℝ), mul_assoc (22 * 560 : ℝ)]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul hTX hA hA0 (by norm_num)
      _ ≤ ε := by rw [hδ]; linarith
  linarith [hmain, herr]

end OMA.U1

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := OMA.U1.U1_holds
