import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @chunter18

/-!
# Levels `j ≥ 2` of the `𝒯`-part of Matomäki–Radziwiłł's Proposition 1 (§8.2)

* `OMA.DirichletMVT`: the mean value theorem `∫_{-T}^{T} |∑_{n ≤ N} b_n n^{-it}|² ≤ 560 (T + N) ∑ |b_n|²`.
* `OMA.L12`: Lemma 12 of the paper (Ramaré-type decomposition) in general form (as in the proof of
  `H1` of this reduction).
* `OMA.T2`:
  - a Shiu-free **Lemma 13**: for a set `B` of primes `≥ 100` in `[λ, U]`,
    `∫_1^T |(∑_{p ∈ B} c_p p^{-1-it})^ℓ ∑_{m ∈ M} β_m m^{-1-it}|² ≤ 560 (T + U^ℓ m₂) ℓ!² ∏_{q ∈ B}(1 + 5/q) U^ℓ m₂ / (λ^ℓ m₁)²`
    (for `M ⊆ [m₁, m₂]`, bounded `c, β`). The coefficients of `Q^ℓ` are at most `ℓ!` and supported on
    `B`-composed `d ∈ [λ^ℓ, U^ℓ]`; the coefficient of `n` in `Q^ℓ R` is then at most `ℓ! g_B(n)` with
    `g_B(n) = ∏_{q ∈ B} (v_q(n) + 1)`, and `∑_{n ≤ N} g_B(n)² ≤ N ∏_{q ∈ B} (1 + 5/q)` by induction on `B`.
  - amplification: on `{c_j ∧ ¬c_{j-1}}`, `|Q_{v,H_j}| ≤ e^{-α_j v/H_j}` and some
    `|Q_{r,H_{j-1}}| > e^{-α_{j-1} r/H_{j-1}}`, so
    `|Q_v R_v|² ≤ ∑_r e^{-2α_j v/H_j + 2ℓ α_{j-1} r/H_{j-1}} |Q_r^ℓ R_v|²` with `ℓ = ⌈(v/H_j)/(r/H_{j-1})⌉`.
  - the parameter arithmetic: `α_j - α_{j-1} = 1/(40 j (j-1))`, `ℓ ≤ 112 j⁶ L³`, and
    `(j-1)^{4(j-1)} L^{2j-3} ≥ j³ L/8`, so the total is `≤ ε/(4j²) (T/X + 1)`; the Lemma 12 errors
    are `≪ (T/X + 1)(1/(j² L) + 1/X)` and `j² ≤ log Y ≪ √Y ≤ X`.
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

namespace OMA.T2

open Finset Real

/-- `g_B(n) = ∏_{q ∈ B} (v_q(n) + 1)`: the number of divisors of `n` composed of primes of `B` -/
noncomputable def gB (B : Finset ℕ) (n : ℕ) : ℝ := ∏ q ∈ B, ((n.factorization q : ℝ) + 1)

lemma gB_nonneg (B : Finset ℕ) (n : ℕ) : 0 ≤ gB B n := Finset.prod_nonneg (fun _ _ => by positivity)

lemma geom_bound (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 100) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ 2 * x ^ k ≤ 1 + 5 * x := by
  have h4 : ∀ k : ℕ, ((k : ℝ) + 1) ^ 2 ≤ 4 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; norm_num
      · have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
        push_cast
        calc ((n : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith
          _ ≤ 4 * 4 ^ n := by linarith
          _ = 4 ^ (n + 1) := by ring
  have hy : 4 * x < 1 := by linarith
  calc ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ 2 * x ^ k ≤ ∑ k ∈ Finset.range K, (4 * x) ^ k := by
        apply Finset.sum_le_sum; intro k _
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (h4 k) (by positivity)
    _ ≤ 1 / (1 - 4 * x) := by
        rw [geom_sum_eq (by linarith) K]
        have hpos : 0 ≤ (4 * x) ^ K := by positivity
        rw [show ((4 * x) ^ K - 1) / (4 * x - 1) = (1 - (4 * x) ^ K) / (1 - 4 * x) by
          have : (4 * x - 1) ≠ 0 := by linarith
          have : (1 - 4 * x) ≠ 0 := by linarith
          field_simp; ring]
        apply div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ ≤ 1 + 5 * x := by
        rw [div_le_iff₀ (by linarith)]; nlinarith

lemma gB_insert (B : Finset ℕ) (p : ℕ) (hp : p ∉ B) (n : ℕ) :
    gB (insert p B) n = ((n.factorization p : ℝ) + 1) * gB B n := by
  unfold gB; rw [Finset.prod_insert hp]

lemma gB_pow_mul (B : Finset ℕ) (p : ℕ) (hpp : p.Prime) (hp : p ∉ B) (k m : ℕ) (hm : m ≠ 0) :
    gB B (p ^ k * m) = gB B m := by
  unfold gB
  apply Finset.prod_congr rfl; intro q hq
  have hqp : q ≠ p := fun h => hp (h ▸ hq)
  rw [Nat.factorization_mul (pow_ne_zero k hpp.ne_zero) hm, Finsupp.add_apply,
    hpp.factorization_pow, Finsupp.single_apply, if_neg (Ne.symm hqp), zero_add]

/-- **the second moment of `g_B`** (a Shiu-free special case) -/
lemma gmoment (B : Finset ℕ) (hB : ∀ q ∈ B, q.Prime ∧ 100 ≤ q) :
    ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, gB B n ^ 2 ≤ N * ∏ q ∈ B, (1 + 5 / (q : ℝ)) := by
  induction B using Finset.induction_on with
  | empty =>
    intro N
    simp [gB]
  | insert p B hpB ih =>
    intro N
    have hp := hB p (Finset.mem_insert_self p B)
    have ih' := ih (fun q hq => hB q (Finset.mem_insert_of_mem hq))
    have hG0 : 0 ≤ ∏ q ∈ B, (1 + 5 / (q : ℝ)) := Finset.prod_nonneg (fun q _ => by positivity)
    rw [Finset.prod_insert hpB]
    simp_rw [gB_insert B p hpB]
    -- split by the exponent of `p`
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n.factorization p) (t := Finset.range (N + 1))
      (fun n hn => by
        have := (Finset.mem_Icc.mp hn)
        rw [Finset.mem_range]
        have : n.factorization p < n := Nat.factorization_lt p (by omega)
        omega)]
    have hfib : ∀ k ∈ Finset.range (N + 1),
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.factorization p = k),
          (((n.factorization p : ℝ) + 1) * gB B n) ^ 2 ≤
        ((k : ℝ) + 1) ^ 2 * ((N : ℝ) / p ^ k * ∏ q ∈ B, (1 + 5 / (q : ℝ))) := by
      intro k _
      have hpk : 0 < p ^ k := pow_pos hp.1.pos k
      have e1 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.factorization p = k),
          (((n.factorization p : ℝ) + 1) * gB B n) ^ 2 =
          ((k : ℝ) + 1) ^ 2 * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.factorization p = k), gB B n ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n hn
        rw [(Finset.mem_filter.mp hn).2]; ring
      rw [e1]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      -- inject the fibre into `[1, N / p^k]`
      have hinj : Set.InjOn (fun n => n / p ^ k) ((Finset.Icc 1 N).filter (fun n => n.factorization p = k) : Set ℕ) := by
        intro n₁ h₁ n₂ h₂ he
        simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq] at h₁ h₂
        have d1 : p ^ k ∣ n₁ := by rw [← h₁.2]; exact Nat.ordProj_dvd n₁ p
        have d2 : p ^ k ∣ n₂ := by rw [← h₂.2]; exact Nat.ordProj_dvd n₂ p
        simp only at he
        rw [← Nat.div_mul_cancel d1, ← Nat.div_mul_cancel d2, he]
      have hval : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => n.factorization p = k),
          gB B n = gB B (n / p ^ k) := by
        intro n hn
        have h := Finset.mem_filter.mp hn
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp h.1).1; omega
        have d1 : p ^ k ∣ n := by rw [← h.2]; exact Nat.ordProj_dvd n p
        have hm0 : n / p ^ k ≠ 0 := by
          intro h0; rw [Nat.div_eq_zero_iff_lt hpk] at h0; exact absurd (Nat.le_of_dvd (by omega) d1) (by omega)
        conv_lhs => rw [← Nat.mul_div_cancel' d1]
        exact gB_pow_mul B p hp.1 hpB k (n / p ^ k) hm0
      have hsub : ((Finset.Icc 1 N).filter (fun n => n.factorization p = k)).image (fun n => n / p ^ k) ⊆
          Finset.Icc 1 (N / p ^ k) := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        have h := Finset.mem_filter.mp hn
        have h1 := Finset.mem_Icc.mp h.1
        have d1 : p ^ k ∣ n := by rw [← h.2]; exact Nat.ordProj_dvd n p
        rw [Finset.mem_Icc]
        constructor
        · rw [Nat.one_le_div_iff hpk]; exact Nat.le_of_dvd (by omega) d1
        · exact Nat.div_le_div_right h1.2
      calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.factorization p = k), gB B n ^ 2
          = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.factorization p = k), gB B (n / p ^ k) ^ 2 :=
            Finset.sum_congr rfl (fun n hn => by rw [hval n hn])
        _ = ∑ m ∈ ((Finset.Icc 1 N).filter (fun n => n.factorization p = k)).image (fun n => n / p ^ k),
              gB B m ^ 2 := (Finset.sum_image (f := fun m => gB B m ^ 2) hinj).symm
        _ ≤ ∑ m ∈ Finset.Icc 1 (N / p ^ k), gB B m ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
        _ ≤ ((N / p ^ k : ℕ) : ℝ) * ∏ q ∈ B, (1 + 5 / (q : ℝ)) := ih' (N / p ^ k)
        _ ≤ (N : ℝ) / p ^ k * ∏ q ∈ B, (1 + 5 / (q : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ hG0
            have := Nat.cast_div_le (m := N) (n := p ^ k) (α := ℝ)
            push_cast at this; exact this
    refine (Finset.sum_le_sum hfib).trans ?_
    have e2 : ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 2 * ((N : ℝ) / p ^ k * ∏ q ∈ B, (1 + 5 / (q : ℝ))) =
        N * (∏ q ∈ B, (1 + 5 / (q : ℝ))) * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 2 * (1 / (p : ℝ)) ^ k := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [one_div_pow]; field_simp
    rw [e2]
    have hp100 : (100 : ℝ) ≤ p := by exact_mod_cast hp.2
    have hgb := geom_bound (1 / (p : ℝ)) (by positivity) (by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith) (N + 1)
    have hNG : 0 ≤ (N : ℝ) * ∏ q ∈ B, (1 + 5 / (q : ℝ)) := by positivity
    calc (N : ℝ) * (∏ q ∈ B, (1 + 5 / (q : ℝ))) *
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 2 * (1 / (p : ℝ)) ^ k
        ≤ (N : ℝ) * (∏ q ∈ B, (1 + 5 / (q : ℝ))) * (1 + 5 * (1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hgb hNG
      _ = N * ((1 + 5 / (p : ℝ)) * ∏ q ∈ B, (1 + 5 / (q : ℝ))) := by ring

/-- the coefficients of `(∑_{p ∈ B} c_p p^{-s})^ℓ` -/
noncomputable def ec (B : Finset ℕ) (c : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, d => if d = 1 then 1 else 0
  | ℓ + 1, d => ∑ p ∈ B, (if p ∣ d then c p * ec B c ℓ (d / p) else 0)

lemma ec_support (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (c : ℕ → ℂ) (lam U : ℝ) (hlam : 0 < lam)
    (hBl : ∀ p ∈ B, lam ≤ p) (hBU : ∀ p ∈ B, (p : ℝ) ≤ U) :
    ∀ ℓ d, ec B c ℓ d ≠ 0 → d ≠ 0 ∧ ArithmeticFunction.cardFactors d = ℓ ∧
      (∀ q, q.Prime → q ∣ d → q ∈ B) ∧ lam ^ ℓ ≤ d ∧ (d : ℝ) ≤ U ^ ℓ := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro d hd
    simp only [ec] at hd
    split_ifs at hd with h
    · subst h
      refine ⟨one_ne_zero, by simp, fun q hq hqd => absurd (Nat.le_of_dvd one_pos hqd) (by have := hq.two_le; omega),
        by simp, by simp⟩
    · exact absurd rfl hd
  | succ ℓ ih =>
    intro d hd
    simp only [ec] at hd
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have hpd : p ∣ d := by by_contra h; rw [if_neg h] at hne; exact hne rfl
    rw [if_pos hpd] at hne
    have he : ec B c ℓ (d / p) ≠ 0 := right_ne_zero_of_mul hne
    obtain ⟨h0, hΩ, hpr, hlo, hhi⟩ := ih (d / p) he
    have hpp := hB p hp
    have hd' : d = p * (d / p) := (Nat.mul_div_cancel' hpd).symm
    have hd0 : d ≠ 0 := by rw [hd']; exact Nat.mul_ne_zero hpp.ne_zero h0
    refine ⟨hd0, ?_, ?_, ?_, ?_⟩
    · rw [hd', ArithmeticFunction.cardFactors_mul hpp.ne_zero h0,
        ArithmeticFunction.cardFactors_apply_prime hpp, hΩ]; ring
    · intro q hq hqd
      rw [hd'] at hqd
      rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq hpp).mp h]; exact hp
      · exact hpr q hq h
    · rw [hd']; push_cast; rw [pow_succ, mul_comm]
      exact mul_le_mul (hBl p hp) hlo (by positivity) (by positivity)
    · rw [hd']; push_cast; rw [pow_succ, mul_comm (U ^ ℓ)]
      exact mul_le_mul (hBU p hp) hhi (Nat.cast_nonneg _) (le_trans hlam.le (hBl p hp) |>.trans (hBU p hp))

lemma ec_omega (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (c : ℕ → ℂ) :
    ∀ ℓ d, ec B c ℓ d ≠ 0 → d ≠ 0 ∧ ArithmeticFunction.cardFactors d = ℓ := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro d hd
    simp only [ec] at hd
    split_ifs at hd with h
    · subst h; exact ⟨one_ne_zero, by simp⟩
    · exact absurd rfl hd
  | succ ℓ ih =>
    intro d hd
    simp only [ec] at hd
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    have hpd : p ∣ d := by by_contra h; rw [if_neg h] at hne; exact hne rfl
    rw [if_pos hpd] at hne
    obtain ⟨h0, hΩ⟩ := ih (d / p) (right_ne_zero_of_mul hne)
    have hpp := hB p hp
    have hd' : d = p * (d / p) := (Nat.mul_div_cancel' hpd).symm
    refine ⟨by rw [hd']; exact Nat.mul_ne_zero hpp.ne_zero h0, ?_⟩
    rw [hd', ArithmeticFunction.cardFactors_mul hpp.ne_zero h0,
      ArithmeticFunction.cardFactors_apply_prime hpp, hΩ]; ring

lemma ec_bound (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (c : ℕ → ℂ) (hc : ∀ p, ‖c p‖ ≤ 1) :
    ∀ ℓ d, ‖ec B c ℓ d‖ ≤ ℓ.factorial := by
  intro ℓ
  induction ℓ with
  | zero => intro d; simp only [ec]; split_ifs <;> simp
  | succ ℓ ih =>
    intro d
    by_cases hz : ec B c (ℓ + 1) d = 0
    · rw [hz, norm_zero]; positivity
    · obtain ⟨hd0, hΩ⟩ := ec_omega B hB c (ℓ + 1) d hz
      simp only [ec]
      refine (norm_sum_le _ _).trans ?_
      have hpt : ∀ p ∈ B, ‖(if p ∣ d then c p * ec B c ℓ (d / p) else 0)‖ ≤
          (if p ∣ d then (ℓ.factorial : ℝ) else 0) := by
        intro p _
        split_ifs
        · rw [norm_mul]
          calc ‖c p‖ * ‖ec B c ℓ (d / p)‖ ≤ 1 * ℓ.factorial :=
                mul_le_mul (hc p) (ih _) (norm_nonneg _) zero_le_one
            _ = ℓ.factorial := one_mul _
        · simp
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (B.filter (fun p => p ∣ d)).card ≤ ℓ + 1 := by
        have h1 : B.filter (fun p => p ∣ d) ⊆ d.primeFactors := by
          intro p hp
          have := Finset.mem_filter.mp hp
          exact Nat.mem_primeFactors.mpr ⟨hB p this.1, this.2, hd0⟩
        have h2 : d.primeFactors.card ≤ ArithmeticFunction.cardFactors d := by
          rw [ArithmeticFunction.cardFactors_apply, ← Nat.toFinset_factors]
          exact List.toFinset_card_le _
        have := Finset.card_le_card h1
        omega
      rw [Nat.factorial_succ]; push_cast
      have : ((B.filter (fun p => p ∣ d)).card : ℝ) ≤ ℓ + 1 := by exact_mod_cast hcard
      nlinarith [Nat.cast_nonneg (α := ℝ) ℓ.factorial]

/-- product of two Dirichlet polynomials -/
lemma dprod (A C : Finset ℕ) (x y : ℕ → ℂ) (M : ℕ) (hM : ∀ a ∈ A, ∀ c ∈ C, a * c ∈ Finset.Icc 1 M)
    (s : ℂ) : (∑ a ∈ A, x a * (a : ℂ) ^ (-s)) * (∑ c ∈ C, y c * (c : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.Icc 1 M, (∑ a ∈ A, ∑ c ∈ C, (if a * c = n then x a * y c else 0)) * (n : ℂ) ^ (-s) := by
  rw [Finset.sum_mul_sum]
  have hterm : ∀ a ∈ A, ∀ c ∈ C, x a * (a : ℂ) ^ (-s) * (y c * (c : ℂ) ^ (-s)) =
      ∑ n ∈ Finset.Icc 1 M, (if a * c = n then x a * y c else 0) * (n : ℂ) ^ (-s) := by
    intro a ha c hc
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (hM a ha c hc)]
    push_cast
    rw [Complex.natCast_mul_natCast_cpow]; ring
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun c hc => hterm a ha c hc))]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.Icc 1 M)]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm (s := Finset.Icc 1 M)]

/-- `(∑_{p ∈ B} c_p p^{-s})^ℓ = ∑_d e_ℓ(d) d^{-s}` -/
lemma Qpow_eq (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) (U : ℕ) (hBU : ∀ p ∈ B, p ≤ U) (c : ℕ → ℂ) (s : ℂ) :
    ∀ ℓ : ℕ, (∑ p ∈ B, c p * (p : ℂ) ^ (-s)) ^ ℓ =
      ∑ d ∈ Finset.Icc 1 (U ^ ℓ), ec B c ℓ d * (d : ℂ) ^ (-s) := by
  have hsupp := ec_support B hB c 1 U one_pos (fun p hp => by exact_mod_cast (hB p hp).one_lt.le)
    (fun p hp => by exact_mod_cast hBU p hp)
  intro ℓ
  induction ℓ with
  | zero =>
    simp [ec]
  | succ ℓ ih =>
    rw [pow_succ, ih, mul_comm]
    rw [dprod B (Finset.Icc 1 (U ^ ℓ)) c (ec B c ℓ) (U ^ (ℓ + 1)) (fun p hp d hd => by
      have h1 := (hB p hp).one_lt
      have h2 := Finset.mem_Icc.mp hd
      rw [Finset.mem_Icc]
      constructor
      · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      · rw [pow_succ, mul_comm (U ^ ℓ)]; exact Nat.mul_le_mul (hBU p hp) h2.2) s]
    apply Finset.sum_congr rfl; intro n hn
    congr 1
    simp only [ec]
    apply Finset.sum_congr rfl; intro p hp
    have hp0 : 0 < p := (hB p hp).pos
    by_cases hpn : p ∣ n
    · rw [if_pos hpn]
      have e : ∀ d, (p * d = n) ↔ d = n / p := by
        intro d; constructor
        · rintro rfl; rw [Nat.mul_div_cancel_left d hp0]
        · rintro rfl; exact Nat.mul_div_cancel' hpn
      simp_rw [e]
      rw [Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · -- outside the range the coefficient vanishes
        by_contra hne
        have hz : ec B c ℓ (n / p) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hne; exact hne rfl
        obtain ⟨h0, _, _, _, hhi⟩ := hsupp ℓ (n / p) hz
        exact hmem (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0, by
          have : ((n / p : ℕ) : ℝ) ≤ ((U ^ ℓ : ℕ) : ℝ) := by push_cast; exact hhi
          exact_mod_cast this⟩)
    · rw [if_neg hpn]
      apply Finset.sum_eq_zero; intro d _
      rw [if_neg]; rintro rfl; exact hpn (dvd_mul_right p d)

open Classical in
lemma divisor_card (B : Finset ℕ) (S : Finset ℕ) (n : ℕ) (hn : n ≠ 0) :
    ((S.filter (fun d => d ∣ n ∧ d ≠ 0 ∧ ∀ q, q.Prime → q ∣ d → q ∈ B)).card : ℝ) ≤ gB B n := by
  have hg : gB B n = ((B.pi (fun q => Finset.range (n.factorization q + 1))).card : ℝ) := by
    rw [Finset.card_pi]; unfold gB; push_cast; simp
  rw [hg]
  have : (S.filter (fun d => d ∣ n ∧ d ≠ 0 ∧ ∀ q, q.Prime → q ∣ d → q ∈ B)).card ≤
      (B.pi (fun q => Finset.range (n.factorization q + 1))).card := by
    apply Finset.card_le_card_of_injOn (fun d => fun q _ => d.factorization q)
    · intro d hd
      have h := Finset.mem_filter.mp hd
      rw [Finset.mem_coe, Finset.mem_pi]
      intro q _
      rw [Finset.mem_range]
      have := (Nat.factorization_le_iff_dvd h.2.2.1 hn).mpr h.2.1 q
      show d.factorization q < n.factorization q + 1
      omega
    · intro d₁ h₁ d₂ h₂ he
      have h1 := Finset.mem_filter.mp h₁
      have h2 := Finset.mem_filter.mp h₂
      apply Nat.eq_of_factorization_eq h1.2.2.1 h2.2.2.1
      intro q
      by_cases hq : q ∈ B
      · exact congrFun (congrFun he q) hq
      · have z1 : d₁.factorization q = 0 := by
          by_contra hz
          have hqd := Nat.dvd_of_factorization_pos hz
          have hqp := Nat.prime_of_mem_primeFactors (Nat.support_factorization d₁ ▸ Finsupp.mem_support_iff.mpr hz)
          exact hq (h1.2.2.2 q hqp hqd)
        have z2 : d₂.factorization q = 0 := by
          by_contra hz
          have hqd := Nat.dvd_of_factorization_pos hz
          have hqp := Nat.prime_of_mem_primeFactors (Nat.support_factorization d₂ ▸ Finsupp.mem_support_iff.mpr hz)
          exact hq (h2.2.2.2 q hqp hqd)
        rw [z1, z2]
  exact_mod_cast this

end OMA.T2

namespace OMA.T2

open Finset Real

/-- the mean value theorem on `[1, T]` for general coefficients -/
lemma mvt_gen (D : ℕ → ℂ) (N : ℕ) (T : ℝ) (hT : 1 ≤ T) :
    ∫ t in (1 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, D n * (n : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 ≤
      560 * (T + N) * ∑ n ∈ Finset.Icc 1 N, ‖D n‖ ^ 2 / (n : ℝ) ^ 2 := by
  set b : ℕ → ℂ := fun n => D n / n with hb
  have hrw : ∀ t : ℝ, ∑ n ∈ Finset.Icc 1 N, D n * (n : ℂ) ^ (-(1 + t * Complex.I)) =
      ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    intro t
    apply Finset.sum_congr rfl; intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show n ≠ 0 by omega)
    simp only [hb]
    rw [show (-(1 + (t : ℂ) * Complex.I)) = (-1 : ℂ) + (-(t : ℂ) * Complex.I) by ring,
      Complex.cpow_add _ _ hn0, Complex.cpow_neg_one]
    field_simp
  have hcont : Continuous (fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) := by
    refine (continuous_finsetSum _ (fun n hn => continuous_const.mul ?_)).norm.pow 2
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show n ≠ 0 by omega)
    exact ((by fun_prop : Continuous fun t : ℝ => -(t : ℂ) * Complex.I)).const_cpow (Or.inl hn0)
  have hb2 : ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, ‖D n‖ ^ 2 / (n : ℝ) ^ 2 := by
    apply Finset.sum_congr rfl; intro n _
    simp only [hb]; rw [norm_div, Complex.norm_natCast, div_pow]
  calc ∫ t in (1 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, D n * (n : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2
      = ∫ t in (1 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
        congr 1; funext t; rw [hrw t]
    _ ≤ ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 :=
        intervalIntegral.integral_mono_interval (by linarith) hT le_rfl
          (Filter.Eventually.of_forall fun t => sq_nonneg _) (hcont.intervalIntegrable _ _)
    _ ≤ 560 * (T + N) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := OMA.DirichletMVT.mean_value_sharp b N T hT
    _ = _ := by rw [hb2]

open Classical in
/-- **Lemma 13** (Shiu-free form): the mean square of `Q^ℓ R` -/
theorem lemma13 (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime ∧ 100 ≤ p) (c : ℕ → ℂ) (hc : ∀ p, ‖c p‖ ≤ 1)
    (U : ℕ) (hBU : ∀ p ∈ B, p ≤ U) (lam : ℝ) (hlam : 0 < lam) (hBl : ∀ p ∈ B, lam ≤ p) (ℓ : ℕ)
    (Ms : Finset ℕ) (m₁ : ℝ) (hm₁ : 0 < m₁) (hMl : ∀ m ∈ Ms, m₁ ≤ m) (m₂ : ℕ) (hMu : ∀ m ∈ Ms, m ≤ m₂)
    (hM1 : ∀ m ∈ Ms, 1 ≤ m) (β : ℕ → ℂ) (hβ : ∀ m, ‖β m‖ ≤ 1) (T : ℝ) (hT : 1 ≤ T) :
    ∫ t in (1 : ℝ)..T, ‖(∑ p ∈ B, c p * (p : ℂ) ^ (-(1 + t * Complex.I))) ^ ℓ *
        ∑ m ∈ Ms, β m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 ≤
      560 * (T + (U ^ ℓ * m₂ : ℕ)) * ((ℓ.factorial : ℝ) ^ 2 * (∏ q ∈ B, (1 + 5 / (q : ℝ))) *
        (U ^ ℓ * m₂ : ℕ) / (lam ^ ℓ * m₁) ^ 2) := by
  have hBp : ∀ p ∈ B, p.Prime := fun p hp => (hB p hp).1
  set N : ℕ := U ^ ℓ * m₂ with hN
  set D : ℕ → ℂ := fun n => ∑ d ∈ Finset.Icc 1 (U ^ ℓ), ∑ m ∈ Ms,
    (if d * m = n then ec B c ℓ d * β m else 0) with hD
  have hexp : ∀ t : ℝ, (∑ p ∈ B, c p * (p : ℂ) ^ (-(1 + t * Complex.I))) ^ ℓ *
      ∑ m ∈ Ms, β m * (m : ℂ) ^ (-(1 + t * Complex.I)) =
      ∑ n ∈ Finset.Icc 1 N, D n * (n : ℂ) ^ (-(1 + t * Complex.I)) := by
    intro t
    rw [Qpow_eq B hBp U hBU c _ ℓ]
    exact dprod _ _ _ _ N (fun d hd m hm => by
      have h1 := Finset.mem_Icc.mp hd
      rw [Finset.mem_Icc]
      exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by have := hM1 m hm; omega)),
        Nat.mul_le_mul h1.2 (hMu m hm)⟩) _
  have hsupp := ec_support B hBp c lam U hlam hBl (fun p hp => by exact_mod_cast hBU p hp)
  -- coefficient bound and support
  have hDbd : ∀ n, n ≠ 0 → ‖D n‖ ≤ ℓ.factorial * gB B n := by
    intro n hn
    simp only [hD]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ d ∈ Finset.Icc 1 (U ^ ℓ),
        ‖∑ m ∈ Ms, (if d * m = n then ec B c ℓ d * β m else 0)‖ ≤
        (if d ∣ n ∧ d ≠ 0 ∧ ∀ q, q.Prime → q ∣ d → q ∈ B then (ℓ.factorial : ℝ) else 0) := by
      intro d hd
      have hd1 := (Finset.mem_Icc.mp hd).1
      by_cases hz : ec B c ℓ d = 0
      · simp [hz]; split_ifs <;> positivity
      · obtain ⟨h0, _, hpr, _, _⟩ := hsupp ℓ d hz
        refine (norm_sum_le _ _).trans ?_
        by_cases hdn : d ∣ n
        · rw [if_pos ⟨hdn, h0, hpr⟩]
          have e : ∀ m, (d * m = n) ↔ m = n / d := by
            intro m; constructor
            · rintro rfl; rw [Nat.mul_div_cancel_left m (by omega)]
            · rintro rfl; exact Nat.mul_div_cancel' hdn
          simp_rw [e]
          calc ∑ m ∈ Ms, ‖(if m = n / d then ec B c ℓ d * β m else 0)‖
              = ∑ m ∈ Ms, (if m = n / d then ‖ec B c ℓ d * β m‖ else 0) := by
                apply Finset.sum_congr rfl; intro m _; split_ifs <;> simp
            _ ≤ ℓ.factorial := by
                rw [Finset.sum_ite_eq']
                split_ifs
                · rw [norm_mul]
                  calc ‖ec B c ℓ d‖ * ‖β (n / d)‖ ≤ ℓ.factorial * 1 :=
                        mul_le_mul (ec_bound B hBp c hc ℓ d) (hβ _) (norm_nonneg _) (by positivity)
                    _ = ℓ.factorial := mul_one _
                · positivity
        · rw [if_neg (fun h => hdn h.1)]
          apply le_of_eq
          apply Finset.sum_eq_zero; intro m _
          rw [if_neg]; · simp
          rintro rfl; exact hdn (dvd_mul_right d m)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (divisor_card B _ n hn) (by positivity)
  have hDsupp : ∀ n, D n ≠ 0 → lam ^ ℓ * m₁ ≤ n := by
    intro n hn
    simp only [hD] at hn
    obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨m, hm, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hdm : d * m = n := by by_contra h; rw [if_neg h] at hne2; exact hne2 rfl
    rw [if_pos hdm] at hne2
    have hz : ec B c ℓ d ≠ 0 := left_ne_zero_of_mul hne2
    obtain ⟨_, _, _, hlo, _⟩ := hsupp ℓ d hz
    rw [← hdm]; push_cast
    exact mul_le_mul hlo (hMl m hm) hm₁.le (Nat.cast_nonneg _)
  -- the sum of coefficients
  have hsum : ∑ n ∈ Finset.Icc 1 N, ‖D n‖ ^ 2 / (n : ℝ) ^ 2 ≤
      (ℓ.factorial : ℝ) ^ 2 * (∏ q ∈ B, (1 + 5 / (q : ℝ))) * N / (lam ^ ℓ * m₁) ^ 2 := by
    have hlm : 0 < lam ^ ℓ * m₁ := by positivity
    have hpt : ∀ n ∈ Finset.Icc 1 N, ‖D n‖ ^ 2 / (n : ℝ) ^ 2 ≤
        (ℓ.factorial : ℝ) ^ 2 * gB B n ^ 2 / (lam ^ ℓ * m₁) ^ 2 := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      by_cases hz : D n = 0
      · rw [hz, norm_zero]; simp; positivity
      · have h1 := hDsupp n hz
        have h2 := hDbd n hn0
        have hn0' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : ‖D n‖ ^ 2 ≤ ((ℓ.factorial : ℝ) * gB B n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        have h4 : (lam ^ ℓ * m₁) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hlm.le h1 2
        calc ‖D n‖ ^ 2 * (lam ^ ℓ * m₁) ^ 2 ≤ ((ℓ.factorial : ℝ) * gB B n) ^ 2 * (n : ℝ) ^ 2 :=
              mul_le_mul h3 h4 (by positivity) (by positivity)
          _ = (ℓ.factorial : ℝ) ^ 2 * gB B n ^ 2 * (n : ℝ) ^ 2 := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_div, ← Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := gmoment B hB N
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  calc ∫ t in (1 : ℝ)..T, ‖(∑ p ∈ B, c p * (p : ℂ) ^ (-(1 + t * Complex.I))) ^ ℓ *
        ∑ m ∈ Ms, β m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2
      = ∫ t in (1 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, D n * (n : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 := by
        congr 1; funext t; rw [hexp t]
    _ ≤ 560 * (T + N) * ∑ n ∈ Finset.Icc 1 N, ‖D n‖ ^ 2 / (n : ℝ) ^ 2 := mvt_gen D N T hT
    _ ≤ 560 * (T + N) * ((ℓ.factorial : ℝ) ^ 2 * (∏ q ∈ B, (1 + 5 / (q : ℝ))) * N / (lam ^ ℓ * m₁) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

end OMA.T2

namespace OMA.T2

open Finset Real MeasureTheory

/-- the amplification step: on `W`, `‖q‖ ≤ e^{a₀}` and some `‖q_r‖ > e^{b_r}` -/
lemma amp (q Rf : ℝ → ℂ) (hq : Continuous q) (hR : Continuous Rf) (Rset : Finset ℕ) (qq : ℕ → ℝ → ℂ)
    (hqq : ∀ r, Continuous (qq r)) (W : Set ℝ) (hW : MeasurableSet W) (a0 : ℝ) (b : ℕ → ℝ) (ℓ : ℕ → ℕ)
    (hWt : ∀ t ∈ W, ‖q t‖ ≤ Real.exp a0 ∧ ∃ r ∈ Rset, Real.exp (b r) < ‖qq r t‖) (T : ℝ) (hT : 1 ≤ T) :
    ∫ t in (1 : ℝ)..T, W.indicator (fun t => ‖q t * Rf t‖ ^ 2) t ≤
      ∑ r ∈ Rset, Real.exp (2 * a0 - 2 * ℓ r * b r) * ∫ t in (1 : ℝ)..T, ‖qq r t ^ ℓ r * Rf t‖ ^ 2 := by
  have hnn : ∀ t, ∀ r ∈ Rset, 0 ≤ Real.exp (2 * a0 - 2 * ℓ r * b r) * ‖qq r t ^ ℓ r * Rf t‖ ^ 2 :=
    fun t r _ => by positivity
  have hpt : ∀ t, W.indicator (fun t => ‖q t * Rf t‖ ^ 2) t ≤
      ∑ r ∈ Rset, Real.exp (2 * a0 - 2 * ℓ r * b r) * ‖qq r t ^ ℓ r * Rf t‖ ^ 2 := by
    intro t
    by_cases ht : t ∈ W
    · rw [Set.indicator_of_mem ht]
      obtain ⟨h1, r, hr, h2⟩ := hWt t ht
      refine le_trans ?_ (Finset.single_le_sum (hnn t) hr)
      rw [norm_mul, norm_mul, norm_pow, mul_pow, mul_pow]
      have e1 : ‖q t‖ ^ 2 ≤ Real.exp (2 * a0) := by
        rw [show 2 * a0 = a0 + a0 by ring, Real.exp_add, sq]
        exact mul_le_mul h1 h1 (norm_nonneg _) (Real.exp_pos _).le
      have e2 : Real.exp (2 * ℓ r * b r) ≤ (‖qq r t‖ ^ ℓ r) ^ 2 := by
        rw [← pow_mul, show 2 * (ℓ r : ℝ) * b r = ((ℓ r * 2 : ℕ) : ℝ) * b r by push_cast; ring,
          Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le h2.le _
      have e3 : Real.exp (2 * a0) = Real.exp (2 * a0 - 2 * ℓ r * b r) * Real.exp (2 * ℓ r * b r) := by
        rw [← Real.exp_add]; ring_nf
      calc ‖q t‖ ^ 2 * ‖Rf t‖ ^ 2 ≤ Real.exp (2 * a0) * ‖Rf t‖ ^ 2 :=
            mul_le_mul_of_nonneg_right e1 (sq_nonneg _)
        _ = Real.exp (2 * a0 - 2 * ℓ r * b r) * (Real.exp (2 * ℓ r * b r) * ‖Rf t‖ ^ 2) := by
            rw [e3]; ring
        _ ≤ Real.exp (2 * a0 - 2 * ℓ r * b r) * ((‖qq r t‖ ^ ℓ r) ^ 2 * ‖Rf t‖ ^ 2) := by
            gcongr
    · rw [Set.indicator_of_notMem ht]; exact Finset.sum_nonneg (hnn t)
  have hc : ∀ r, Continuous (fun t => ‖qq r t ^ ℓ r * Rf t‖ ^ 2) :=
    fun r => (((hqq r).pow _).mul hR).norm.pow 2
  have hiS : ∀ r ∈ Rset, IntervalIntegrable
      (fun t => Real.exp (2 * a0 - 2 * ℓ r * b r) * ‖qq r t ^ ℓ r * Rf t‖ ^ 2) volume 1 T :=
    fun r _ => ((hc r).const_mul _).intervalIntegrable _ _
  have hW1 : IntervalIntegrable (W.indicator (fun t => ‖q t * Rf t‖ ^ 2)) volume 1 T :=
    ⟨((hq.mul hR).norm.pow 2 |>.intervalIntegrable 1 T).1.indicator hW,
      ((hq.mul hR).norm.pow 2 |>.intervalIntegrable 1 T).2.indicator hW⟩
  have hsumI : IntervalIntegrable (fun t => ∑ r ∈ Rset, Real.exp (2 * a0 - 2 * ℓ r * b r) *
      ‖qq r t ^ ℓ r * Rf t‖ ^ 2) volume 1 T := by
    have := IntervalIntegrable.sum Rset hiS
    have e : (fun t => ∑ r ∈ Rset, Real.exp (2 * a0 - 2 * ℓ r * b r) * ‖qq r t ^ ℓ r * Rf t‖ ^ 2) =
        ∑ r ∈ Rset, (fun t => Real.exp (2 * a0 - 2 * ℓ r * b r) * ‖qq r t ^ ℓ r * Rf t‖ ^ 2) := by
      funext t; simp [Finset.sum_apply]
    rw [e]; exact this
  calc ∫ t in (1 : ℝ)..T, W.indicator (fun t => ‖q t * Rf t‖ ^ 2) t
      ≤ ∫ t in (1 : ℝ)..T, ∑ r ∈ Rset, Real.exp (2 * a0 - 2 * ℓ r * b r) * ‖qq r t ^ ℓ r * Rf t‖ ^ 2 :=
        intervalIntegral.integral_mono_on hT hW1 hsumI (fun t _ => hpt t)
    _ = ∑ r ∈ Rset, Real.exp (2 * a0 - 2 * ℓ r * b r) * ∫ t in (1 : ℝ)..T, ‖qq r t ^ ℓ r * Rf t‖ ^ 2 := by
        rw [intervalIntegral.integral_finset_sum hiS]
        apply Finset.sum_congr rfl; intro r _
        exact intervalIntegral.integral_const_mul _ _

lemma tn_bound (T N Z X E : ℝ) (hT : 0 ≤ T) (hN0 : 0 ≤ N) (hX : 0 < X) (hZ : X ≤ Z) (hE : 1 ≤ E)
    (hN : N ≤ 4 * E * Z) : (T + N) * N / Z ^ 2 ≤ 16 * E ^ 2 * (T / X + 1) := by
  have hZ0 : 0 < Z := lt_of_lt_of_le hX hZ
  have h1 : (T + N) * N ≤ (T + 4 * E * Z) * (4 * E * Z) :=
    mul_le_mul (by linarith) hN hN0 (by positivity)
  have h2 : (T + 4 * E * Z) * (4 * E * Z) / Z ^ 2 = 4 * E * (T / Z) + 16 * E ^ 2 := by
    field_simp; ring
  have h3 : T / Z ≤ T / X := div_le_div_of_nonneg_left hT hX hZ
  have h4 : 4 * E ≤ 16 * E ^ 2 := by nlinarith
  have h5 : 0 ≤ T / X := by positivity
  calc (T + N) * N / Z ^ 2 ≤ (T + 4 * E * Z) * (4 * E * Z) / Z ^ 2 :=
        div_le_div_of_nonneg_right h1 (by positivity)
    _ = 4 * E * (T / Z) + 16 * E ^ 2 := h2
    _ ≤ 16 * E ^ 2 * (T / X) + 16 * E ^ 2 := by nlinarith
    _ = 16 * E ^ 2 * (T / X + 1) := by ring

lemma prod_block (lam : ℝ) (hlam : 1 ≤ lam) (B : Finset ℕ) (hB : ∀ q ∈ B, lam ≤ q ∧ (q : ℝ) ≤ Real.exp 1 * lam) :
    ∏ q ∈ B, (1 + 5 / (q : ℝ)) ≤ Real.exp 15 := by
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hsub : B ⊆ Finset.Icc ⌈lam⌉₊ ⌊Real.exp 1 * lam⌋₊ := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hB q hq).1, Nat.le_floor (hB q hq).2⟩
  have hcard : (B.card : ℝ) ≤ Real.exp 1 * lam + 1 - lam := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : (B.card : ℝ) ≤ ((⌊Real.exp 1 * lam⌋₊ + 1 - ⌈lam⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
    have hc := Nat.le_ceil lam
    have hf := Nat.floor_le (show 0 ≤ Real.exp 1 * lam by positivity)
    by_cases hle : ⌈lam⌉₊ ≤ ⌊Real.exp 1 * lam⌋₊ + 1
    · rw [Nat.cast_sub hle] at h2; push_cast at h2; linarith
    · rw [show ⌊Real.exp 1 * lam⌋₊ + 1 - ⌈lam⌉₊ = 0 by omega] at h2
      have : (0 : ℝ) ≤ Real.exp 1 * lam + 1 - lam := by nlinarith
      push_cast at h2; linarith
  have hsum : ∑ q ∈ B, (5 / (q : ℝ)) ≤ 15 := by
    calc ∑ q ∈ B, (5 / (q : ℝ)) ≤ ∑ _q ∈ B, 5 / lam := by
          apply Finset.sum_le_sum; intro q hq
          exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (hB q hq).1
      _ = B.card * (5 / lam) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.exp 1 * lam + 1 - lam) * (5 / lam) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 5 * (Real.exp 1 - 1) + 5 / lam := by field_simp; ring
      _ ≤ 15 := by
          have : 5 / lam ≤ 5 := by rw [div_le_iff₀ (by linarith)]; linarith
          linarith
  calc ∏ q ∈ B, (1 + 5 / (q : ℝ)) ≤ ∏ q ∈ B, Real.exp (5 / (q : ℝ)) := by
        apply Finset.prod_le_prod
        · intro q hq; have := (hB q hq).1; positivity
        · intro q _; have := Real.add_one_le_exp (5 / (q : ℝ)); linarith
    _ = Real.exp (∑ q ∈ B, (5 / (q : ℝ))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 15 := Real.exp_le_exp.mpr hsum

/-- Lemma 13 applied to a block of level `j - 1` and the long polynomial `R_v` -/
lemma blk (f β : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (hβ : ∀ m, ‖β m‖ ≤ 1) (P' Q' X v r ℓ : ℕ) (hP' : 100 ≤ P')
    (hX : 1 ≤ X) (H H' : ℝ) (hH : 0 < H) (hH' : 1 ≤ H') (hℓ : (v : ℝ) / H ≤ ℓ * ((r : ℝ) / H'))
    (T : ℝ) (hT : 1 ≤ T) :
    ∫ t in (1 : ℝ)..T, ‖(∑ p ∈ (Finset.Icc P' Q').filter (fun p : ℕ => p.Prime ∧ Real.exp (r / H') ≤ p ∧
        (p : ℝ) < Real.exp ((r + 1) / H')), f p * (p : ℂ) ^ (-(1 + t * Complex.I))) ^ ℓ *
        ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊,
          β m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 ≤
      Real.exp (2 * ℓ) * (ℓ.factorial : ℝ) ^ 2 * (8960 * Real.exp 15) * (T / X + 1) := by
  set B := (Finset.Icc P' Q').filter (fun p : ℕ => p.Prime ∧ Real.exp (r / H') ≤ p ∧
        (p : ℝ) < Real.exp ((r + 1) / H')) with hBdef
  set lam : ℝ := Real.exp (r / H') with hlam
  set U : ℕ := ⌊Real.exp ((r + 1) / H')⌋₊ with hU
  set m₁ : ℝ := X * Real.exp (-(v / H)) with hm₁
  set m₂ : ℕ := ⌊4 * X * Real.exp (-(v / H))⌋₊ with hm₂
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hH'0 : 0 < H' := by linarith
  have hlam1 : 1 ≤ lam := Real.one_le_exp (by positivity)
  have hm₁0 : 0 < m₁ := by positivity
  have hBp : ∀ p ∈ B, p.Prime ∧ 100 ≤ p := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact ⟨h.2.1, le_trans hP' (Finset.mem_Icc.mp h.1).1⟩
  have hBU : ∀ p ∈ B, p ≤ U := fun p hp => Nat.le_floor (Finset.mem_filter.mp hp).2.2.2.le
  have hBl : ∀ p ∈ B, lam ≤ p := fun p hp => (Finset.mem_filter.mp hp).2.2.1
  have hMl : ∀ m ∈ Finset.Icc ⌈m₁⌉₊ m₂, m₁ ≤ m :=
    fun m hm => Nat.ceil_le.mp (Finset.mem_Icc.mp hm).1
  have hMu : ∀ m ∈ Finset.Icc ⌈m₁⌉₊ m₂, m ≤ m₂ := fun m hm => (Finset.mem_Icc.mp hm).2
  have hM1 : ∀ m ∈ Finset.Icc ⌈m₁⌉₊ m₂, 1 ≤ m := fun m hm =>
    le_trans (Nat.one_le_ceil_iff.mpr hm₁0) (Finset.mem_Icc.mp hm).1
  have h13 := lemma13 B hBp f hf U hBU lam (by positivity) hBl ℓ (Finset.Icc ⌈m₁⌉₊ m₂) m₁ hm₁0 hMl m₂ hMu
    hM1 β hβ T hT
  refine h13.trans ?_
  -- the block is short
  have he1 : Real.exp (1 / H') ≤ Real.exp 1 := Real.exp_le_exp.mpr (by rw [div_le_one hH'0]; exact hH')
  have hUe : Real.exp ((r + 1) / H') = lam * Real.exp (1 / H') := by
    rw [hlam, ← Real.exp_add]; ring_nf
  have hprod : ∏ q ∈ B, (1 + 5 / (q : ℝ)) ≤ Real.exp 15 := by
    apply prod_block lam hlam1 B
    intro q hq
    refine ⟨hBl q hq, ?_⟩
    have := (Finset.mem_filter.mp hq).2.2.2
    rw [hUe] at this
    nlinarith
  -- sizes
  set Z : ℝ := lam ^ ℓ * m₁ with hZ
  have hZX : (X : ℝ) ≤ Z := by
    have e : Z = X * Real.exp (ℓ * ((r : ℝ) / H') - v / H) := by
      rw [hZ, hlam, hm₁, ← Real.exp_nat_mul, Real.exp_sub, Real.exp_neg]; field_simp
    rw [e]; exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith))
  have hUr : (U : ℝ) ≤ lam * Real.exp 1 := by
    rw [hU]; refine (Nat.floor_le (Real.exp_pos _).le).trans ?_
    rw [hUe]; exact mul_le_mul_of_nonneg_left he1 (by positivity)
  have hm₂r : (m₂ : ℝ) ≤ 4 * m₁ := by
    rw [hm₂, hm₁, ← mul_assoc]; exact Nat.floor_le (by positivity)
  have hN : (((U ^ ℓ * m₂ : ℕ)) : ℝ) ≤ 4 * Real.exp ℓ * Z := by
    push_cast
    have h1 : (U : ℝ) ^ ℓ ≤ (lam * Real.exp 1) ^ ℓ := pow_le_pow_left₀ (by positivity) hUr ℓ
    have h2 : (lam * Real.exp 1) ^ ℓ = lam ^ ℓ * Real.exp ℓ := by
      rw [mul_pow, ← Real.exp_nat_mul (1 : ℝ), mul_one]
    calc (U : ℝ) ^ ℓ * m₂ ≤ (lam ^ ℓ * Real.exp ℓ) * (4 * m₁) :=
          mul_le_mul (h1.trans h2.le) hm₂r (by positivity) (by positivity)
      _ = 4 * Real.exp ℓ * Z := by rw [hZ]; ring
  have htn := tn_bound T (((U ^ ℓ * m₂ : ℕ)) : ℝ) Z X (Real.exp ℓ) (by linarith) (by positivity)
    (by positivity) hZX (Real.one_le_exp (by positivity)) hN
  have hE2 : Real.exp (ℓ : ℝ) ^ 2 = Real.exp (2 * ℓ) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc 560 * (T + ((U ^ ℓ * m₂ : ℕ) : ℝ)) * ((ℓ.factorial : ℝ) ^ 2 * (∏ q ∈ B, (1 + 5 / (q : ℝ))) *
        ((U ^ ℓ * m₂ : ℕ) : ℝ) / (lam ^ ℓ * m₁) ^ 2)
      = 560 * (ℓ.factorial : ℝ) ^ 2 * (∏ q ∈ B, (1 + 5 / (q : ℝ))) *
          ((T + ((U ^ ℓ * m₂ : ℕ) : ℝ)) * ((U ^ ℓ * m₂ : ℕ) : ℝ) / Z ^ 2) := by rw [hZ]; ring
    _ ≤ 560 * (ℓ.factorial : ℝ) ^ 2 * Real.exp 15 * (16 * Real.exp (ℓ : ℝ) ^ 2 * (T / X + 1)) := by
        gcongr
    _ = Real.exp (2 * ℓ) * (ℓ.factorial : ℝ) ^ 2 * (8960 * Real.exp 15) * (T / X + 1) := by
        rw [hE2]; ring

lemma C_meas' (B : ℕ → Prop) (r : ℕ → ℝ) (φ : ℕ → ℝ → ℂ) (hφ : ∀ v, Continuous (φ v)) :
    MeasurableSet {t : ℝ | ∀ v : ℕ, B v → ‖φ v t‖ ≤ r v} := by
  have : {t : ℝ | ∀ v : ℕ, B v → ‖φ v t‖ ≤ r v} =
      ⋂ v : ℕ, ({_t : ℝ | ¬ B v} ∪ {t : ℝ | ‖φ v t‖ ≤ r v}) := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union]
    exact forall_congr' fun v => imp_iff_not_or
  rw [this]
  exact MeasurableSet.iInter fun v => (MeasurableSet.const _).union
    (measurableSet_le (hφ v).norm.measurable measurable_const)

lemma floor_exp_ge' (a : ℝ) (ha : 1 ≤ a) : Real.exp (a - 1) ≤ (⌊Real.exp a⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one (Real.exp a)
  have h2 : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h3 : 1 ≤ Real.exp (a - 1) := Real.one_le_exp (by linarith)
  have h4 := Real.exp_one_gt_d9
  nlinarith

open Classical in
/-- the main term at level `j` (Matomäki–Radziwiłł §8.2), in generic form -/
lemma main_term (f β : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (hβ : ∀ m, ‖β m‖ ≤ 1) (P Q P' Q' X : ℕ)
    (hX : 1 ≤ X) (H H' α α' aj bj aj' bj' δ : ℝ) (hH : 1 ≤ H) (hH' : 1 ≤ H')
    (hP : aj - 1 ≤ Real.log P) (hQ : Real.log Q ≤ bj) (hQ1 : 1 ≤ Q)
    (hP' : aj' - 1 ≤ Real.log P') (hP'0 : 0 < P') (hP'100 : 100 ≤ P') (hQ' : Real.log Q' ≤ bj')
    (hQ'1 : 1 ≤ Q') (haj' : 3 < aj') (hδ : 0 ≤ δ)
    (harith : ∀ x y : ℝ, ∀ ℓ : ℕ, aj - 2 ≤ x → x ≤ bj → aj' - 3 ≤ y → y ≤ bj' → x / y ≤ ℓ →
      (ℓ : ℝ) ≤ x / y + 1 →
      2 * (H * bj + 1) ^ 2 * (H' * bj' + 1) * (Real.exp (-(2 * α * x) + 2 * ℓ * (α' * y)) *
        Real.exp (2 * ℓ) * (ℓ.factorial : ℝ) ^ 2 * (8960 * Real.exp 15)) ≤ δ)
    (T : ℝ) (hT : 1 ≤ T) :
    2 * ((Finset.Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊).card : ℝ) *
      (∑ v ∈ Finset.Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊,
        ∫ t in (1 : ℝ)..T, Set.indicator {t : ℝ |
          (∀ w : ℕ, (w : ℝ) ≤ H * Real.log Q →
            ‖∑ p ∈ (Finset.Icc P Q).filter (fun p : ℕ => p.Prime ∧ Real.exp (w / H) ≤ p ∧
              (p : ℝ) < Real.exp ((w + 1) / H)), f p * (p : ℂ) ^ (-(1 + t * Complex.I))‖ ≤
            Real.exp (-(α * w / H))) ∧
          ¬ (∀ w : ℕ, (w : ℝ) ≤ H' * Real.log Q' →
            ‖∑ p ∈ (Finset.Icc P' Q').filter (fun p : ℕ => p.Prime ∧ Real.exp (w / H') ≤ p ∧
              (p : ℝ) < Real.exp ((w + 1) / H')), f p * (p : ℂ) ^ (-(1 + t * Complex.I))‖ ≤
            Real.exp (-(α' * w / H')))} (fun t : ℝ =>
          ‖(∑ p ∈ (Finset.Icc P Q).filter (fun p : ℕ => p.Prime ∧ Real.exp (v / H) ≤ p ∧
              (p : ℝ) < Real.exp ((v + 1) / H)), f p * (p : ℂ) ^ (-(1 + t * Complex.I))) *
            ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊,
              β m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t) ≤ δ * (T / X + 1) := by
  have hH0 : 0 < H := by linarith
  have hH'0 : 0 < H' := by linarith
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hB0 : 0 ≤ T / X + 1 := by positivity
  set V := Finset.Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊ with hV
  set Rset := (Finset.range (⌊H' * Real.log Q'⌋₊ + 1)).filter (fun r : ℕ => aj' - 2 ≤ (r : ℝ) / H')
    with hRset
  have hlQ0 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ1)
  have hlQ'0 : 0 ≤ Real.log Q' := Real.log_nonneg (by exact_mod_cast hQ'1)
  have hbj0 : 0 ≤ bj := hlQ0.trans hQ
  have hbj'0 : 0 ≤ bj' := hlQ'0.trans hQ'
  set cV : ℝ := H * bj + 1 with hcV
  set cR : ℝ := H' * bj' + 1 with hcR
  have hcV1 : 1 ≤ cV := by have : 0 ≤ H * bj := by positivity
                           linarith
  have hcR1 : 1 ≤ cR := by have : 0 ≤ H' * bj' := by positivity
                           linarith
  have hVc : (V.card : ℝ) ≤ cV := by
    rw [hV, Nat.card_Icc]
    have h1 : ((⌊H * Real.log Q⌋₊ + 1 - ⌊H * Real.log P⌋₊ : ℕ) : ℝ) ≤ (⌊H * Real.log Q⌋₊ : ℝ) + 1 := by
      exact_mod_cast Nat.sub_le _ _
    have h2 := Nat.floor_le (show 0 ≤ H * Real.log Q by positivity)
    have h3 : H * Real.log Q ≤ H * bj := mul_le_mul_of_nonneg_left hQ hH0.le
    linarith
  have hRc : (Rset.card : ℝ) ≤ cR := by
    have h1 := Finset.card_filter_le (Finset.range (⌊H' * Real.log Q'⌋₊ + 1)) (fun r : ℕ => aj' - 2 ≤ (r : ℝ) / H')
    rw [Finset.card_range] at h1
    have h1' : (Rset.card : ℝ) ≤ (⌊H' * Real.log Q'⌋₊ : ℝ) + 1 := by exact_mod_cast h1
    have h2 := Nat.floor_le (show 0 ≤ H' * Real.log Q' by positivity)
    have h3 : H' * Real.log Q' ≤ H' * bj' := mul_le_mul_of_nonneg_left hQ' hH'0.le
    linarith
  set K : ℝ := δ / (2 * cV ^ 2 * cR) * (T / X + 1) with hK
  have hcVR : 0 < 2 * cV ^ 2 * cR := by positivity
  -- the bound for each `v`
  have hper : ∀ v ∈ V, ∫ t in (1 : ℝ)..T, Set.indicator {t : ℝ |
          (∀ w : ℕ, (w : ℝ) ≤ H * Real.log Q →
            ‖∑ p ∈ (Finset.Icc P Q).filter (fun p : ℕ => p.Prime ∧ Real.exp (w / H) ≤ p ∧
              (p : ℝ) < Real.exp ((w + 1) / H)), f p * (p : ℂ) ^ (-(1 + t * Complex.I))‖ ≤
            Real.exp (-(α * w / H))) ∧
          ¬ (∀ w : ℕ, (w : ℝ) ≤ H' * Real.log Q' →
            ‖∑ p ∈ (Finset.Icc P' Q').filter (fun p : ℕ => p.Prime ∧ Real.exp (w / H') ≤ p ∧
              (p : ℝ) < Real.exp ((w + 1) / H')), f p * (p : ℂ) ^ (-(1 + t * Complex.I))‖ ≤
            Real.exp (-(α' * w / H')))} (fun t : ℝ =>
          ‖(∑ p ∈ (Finset.Icc P Q).filter (fun p : ℕ => p.Prime ∧ Real.exp (v / H) ≤ p ∧
              (p : ℝ) < Real.exp ((v + 1) / H)), f p * (p : ℂ) ^ (-(1 + t * Complex.I))) *
            ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊,
              β m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t ≤ Rset.card * K := by
    intro v hv
    have hv1 : aj - 2 ≤ (v : ℝ) / H := by
      have h1 := Nat.lt_floor_add_one (H * Real.log P)
      have h2 : (⌊H * Real.log P⌋₊ : ℝ) ≤ v := by exact_mod_cast (Finset.mem_Icc.mp hv).1
      rw [le_div_iff₀ hH0]
      have : H * (aj - 1) ≤ H * Real.log P := mul_le_mul_of_nonneg_left hP hH0.le
      nlinarith
    have hv2 : (v : ℝ) ≤ H * Real.log Q := by
      have h2 : (v : ℝ) ≤ (⌊H * Real.log Q⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hv).2
      exact h2.trans (Nat.floor_le (by positivity))
    have hv3 : (v : ℝ) / H ≤ bj := by rw [div_le_iff₀ hH0]; nlinarith
    have hW : MeasurableSet {t : ℝ |
          (∀ w : ℕ, (w : ℝ) ≤ H * Real.log Q →
            ‖∑ p ∈ (Finset.Icc P Q).filter (fun p : ℕ => p.Prime ∧ Real.exp (w / H) ≤ p ∧
              (p : ℝ) < Real.exp ((w + 1) / H)), f p * (p : ℂ) ^ (-(1 + t * Complex.I))‖ ≤
            Real.exp (-(α * w / H))) ∧
          ¬ (∀ w : ℕ, (w : ℝ) ≤ H' * Real.log Q' →
            ‖∑ p ∈ (Finset.Icc P' Q').filter (fun p : ℕ => p.Prime ∧ Real.exp (w / H') ≤ p ∧
              (p : ℝ) < Real.exp ((w + 1) / H')), f p * (p : ℂ) ^ (-(1 + t * Complex.I))‖ ≤
            Real.exp (-(α' * w / H')))} :=
      (C_meas' _ _ _ (fun w => L12.poly_cont _ _)).inter (C_meas' _ _ _ (fun w => L12.poly_cont _ _)).compl
    refine (amp _ _ (L12.poly_cont _ _) (L12.poly_cont _ _) Rset
      (fun r t => ∑ p ∈ (Finset.Icc P' Q').filter (fun p : ℕ => p.Prime ∧ Real.exp (r / H') ≤ p ∧
              (p : ℝ) < Real.exp ((r + 1) / H')), f p * (p : ℂ) ^ (-(1 + t * Complex.I)))
      (fun r => L12.poly_cont _ _) _ hW (-(α * v / H)) (fun r => -(α' * r / H'))
      (fun r => ⌈((v : ℝ) / H) / ((r : ℝ) / H')⌉₊) ?_ T hT).trans ?_
    · intro t ht
      refine ⟨ht.1 v hv2, ?_⟩
      have h2 := ht.2
      push Not at h2
      obtain ⟨r, hr1, hr2⟩ := h2
      refine ⟨r, ?_, hr2⟩
      rw [hRset, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor hr1), ?_⟩
      -- the polynomial is nonempty
      have hne : ((Finset.Icc P' Q').filter (fun p : ℕ => p.Prime ∧ Real.exp (r / H') ≤ p ∧
              (p : ℝ) < Real.exp ((r + 1) / H'))).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty, norm_zero] at hr2
        exact absurd hr2 (not_lt.mpr (Real.exp_pos _).le)
      obtain ⟨p, hp⟩ := hne
      have hp' := Finset.mem_filter.mp hp
      have hPp : (P' : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp'.1).1
      have hlog : Real.log P' < (r + 1) / H' := by
        rw [Real.log_lt_iff_lt_exp (by exact_mod_cast hP'0)]
        exact lt_of_le_of_lt hPp hp'.2.2.2
      have e : ((r : ℝ) + 1) / H' = r / H' + 1 / H' := by ring
      have h1H : 1 / H' ≤ 1 := by rw [div_le_one hH'0]; exact hH'
      linarith
    · refine le_trans (Finset.sum_le_card_nsmul Rset _ K ?_) (le_of_eq (nsmul_eq_mul _ _))
      intro r hr
      rw [hRset, Finset.mem_filter, Finset.mem_range] at hr
      set y : ℝ := (r : ℝ) / H' with hy
      set x : ℝ := (v : ℝ) / H with hx
      have hy0 : 0 < y := by linarith [hr.2]
      have hy2 : y ≤ bj' := by
        have h2 : (r : ℝ) ≤ (⌊H' * Real.log Q'⌋₊ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hr.1
        have h3 := Nat.floor_le (show 0 ≤ H' * Real.log Q' by positivity)
        rw [hy, div_le_iff₀ hH'0]; nlinarith
      have hx0 : 0 ≤ x := by positivity
      set ℓ : ℕ := ⌈x / y⌉₊ with hℓ
      have hl1 : x / y ≤ ℓ := Nat.le_ceil _
      have hl2 : (ℓ : ℝ) ≤ x / y + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hb := blk f β hf hβ P' Q' X v r ℓ hP'100 hX H H' hH0 hH' (by
        rw [div_le_iff₀ hy0] at hl1; rw [← hx, ← hy]; linarith) T hT
      have ha := harith x y ℓ hv1 hv3 (by linarith [hr.2]) hy2 hl1 hl2
      have hexp : Real.exp (2 * -(α * v / H) - 2 * (ℓ : ℝ) * -(α' * r / H')) =
          Real.exp (-(2 * α * x) + 2 * ℓ * (α' * y)) := by
        congr 1; rw [hx, hy]; ring
      calc Real.exp (2 * -(α * v / H) - 2 * (ℓ : ℝ) * -(α' * r / H')) *
            ∫ t in (1 : ℝ)..T, ‖(∑ p ∈ (Finset.Icc P' Q').filter (fun p : ℕ => p.Prime ∧
              Real.exp (r / H') ≤ p ∧ (p : ℝ) < Real.exp ((r + 1) / H')),
                f p * (p : ℂ) ^ (-(1 + t * Complex.I))) ^ ℓ *
              ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v / H))⌉₊ ⌊4 * X * Real.exp (-(v / H))⌋₊,
                β m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2
          ≤ Real.exp (-(2 * α * x) + 2 * ℓ * (α' * y)) *
              (Real.exp (2 * ℓ) * (ℓ.factorial : ℝ) ^ 2 * (8960 * Real.exp 15) * (T / X + 1)) := by
            rw [hexp]; exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
        _ = (Real.exp (-(2 * α * x) + 2 * ℓ * (α' * y)) * Real.exp (2 * ℓ) * (ℓ.factorial : ℝ) ^ 2 *
              (8960 * Real.exp 15)) * (T / X + 1) := by ring
        _ ≤ δ / (2 * cV ^ 2 * cR) * (T / X + 1) := by
            apply mul_le_mul_of_nonneg_right _ hB0
            rw [le_div_iff₀ hcVR]; linarith
  -- sum over `v`
  have hsum := Finset.sum_le_card_nsmul V _ (Rset.card * K) hper
  rw [nsmul_eq_mul] at hsum
  have hK0 : 0 ≤ K := by positivity
  have hV0 : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ Rset.card := Nat.cast_nonneg _
  calc 2 * (V.card : ℝ) * _ ≤ 2 * (V.card : ℝ) * (V.card * (Rset.card * K)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * (V.card : ℝ) ^ 2 * Rset.card * K := by ring
    _ ≤ 2 * cV ^ 2 * cR * K := by gcongr
    _ = δ * (T / X + 1) := by rw [hK]; field_simp

end OMA.T2

namespace OMA.T2

open Real

lemma pow_two_ge_cube (j : ℕ) (hj : 3 ≤ j) : j ^ 3 ≤ 2 ^ (4 * j - 4) := by
  rcases Nat.lt_or_ge j 4 with h | h
  · have : j = 3 := by omega
    subst this; norm_num
  · have h1 : j < 2 ^ j := Nat.lt_two_pow_self
    have h2 : j ^ 3 ≤ (2 ^ j) ^ 3 := Nat.pow_le_pow_left h1.le 3
    have h3 : (2 ^ j) ^ 3 = 2 ^ (3 * j) := by rw [← pow_mul]; ring_nf
    have h4 : 2 ^ (3 * j) ≤ 2 ^ (4 * j - 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- `(j-1)^{4j-4} L^{2j-3} ≥ j³ L / 8` -/
lemma key_low (j : ℕ) (hj : 2 ≤ j) (L : ℝ) (hL : 1 ≤ L) :
    (j : ℝ) ^ 3 * L / 8 ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * L ^ (2 * (j - 1) - 1) := by
  have hLp : L ≤ L ^ (2 * (j - 1) - 1) := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (2 * (j - 1) - 1) := pow_le_pow_right₀ hL (by omega)
  rcases Nat.lt_or_ge j 3 with h | h
  · have : j = 2 := by omega
    subst this; norm_num
  · have h1 : ((j : ℝ)) ^ 3 ≤ (2 : ℝ) ^ (4 * j - 4) := by exact_mod_cast pow_two_ge_cube j h
    have h2 : (2 : ℝ) ^ (4 * j - 4) ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) := by
      rw [show 4 * (j - 1) = 4 * j - 4 by omega]
      apply pow_le_pow_left₀ (by norm_num)
      have : 2 ≤ j - 1 := by omega
      exact_mod_cast this
    have h3 : (0 : ℝ) ≤ (j : ℝ) ^ 3 := by positivity
    calc (j : ℝ) ^ 3 * L / 8 ≤ (j : ℝ) ^ 3 * L := by nlinarith
      _ ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * L ^ (2 * (j - 1) - 1) :=
          mul_le_mul (h1.trans h2) hLp (by linarith) (by positivity)

/-- `(j/(j-1))^{4j-4} ≤ e^4` -/
lemma ratio_pow (j : ℕ) (hj : 2 ≤ j) :
    ((j : ℝ) / ((j - 1 : ℕ) : ℝ)) ^ (4 * (j - 1)) ≤ Real.exp 4 := by
  have hj1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - 1 by omega)
  have e : (j : ℝ) / ((j - 1 : ℕ) : ℝ) = 1 + 1 / ((j - 1 : ℕ) : ℝ) := by
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at hj1 ⊢
    have hne : (j : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [e]
  have h1 : 1 + 1 / ((j - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((j - 1 : ℕ) : ℝ)) := by
    have := Real.add_one_le_exp (1 / ((j - 1 : ℕ) : ℝ)); linarith
  calc (1 + 1 / ((j - 1 : ℕ) : ℝ)) ^ (4 * (j - 1)) ≤ Real.exp (1 / ((j - 1 : ℕ) : ℝ)) ^ (4 * (j - 1)) :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = Real.exp 4 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp

lemma le_exp_self' (z : ℝ) : z ≤ Real.exp z := by have := Real.add_one_le_exp z; linarith

lemma cV_bound (j : ℕ) (hj : 2 ≤ j) (L : ℝ) (hL : 1 ≤ L) :
    (j : ℝ) ^ 2 * Real.exp (L / 24) * ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j)) + 1 ≤
      Real.exp (10 * (j : ℝ) ^ 2 * L) := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : ∀ n : ℕ, (j : ℝ) ^ n ≤ Real.exp (n * j) := by
    intro n; rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) (le_exp_self' _) n
  have h2 : L ^ (2 * j) ≤ Real.exp ((2 * j : ℕ) * L) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) (le_exp_self' _) _
  have hprod : (j : ℝ) ^ 2 * Real.exp (L / 24) * ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j)) ≤
      Real.exp ((2 : ℕ) * j + L / 24 + (4 * j + 2 : ℕ) * j + (2 * j : ℕ) * L) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    have a1 := h1 2
    have a2 := h1 (4 * j + 2)
    calc (j : ℝ) ^ 2 * Real.exp (L / 24) * ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))
        ≤ Real.exp ((2 : ℕ) * j) * Real.exp (L / 24) * (Real.exp ((4 * j + 2 : ℕ) * j) * Real.exp ((2 * j : ℕ) * L)) := by
          gcongr
      _ = _ := by ring
  have hE : 1 ≤ Real.exp ((2 : ℕ) * j + L / 24 + (4 * j + 2 : ℕ) * j + (2 * j : ℕ) * L) :=
    Real.one_le_exp (by positivity)
  have hfin : 1 + ((2 : ℕ) * (j : ℝ) + L / 24 + (4 * j + 2 : ℕ) * j + (2 * j : ℕ) * L) ≤ 10 * (j : ℝ) ^ 2 * L := by
    push_cast
    have a1 : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 * L := by nlinarith
    have a2 : 2 * (j : ℝ) * L ≤ (j : ℝ) ^ 2 * L := by nlinarith
    have a3 : 2 * (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have a4 : 4 * L ≤ (j : ℝ) ^ 2 * L := by nlinarith
    nlinarith
  calc _ ≤ 2 * Real.exp ((2 : ℕ) * j + L / 24 + (4 * j + 2 : ℕ) * j + (2 * j : ℕ) * L) := by linarith
    _ ≤ Real.exp 1 * Real.exp ((2 : ℕ) * j + L / 24 + (4 * j + 2 : ℕ) * j + (2 * j : ℕ) * L) := by
        exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le
    _ = Real.exp (1 + ((2 : ℕ) * j + L / 24 + (4 * j + 2 : ℕ) * j + (2 * j : ℕ) * L)) := by
        rw [← Real.exp_add]
    _ ≤ Real.exp (10 * (j : ℝ) ^ 2 * L) := Real.exp_le_exp.mpr hfin

lemma log_le_two_sqrt (z : ℝ) (hz : 0 < z) : Real.log z ≤ 2 * Real.sqrt z := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hz)
  have h2 : Real.log z = 2 * Real.log (Real.sqrt z) := by
    rw [← Real.log_rpow (Real.sqrt_pos.mpr hz)]; congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hz.le]
  linarith

lemma aux_sqrt (L : ℝ) (hL : 10 ^ 9 ≤ L) : 960 * Real.sqrt L ≤ L / 12 ∧ Real.sqrt L ≤ L := by
  have h0 : (0 : ℝ) ≤ L := by linarith
  have s1 : (11520 : ℝ) ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) h0]; linarith
  have s2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt h0
  have s3 : 11520 * Real.sqrt L ≤ L := by
    have := mul_le_mul_of_nonneg_right s1 (Real.sqrt_nonneg L); linarith
  constructor
  · linarith
  · have : (1 : ℝ) ≤ Real.sqrt L := by linarith
    have := mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg L); linarith

lemma aux_t9 (j L : ℝ) (hj : 2 ≤ j) (hL : 10 ^ 9 ≤ L) :
    26 + 30 * j ^ 2 * L + 2 * (1 + (5 + 6 * j + 6 * Real.sqrt L)) + 1 + L + 4 * j ^ 2 ≤
      60 * j ^ 2 * L := by
  obtain ⟨_, hs⟩ := aux_sqrt L hL
  have hj2 : 4 ≤ j ^ 2 := by nlinarith
  have hjL : 4 * L ≤ j ^ 2 * L := mul_le_mul_of_nonneg_right hj2 (by linarith)
  have hjj : j ≤ j ^ 2 := by nlinarith
  have h1 : 12 * j ≤ j ^ 2 * L := by
    have := mul_le_mul_of_nonneg_left (show (12 : ℝ) ≤ L by linarith) (show (0:ℝ) ≤ j ^ 2 by positivity)
    nlinarith
  have h2 : 4 * j ^ 2 ≤ j ^ 2 * L := by
    have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ L by linarith) (show (0:ℝ) ≤ j ^ 2 by positivity)
    linarith
  linarith

lemma aux_t6 (j L aj : ℝ) (hj : 2 ≤ j) (hL : 10 ^ 9 ≤ L) (ha : j ^ 8 * L ^ 3 ≤ aj) :
    60 * j ^ 2 * L + 1 ≤ 3 * aj / (160 * j ^ 2) := by
  have hj0 : 0 < j := by linarith
  have hj4 : 16 ≤ j ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hj 4; norm_num at this; linarith
  have hL2 : 10 ^ 18 ≤ L ^ 2 := by nlinarith
  have A : 9760 ≤ 3 * j ^ 4 * L ^ 2 := by nlinarith
  have hjL : 0 ≤ j ^ 2 * L := by positivity
  have B : 9760 * (j ^ 2 * L) ≤ 3 * j ^ 4 * L ^ 2 * (j ^ 2 * L) := mul_le_mul_of_nonneg_right A hjL
  have C : 1 ≤ j ^ 2 * L := by nlinarith
  have D : 3 * j ^ 6 * L ^ 3 / 160 ≤ 3 * aj / (160 * j ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : j ^ 8 * L ^ 3 * 3 * 160 ≤ aj * 3 * 160 := by nlinarith
    nlinarith
  have E : 3 * j ^ 4 * L ^ 2 * (j ^ 2 * L) = 3 * j ^ 6 * L ^ 3 := by ring
  linarith

lemma aux_C1 (j L Λ aj' : ℝ) (hj : 2 ≤ j) (hL : 10 ^ 9 ≤ L) (hΛ : Λ ≤ 5 + 6 * j + 6 * Real.sqrt L)
    (hΛ0 : 0 ≤ Λ) (ha : j ^ 3 * L / 8 ≤ aj') : 4 * (1 + Λ) / aj' ≤ 1 / (40 * j * (j - 1)) := by
  obtain ⟨hs, _⟩ := aux_sqrt L hL
  have hj0 : 0 < j := by linarith
  have hjj : 0 < 40 * j * (j - 1) := by nlinarith
  have ha0 : 0 < aj' := lt_of_lt_of_le (by positivity) ha
  rw [div_le_div_iff₀ ha0 hjj, one_mul]
  -- `4(1+Λ) · 40 j (j-1) ≤ 160 j² (6 + 6j + 6√L) ≤ j³ L / 8`
  have h1 : 4 * (1 + Λ) * (40 * j * (j - 1)) ≤ 160 * j ^ 2 * (6 + 6 * j + 6 * Real.sqrt L) := by
    have a : 1 + Λ ≤ 6 + 6 * j + 6 * Real.sqrt L := by linarith
    have b : 40 * j * (j - 1) ≤ 40 * j ^ 2 := by nlinarith
    have c : 0 ≤ 1 + Λ := by linarith
    calc 4 * (1 + Λ) * (40 * j * (j - 1)) ≤ 4 * (1 + Λ) * (40 * j ^ 2) :=
          mul_le_mul_of_nonneg_left b (by linarith)
      _ ≤ 4 * (6 + 6 * j + 6 * Real.sqrt L) * (40 * j ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 160 * j ^ 2 * (6 + 6 * j + 6 * Real.sqrt L) := by ring
  have h2 : 160 * (6 + 6 * j + 6 * Real.sqrt L) ≤ j * L / 8 := by
    have a : 960 ≤ j * L / 24 := by nlinarith
    have b : 960 * j ≤ j * L / 24 := by nlinarith
    have c : 960 * Real.sqrt L ≤ j * L / 24 := by
      have : L / 12 ≤ j * L / 24 := by nlinarith
      linarith
    linarith
  have h3 : 160 * j ^ 2 * (6 + 6 * j + 6 * Real.sqrt L) ≤ j ^ 3 * L / 8 := by
    have := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ j ^ 2 by positivity)
    nlinarith
  linarith

set_option maxHeartbeats 4000000 in
/-- the parameter arithmetic of Matomäki–Radziwiłł §8.2 -/
lemma arith_T2 (ε : ℝ) (hε : 0 < ε) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ j : ℕ, 2 ≤ j →
    ∀ x y : ℝ, ∀ ℓ : ℕ,
    (j : ℝ) ^ (4 * j) * L ^ (2 * j - 1) - 2 ≤ x → x ≤ (j : ℝ) ^ (4 * j + 2) * L ^ (2 * j) →
    ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * L ^ (2 * (j - 1) - 1) - 3 ≤ y →
    y ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) * L ^ (2 * (j - 1)) →
    x / y ≤ ℓ → (ℓ : ℝ) ≤ x / y + 1 →
    2 * ((j : ℝ) ^ 2 * Real.exp (L / 24) * ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j)) + 1) ^ 2 *
      (((j - 1 : ℕ) : ℝ) ^ 2 * Real.exp (L / 24) *
        (((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) * L ^ (2 * (j - 1))) + 1) *
      (Real.exp (-(2 * (1 / 4 - (1 + 1 / (2 * (j : ℝ))) / 20) * x) +
          2 * ℓ * ((1 / 4 - (1 + 1 / (2 * ((j - 1 : ℕ) : ℝ))) / 20) * y)) *
        Real.exp (2 * ℓ) * (ℓ.factorial : ℝ) ^ 2 * (8960 * Real.exp 15)) ≤ ε / (4 * (j : ℝ) ^ 2) := by
  refine ⟨max (10 ^ 9) (|Real.log ε| + 1), by norm_num, ?_⟩
  intro L hL j hj x y ℓ hx1 hx2 hy1 hy2 hl1 hl2
  have hL9 : (10 : ℝ) ^ 9 ≤ L := le_trans (le_max_left _ _) hL
  have hLe : |Real.log ε| + 1 ≤ L := le_trans (le_max_right _ _) hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  set jm : ℝ := ((j - 1 : ℕ) : ℝ) with hjm
  have hjm1 : (1 : ℝ) ≤ jm := by rw [hjm]; exact_mod_cast (show 1 ≤ j - 1 by omega)
  have hjmj : jm ≤ j := by rw [hjm]; exact_mod_cast (show j - 1 ≤ j by omega)
  have hjm_eq : jm = (j : ℝ) - 1 := by rw [hjm, Nat.cast_sub (by omega)]; simp
  set aj : ℝ := (j : ℝ) ^ (4 * j) * L ^ (2 * j - 1) with haj
  set aj' : ℝ := jm ^ (4 * (j - 1)) * L ^ (2 * (j - 1) - 1) with haj'
  have hkey : (j : ℝ) ^ 3 * L / 8 ≤ aj' := key_low j hj L hL1
  have hj3 : (8 : ℝ) ≤ (j : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hj' 3
    norm_num at this; linarith
  have haj'L : L ≤ aj' := by
    have := mul_le_mul_of_nonneg_right hj3 (by linarith : (0:ℝ) ≤ L)
    linarith
  have hy0 : aj' / 2 ≤ y := by linarith
  have hypos : 0 < y := by linarith
  -- `aj` is large
  have hajL : (j : ℝ) ^ 8 * L ^ 3 ≤ aj := by
    rw [haj]
    exact mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) (pow_le_pow_right₀ hL1 (by omega))
      (by positivity) (by positivity)
  have hj8 : (256 : ℝ) ≤ (j : ℝ) ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hj' 8
    norm_num at this; linarith
  have hL3 : L ≤ L ^ 3 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hajL' : L ≤ aj := by
    have : L ^ 3 ≤ (j : ℝ) ^ 8 * L ^ 3 := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have hxpos : 0 < x := by linarith
  have hl0 : 0 < (ℓ : ℝ) := lt_of_lt_of_le (div_pos hxpos hypos) hl1
  have hl1' : 1 ≤ ℓ := by exact_mod_cast hl0
  -- `ℓ ≤ 112 j⁶ L³`
  have hbj : (j : ℝ) ^ (4 * j + 2) * L ^ (2 * j) = (j : ℝ) ^ 6 * L ^ 3 * ((j : ℝ) ^ (4 * (j - 1)) * L ^ (2 * (j - 1) - 1)) := by
    have e1 : (j : ℝ) ^ (4 * j + 2) = (j : ℝ) ^ 6 * (j : ℝ) ^ (4 * (j - 1)) := by
      rw [← pow_add]; congr 1; omega
    have e2 : L ^ (2 * j) = L ^ 3 * L ^ (2 * (j - 1) - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e1, e2]; ring
  have hratio : (j : ℝ) ^ (4 * (j - 1)) * L ^ (2 * (j - 1) - 1) ≤ Real.exp 4 * aj' := by
    have h := ratio_pow j hj
    rw [div_pow, div_le_iff₀ (by positivity)] at h
    calc (j : ℝ) ^ (4 * (j - 1)) * L ^ (2 * (j - 1) - 1)
        ≤ Real.exp 4 * jm ^ (4 * (j - 1)) * L ^ (2 * (j - 1) - 1) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = Real.exp 4 * aj' := by rw [haj']; ring
  have he4 : Real.exp 4 ≤ 55 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have h3 : Real.exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 4
    norm_num at h3; linarith
  have hxy : x / y ≤ 110 * (j : ℝ) ^ 6 * L ^ 3 := by
    rw [div_le_iff₀ hypos]
    have h1 : x ≤ (j : ℝ) ^ 6 * L ^ 3 * (Real.exp 4 * aj') := by
      rw [hbj] at hx2
      exact hx2.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
    have h2 : (j : ℝ) ^ 6 * L ^ 3 * (Real.exp 4 * aj') ≤ (j : ℝ) ^ 6 * L ^ 3 * (55 * (2 * y)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul he4 (by linarith) (by linarith) (by norm_num)
    nlinarith
  have hlmax : (ℓ : ℝ) ≤ 112 * (j : ℝ) ^ 6 * L ^ 3 := by
    have : (1 : ℝ) ≤ (j : ℝ) ^ 6 * L ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (one_le_pow₀ hL1)
    linarith
  set Λ : ℝ := Real.log (112 * (j : ℝ) ^ 6 * L ^ 3) with hΛ
  have hlogl : Real.log ℓ ≤ Λ := Real.log_le_log hl0 hlmax
  have hΛ0 : 0 ≤ Λ := by
    have a1 : (1 : ℝ) ≤ (j : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    have a2 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL1
    have a3 : (1 : ℝ) ≤ 112 * (j : ℝ) ^ 6 * L ^ 3 := by nlinarith
    exact Real.log_nonneg a3
  have hΛbd : Λ ≤ 5 + 6 * j + 6 * Real.sqrt L := by
    rw [hΛ, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    have a1 : Real.log 112 ≤ 5 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.add_one_le_exp 5
      have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      have h6 := Real.exp_one_gt_d9
      have h7 : (2.7182818283 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h6.le 5
      norm_num at h7; linarith
    have a2 : Real.log j ≤ j := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have a3 := log_le_two_sqrt L (by linarith)
    push_cast; nlinarith
  -- the factorial
  have hfact : (ℓ.factorial : ℝ) ^ 2 ≤ Real.exp (2 * ℓ * Λ) := by
    have h1 : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by exact_mod_cast Nat.factorial_le_pow ℓ
    have h2 : (ℓ : ℝ) ^ ℓ = Real.exp (ℓ * Real.log ℓ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hl0]; ring_nf
    calc (ℓ.factorial : ℝ) ^ 2 ≤ ((ℓ : ℝ) ^ ℓ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 * (ℓ * Real.log ℓ)) := by rw [h2, sq, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (2 * ℓ * Λ) := by
          apply Real.exp_le_exp.mpr; nlinarith
  -- the exponent
  set α := 1 / 4 - (1 + 1 / (2 * (j : ℝ))) / 20 with hα
  set α' := 1 / 4 - (1 + 1 / (2 * jm)) / 20 with hα'
  have hαdiff : 2 * α - 2 * α' = 1 / (20 * j * (j - 1)) := by
    rw [hα, hα', hjm_eq]
    have : (j : ℝ) - 1 ≠ 0 := by linarith
    have : (j : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have hα'0 : 0 ≤ α' := by
    rw [hα']; have : 1 / (2 * jm) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hα'1 : α' ≤ 1 / 4 := by rw [hα']; have : 0 ≤ 1 / (2 * jm) := by positivity
                               linarith
  have hly : (ℓ : ℝ) * y ≤ x + y := by
    have := mul_le_mul_of_nonneg_right hl2 hypos.le
    rw [add_mul, div_mul_cancel₀ _ hypos.ne', one_mul] at this; exact this
  have hE : -(2 * α * x) + 2 * ℓ * (α' * y) ≤ -(x / (20 * j * (j - 1))) + y / 2 := by
    have h1 : 2 * ℓ * (α' * y) ≤ 2 * α' * (x + y) := by nlinarith
    have h2 : 2 * α' * y ≤ y / 2 := by nlinarith
    have h3 : x / (20 * j * (j - 1)) = (2 * α - 2 * α') * x := by rw [hαdiff]; ring
    nlinarith
  -- the prefactors
  have hcV := cV_bound j hj L hL1
  have hcR : jm ^ 2 * Real.exp (L / 24) * (jm ^ (4 * (j - 1) + 2) * L ^ (2 * (j - 1))) + 1 ≤
      Real.exp (10 * (j : ℝ) ^ 2 * L) := by
    refine le_trans ?_ hcV
    have a1 : jm ^ 2 ≤ (j : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hjmj 2
    have a2 : jm ^ (4 * (j - 1) + 2) ≤ (j : ℝ) ^ (4 * j + 2) :=
      (pow_le_pow_left₀ (by linarith) hjmj _).trans (pow_le_pow_right₀ (by linarith) (by omega))
    have a3 : L ^ (2 * (j - 1)) ≤ L ^ (2 * j) := pow_le_pow_right₀ hL1 (by omega)
    have : jm ^ 2 * Real.exp (L / 24) * (jm ^ (4 * (j - 1) + 2) * L ^ (2 * (j - 1))) ≤
        (j : ℝ) ^ 2 * Real.exp (L / 24) * ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j)) := by gcongr
    linarith
  have hK0 : 8960 * Real.exp 15 ≤ Real.exp 25 := by
    have h1 : Real.exp 25 = Real.exp 10 * Real.exp 15 := by rw [← Real.exp_add]; norm_num
    rw [h1]; apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have h2 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    have h3 := Real.exp_one_gt_d9
    have h4 : (2.7182818283 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h3.le 10
    norm_num at h4; linarith
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  -- the exponent, bounded
  have hC1 : 4 * (1 + Λ) / aj' ≤ 1 / (40 * j * (j - 1)) := aux_C1 (j : ℝ) L Λ aj' hj' hL9 hΛbd hΛ0 hkey
  have hbj' : jm ^ (4 * (j - 1) + 2) * L ^ (2 * (j - 1)) ≤ aj / ((j : ℝ) ^ 2 * L) := by
    rw [le_div_iff₀ (by positivity), haj]
    have a1 : jm ^ (4 * (j - 1) + 2) ≤ (j : ℝ) ^ (4 * j - 2) :=
      (pow_le_pow_left₀ (by linarith) hjmj _).trans (le_of_eq (by congr 1; omega))
    have e1 : (j : ℝ) ^ (4 * j) = (j : ℝ) ^ (4 * j - 2) * (j : ℝ) ^ 2 := by rw [← pow_add]; congr 1; omega
    have e2 : L ^ (2 * j - 1) = L ^ (2 * (j - 1)) * L := by
      rw [← pow_succ]; congr 1; omega
    rw [e1, e2]
    have : jm ^ (4 * (j - 1) + 2) * L ^ (2 * (j - 1)) * ((j : ℝ) ^ 2 * L) ≤
        (j : ℝ) ^ (4 * j - 2) * L ^ (2 * (j - 1)) * ((j : ℝ) ^ 2 * L) := by gcongr
    linarith
  have hΘ : 26 + 30 * (j : ℝ) ^ 2 * L + (-(2 * α * x) + 2 * ℓ * (α' * y)) + 2 * ℓ * (1 + Λ) ≤
      Real.log (ε / (4 * (j : ℝ) ^ 2)) := by
    have hjj : (0 : ℝ) < 20 * j * (j - 1) := by nlinarith
    have t1 : 2 * ℓ * (1 + Λ) ≤ x * (4 * (1 + Λ) / aj') + 2 * (1 + Λ) := by
      have h1 : (ℓ : ℝ) ≤ 2 * x / aj' + 1 := by
        refine hl2.trans ?_
        have : x / y ≤ 2 * x / aj' := by
          rw [div_le_div_iff₀ hypos (by linarith)]; nlinarith
        linarith
      have : 2 * ℓ * (1 + Λ) ≤ 2 * (2 * x / aj' + 1) * (1 + Λ) := by gcongr
      calc _ ≤ 2 * (2 * x / aj' + 1) * (1 + Λ) := this
        _ = x * (4 * (1 + Λ) / aj') + 2 * (1 + Λ) := by field_simp; ring
    have t2 : x * (4 * (1 + Λ) / aj') ≤ x / (40 * j * (j - 1)) := by
      have := mul_le_mul_of_nonneg_left hC1 hxpos.le
      calc _ ≤ x * (1 / (40 * j * (j - 1))) := this
        _ = _ := by ring
    have t3 : x / (40 * j * (j - 1)) ≤ x / (20 * j * (j - 1)) - x / (40 * (j : ℝ) ^ 2) := by
      have e : x / (20 * j * (j - 1)) - x / (40 * j * (j - 1)) = x / (40 * j * (j - 1)) := by
        field_simp; ring
      have : x / (40 * (j : ℝ) ^ 2) ≤ x / (40 * j * (j - 1)) := by
        apply div_le_div_of_nonneg_left hxpos.le (by nlinarith); nlinarith
      linarith
    have t4 : y / 2 ≤ aj / (160 * (j : ℝ) ^ 2) := by
      have h1 : aj / ((j : ℝ) ^ 2 * L) ≤ aj / (80 * (j : ℝ) ^ 2) := by
        apply div_le_div_of_nonneg_left (by linarith) (by positivity); nlinarith
      have : y ≤ aj / (80 * (j : ℝ) ^ 2) := hy2.trans (hbj'.trans h1)
      have e : aj / (80 * (j : ℝ) ^ 2) / 2 = aj / (160 * (j : ℝ) ^ 2) := by field_simp; ring
      linarith
    have t5 : x / (40 * (j : ℝ) ^ 2) ≥ (aj - 2) / (40 * (j : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hx1 (by positivity)
    have t6 : 3 * aj / (160 * (j : ℝ) ^ 2) ≥ 60 * (j : ℝ) ^ 2 * L + 1 := aux_t6 (j : ℝ) L aj hj' hL9 hajL
    have t7 : Real.log (ε / (4 * (j : ℝ) ^ 2)) ≥ -L - 4 * (j : ℝ) ^ 2 := by
      rw [Real.log_div hε.ne' (by positivity)]
      have h1 : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
      have h2 : Real.log (4 * (j : ℝ) ^ 2) ≤ 4 * (j : ℝ) ^ 2 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      linarith
    have t8 : (2 : ℝ) / (40 * (j : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have t9 := aux_t9 (j : ℝ) L hj' hL9
    have hsplit : (aj - 2) / (40 * (j : ℝ) ^ 2) = aj / (40 * (j : ℝ) ^ 2) - 2 / (40 * (j : ℝ) ^ 2) := by ring
    have hsplit2 : aj / (40 * (j : ℝ) ^ 2) - aj / (160 * (j : ℝ) ^ 2) = 3 * aj / (160 * (j : ℝ) ^ 2) := by
      field_simp; ring
    linarith [hE, t1, t2, t3, t4, t5, t6, t7, t8, t9, hΛbd]
  -- assemble
  have hprod : 2 * ((j : ℝ) ^ 2 * Real.exp (L / 24) * ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j)) + 1) ^ 2 *
      (jm ^ 2 * Real.exp (L / 24) * (jm ^ (4 * (j - 1) + 2) * L ^ (2 * (j - 1))) + 1) *
      (Real.exp (-(2 * α * x) + 2 * ℓ * (α' * y)) * Real.exp (2 * ℓ) * (ℓ.factorial : ℝ) ^ 2 *
        (8960 * Real.exp 15)) ≤
      Real.exp 1 * Real.exp (10 * (j : ℝ) ^ 2 * L) ^ 2 * Real.exp (10 * (j : ℝ) ^ 2 * L) *
        (Real.exp (-(2 * α * x) + 2 * ℓ * (α' * y)) * Real.exp (2 * ℓ) * Real.exp (2 * ℓ * Λ) * Real.exp 25) := by
    gcongr
  have hexp : Real.exp 1 * Real.exp (10 * (j : ℝ) ^ 2 * L) ^ 2 * Real.exp (10 * (j : ℝ) ^ 2 * L) *
      (Real.exp (-(2 * α * x) + 2 * ℓ * (α' * y)) * Real.exp (2 * ℓ) * Real.exp (2 * ℓ * Λ) * Real.exp 25) =
      Real.exp (26 + 30 * (j : ℝ) ^ 2 * L + (-(2 * α * x) + 2 * ℓ * (α' * y)) + 2 * ℓ * (1 + Λ)) := by
    simp only [sq, ← Real.exp_add]; congr 1; ring
  refine hprod.trans (le_of_eq_of_le hexp ?_)
  calc Real.exp (26 + 30 * (j : ℝ) ^ 2 * L + (-(2 * α * x) + 2 * ℓ * (α' * y)) + 2 * ℓ * (1 + Λ))
      ≤ Real.exp (Real.log (ε / (4 * (j : ℝ) ^ 2))) := Real.exp_le_exp.mpr hΘ
    _ = ε / (4 * (j : ℝ) ^ 2) := Real.exp_log (by positivity)

lemma floor_exp_lt (a b : ℝ) (ha : 0 ≤ a) (hab : a + 1 ≤ b) : ⌊Real.exp a⌋₊ < ⌊Real.exp b⌋₊ := by
  have h1 : Real.exp a + 1 ≤ Real.exp b := by
    have e1 : Real.exp (a + 1) = Real.exp a * Real.exp 1 := Real.exp_add _ _
    have e2 := Real.exp_one_gt_d9
    have e3 : 1 ≤ Real.exp a := Real.one_le_exp ha
    have e4 := Real.exp_le_exp.mpr hab
    nlinarith
  have := Nat.floor_le (Real.exp_pos a).le
  apply Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
  apply Nat.le_floor
  push_cast; linarith

/-- the intervals are separated: `Q_i < P_j` for `i < j` -/
lemma interval_sep (L : ℝ) (hL : 2 ≤ L) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    ⌊Real.exp ((i : ℝ) ^ (4 * i + 2) * L ^ (2 * i))⌋₊ < ⌊Real.exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊ := by
  apply floor_exp_lt _ _ (by positivity)
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (i : ℝ) ≤ j := by exact_mod_cast hij.le
  have h1 : (i : ℝ) ^ (4 * i + 2) ≤ (j : ℝ) ^ (4 * j) :=
    (pow_le_pow_left₀ (by linarith) hj' _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have h2 : L ^ (2 * i) * L ≤ L ^ (2 * j - 1) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : (1 : ℝ) ≤ (i : ℝ) ^ (4 * i + 2) * L ^ (2 * i) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hi') (one_le_pow₀ (by linarith))
  have h4 : (i : ℝ) ^ (4 * i + 2) * (L ^ (2 * i) * L) ≤ (j : ℝ) ^ (4 * j) * L ^ (2 * j - 1) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  nlinarith

/-- `Q_i` increases with `i` -/
lemma Q_mono (L : ℝ) (hL : 1 ≤ L) (i i' : ℕ) (hi : 1 ≤ i) (hii : i ≤ i') :
    ⌊Real.exp ((i : ℝ) ^ (4 * i + 2) * L ^ (2 * i))⌋₊ ≤ ⌊Real.exp ((i' : ℝ) ^ (4 * i' + 2) * L ^ (2 * i'))⌋₊ := by
  apply Nat.floor_le_floor; apply Real.exp_le_exp.mpr
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h : (i : ℝ) ≤ i' := by exact_mod_cast hii
  exact mul_le_mul ((pow_le_pow_left₀ (by linarith) h _).trans (pow_le_pow_right₀ (by linarith) (by omega)))
    (pow_le_pow_right₀ hL (by omega)) (by positivity) (by positivity)

lemma mem_I (L : ℝ) (hL : 1 ≤ L) (Y j : ℕ) (hj1 : 1 ≤ j)
    (hjI : j ≤ (((List.range' 1 Y).map fun i : ℕ =>
      (⌊Real.exp ((i : ℝ) ^ (4 * i) * L ^ (2 * i - 1))⌋₊, ⌊Real.exp ((i : ℝ) ^ (4 * i + 2) * L ^ (2 * i))⌋₊)).filter
        (fun pr : ℕ × ℕ => 2 * Real.log pr.2 ^ 2 ≤ Real.log Y)).length) :
    (⌊Real.exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊, ⌊Real.exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊) ∈
      ((List.range' 1 Y).map fun i : ℕ =>
      (⌊Real.exp ((i : ℝ) ^ (4 * i) * L ^ (2 * i - 1))⌋₊, ⌊Real.exp ((i : ℝ) ^ (4 * i + 2) * L ^ (2 * i))⌋₊)).filter
        (fun pr : ℕ × ℕ => 2 * Real.log pr.2 ^ 2 ≤ Real.log Y) := by
  set g : ℕ → ℕ × ℕ := fun i =>
      (⌊Real.exp ((i : ℝ) ^ (4 * i) * L ^ (2 * i - 1))⌋₊, ⌊Real.exp ((i : ℝ) ^ (4 * i + 2) * L ^ (2 * i))⌋₊) with hg
  set cnd : ℕ × ℕ → Bool := fun pr => decide (2 * Real.log (pr.2 : ℝ) ^ 2 ≤ Real.log Y) with hcnd
  have hlen : ((List.range' 1 Y).map g).filter cnd = ((List.range' 1 Y).filter (cnd ∘ g)).map g := by
    rw [List.filter_map]
  have hjY : j ≤ Y := by
    have h1 := List.length_filter_le cnd ((List.range' 1 Y).map g)
    rw [List.length_map, List.length_range'] at h1
    omega
  by_cases hc : cnd (g j) = true
  · rw [List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨j, List.mem_range'_1.mpr ⟨hj1, by omega⟩, rfl⟩, hc⟩
  · exfalso
    -- every index `i ≥ j` fails the condition
    have hmono : ∀ i, j ≤ i → cnd (g i) = false := by
      intro i hi
      by_contra hci
      apply hc
      simp only [hcnd, hg, decide_eq_true_eq, Bool.not_eq_false] at hci ⊢
      have hQ := Q_mono L hL j i hj1 hi
      have hQ1 : (1 : ℝ) ≤ ⌊Real.exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊ := by
        have : 1 ≤ ⌊Real.exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊ :=
          Nat.le_floor (by push_cast; exact Real.one_le_exp (by positivity))
        exact_mod_cast this
      have hl0 := Real.log_nonneg hQ1
      have hl : Real.log (⌊Real.exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊ : ℝ) ≤
          Real.log (⌊Real.exp ((i : ℝ) ^ (4 * i + 2) * L ^ (2 * i))⌋₊ : ℝ) :=
        Real.log_le_log (by linarith) (by exact_mod_cast hQ)
      nlinarith
    set l' := (List.range' 1 Y).filter (cnd ∘ g) with hl'
    have hnd : l'.Nodup := List.Nodup.filter _ List.nodup_range'
    have hsub : l'.toFinset ⊆ Finset.Icc 1 (j - 1) := by
      intro i hi
      rw [List.mem_toFinset, hl', List.mem_filter] at hi
      have h1 := (List.mem_range'_1.mp hi.1).1
      have h2 : i < j := by
        by_contra hge; push Not at hge
        have := hmono i hge
        simp only [Function.comp] at hi
        rw [this] at hi; exact absurd hi.2 (by simp)
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    have hcard : l'.length ≤ j - 1 := by
      rw [← List.toFinset_card_of_nodup hnd]
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this; omega
    rw [hlen, List.length_map] at hjI
    omega

end OMA.T2

namespace OMA.T2

open Finset Filter Real MeasureTheory

lemma ev_log_sqrt (K : ℝ) (hK : 0 < K) : ∀ᶠ Y : ℕ in atTop, K * Real.log Y ≤ Real.sqrt Y := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show (0 : ℝ) < 1 / K by positivity)
  have h2 := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [h2] with Y hY
  obtain ⟨hY, hY1⟩ := hY
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hY1),
    abs_of_nonneg (by positivity), ← Real.sqrt_eq_rpow] at hY
  calc K * Real.log Y ≤ K * (1 / K * Real.sqrt Y) := mul_le_mul_of_nonneg_left hY hK.le
    _ = Real.sqrt Y := by field_simp

set_option maxHeartbeats 8000000 in
theorem T2_holds :
  ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n, Nat.Coprime m n → f (m * n) = f m * f n) → (∀ n, ‖f n‖ ≤ 1) →
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ᶠ Y : ℕ in atTop,
    let I : List (ℕ × ℕ) := ((List.range' 1 Y).map fun j : ℕ =>
      (⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊, ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊)).filter
        (fun pr => 2 * log pr.2 ^ 2 ≤ log Y)
    let c : ℕ → ℝ → Prop := fun k t => ∀ v : ℕ, (v : ℝ) ≤ k ^ 2 * exp (L / 24) *
        log ⌊exp ((k : ℝ) ^ (4 * k + 2) * L ^ (2 * k))⌋₊ →
      ‖∑ p ∈ (Finset.Icc ⌊exp ((k : ℝ) ^ (4 * k) * L ^ (2 * k - 1))⌋₊
          ⌊exp ((k : ℝ) ^ (4 * k + 2) * L ^ (2 * k))⌋₊).filter (fun p : ℕ => p.Prime ∧
            exp (v / (k ^ 2 * exp (L / 24))) ≤ p ∧ (p : ℝ) < exp ((v + 1) / (k ^ 2 * exp (L / 24)))),
        f p * (p : ℂ) ^ (-(1 + t * Complex.I))‖ ≤
        exp (-((1 / 4 - (1 + 1 / (2 * k)) / 20) * v / (k ^ 2 * exp (L / 24))))
    ∀ X : ℕ, sqrt Y ≤ X → X ≤ Y → ∀ T : ℝ, 1 ≤ T → ∀ j : ℕ, 2 ≤ j → j ≤ I.length →
      ∫ t in (1 : ℝ)..T, Set.indicator {t : ℝ | c j t ∧ ¬ c (j - 1) t} (fun t : ℝ =>
        ‖∑ m ∈ Finset.Icc X (4 * X), (if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m)
          then f m else 0) * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t ≤ ε * (T / X + 1) / j ^ 2 := by
  intro f hf1 hfm hfb ε hε
  obtain ⟨L₁, hL₁1, hL₁⟩ := arith_T2 ε hε
  refine ⟨max (max L₁ (10 ^ 9)) (4 * 12320 * 1048 / ε), fun L hL => ?_⟩
  have hLa : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL9 : (10 : ℝ) ^ 9 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLe : 4 * 12320 * 1048 / ε ≤ L := le_trans (le_max_right _ _) hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  filter_upwards [ev_log_sqrt (394240 / ε) (by positivity)] with Y hY
  dsimp only
  intro X hX1 hX2 T hT j hj2 hjI
  have harith := hL₁ L hLa j hj2
  have hmem := mem_I L hL1 Y j (by omega) hjI
  set Il := ((List.range' 1 Y).map fun j : ℕ =>
      (⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊, ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊)).filter
        (fun pr : ℕ × ℕ => 2 * log (pr.2 : ℝ) ^ 2 ≤ log (Y : ℝ)) with hIl
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hj1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - 1 by omega)
  -- sizes of the level-`j` and level-`(j-1)` parameters
  have hajL : (j : ℝ) ^ 8 * L ^ 3 ≤ (j : ℝ) ^ (4 * j) * L ^ (2 * j - 1) :=
    mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) (pow_le_pow_right₀ hL1 (by omega))
      (by positivity) (by positivity)
  have hj8 : (256 : ℝ) ≤ (j : ℝ) ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hj' 8
    norm_num at this; linarith
  have hL3 : L ≤ L ^ 3 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hj2L : (j : ℝ) ^ 2 * L ≤ (j : ℝ) ^ (4 * j) * L ^ (2 * j - 1) := by
    have a1 : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have a2 : (j : ℝ) ^ 2 * L ≤ (j : ℝ) ^ 8 * L ^ 3 := mul_le_mul a1 hL3 (by linarith) (by positivity)
    linarith
  have haj1 : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) * L ^ (2 * j - 1) := by nlinarith
  have hbj : (j : ℝ) ^ (4 * j) * L ^ (2 * j - 1) ≤ (j : ℝ) ^ (4 * j + 2) * L ^ (2 * j) :=
    mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) (pow_le_pow_right₀ hL1 (by omega))
      (by positivity) (by positivity)
  have hkey := key_low j hj2 L hL1
  have hj3 : (8 : ℝ) ≤ (j : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hj' 3
    norm_num at this; linarith
  have haj'L : L ≤ ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * L ^ (2 * (j - 1) - 1) := by
    have := mul_le_mul_of_nonneg_right hj3 (by linarith : (0:ℝ) ≤ L)
    linarith
  have hbj' : ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * L ^ (2 * (j - 1) - 1) ≤
      ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) * L ^ (2 * (j - 1)) :=
    mul_le_mul (pow_le_pow_right₀ hj1 (by omega)) (pow_le_pow_right₀ hL1 (by omega))
      (by positivity) (by positivity)
  set aj : ℝ := (j : ℝ) ^ (4 * j) * L ^ (2 * j - 1) with haj
  set bj : ℝ := (j : ℝ) ^ (4 * j + 2) * L ^ (2 * j) with hbjd
  set aj' : ℝ := ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1)) * L ^ (2 * (j - 1) - 1) with haj'
  set bj' : ℝ := ((j - 1 : ℕ) : ℝ) ^ (4 * (j - 1) + 2) * L ^ (2 * (j - 1)) with hbj'd
  set P : ℕ := ⌊exp aj⌋₊ with hP
  set Q : ℕ := ⌊exp bj⌋₊ with hQ
  set P' : ℕ := ⌊exp aj'⌋₊ with hP'
  set Q' : ℕ := ⌊exp bj'⌋₊ with hQ'
  set H : ℝ := (j : ℝ) ^ 2 * exp (L / 24) with hH
  set H' : ℝ := ((j - 1 : ℕ) : ℝ) ^ 2 * exp (L / 24) with hH'
  set α : ℝ := 1 / 4 - (1 + 1 / (2 * (j : ℝ))) / 20 with hα
  set α' : ℝ := 1 / 4 - (1 + 1 / (2 * ((j - 1 : ℕ) : ℝ))) / 20 with hα'
  -- floors
  have hPge : exp (aj - 1) ≤ (P : ℝ) := floor_exp_ge' aj haj1
  have hP'ge : exp (aj' - 1) ≤ (P' : ℝ) := floor_exp_ge' aj' (by linarith)
  have hQge : exp (bj - 1) ≤ (Q : ℝ) := floor_exp_ge' bj (by linarith)
  have hQ'ge : exp (bj' - 1) ≤ (Q' : ℝ) := floor_exp_ge' bj' (by linarith)
  have hexpge : ∀ z : ℝ, z ≤ exp (z - 1) := fun z => by have := Real.add_one_le_exp (z - 1); linarith
  have hPpos : (0 : ℝ) < P := lt_of_lt_of_le (Real.exp_pos _) hPge
  have hP'pos : (0 : ℝ) < P' := lt_of_lt_of_le (Real.exp_pos _) hP'ge
  have hQ1r : (1 : ℝ) ≤ Q := le_trans (Real.one_le_exp (by linarith)) hQge
  have hQ'1r : (1 : ℝ) ≤ Q' := le_trans (Real.one_le_exp (by linarith)) hQ'ge
  have hlogP : aj - 1 ≤ log (P : ℝ) := by rw [Real.le_log_iff_exp_le hPpos]; exact hPge
  have hlogP' : aj' - 1 ≤ log (P' : ℝ) := by rw [Real.le_log_iff_exp_le hP'pos]; exact hP'ge
  have hlogQ : log (Q : ℝ) ≤ bj := by
    rw [Real.log_le_iff_le_exp (by linarith)]; exact Nat.floor_le (Real.exp_pos _).le
  have hlogQ' : log (Q' : ℝ) ≤ bj' := by
    rw [Real.log_le_iff_le_exp (by linarith)]; exact Nat.floor_le (Real.exp_pos _).le
  have hlogQge : bj - 1 ≤ log (Q : ℝ) := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hQge
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ P := le_trans (Real.one_le_exp (by linarith)) hPge
    exact_mod_cast this
  have hP'100 : 100 ≤ P' := by
    have : (100 : ℝ) ≤ P' := le_trans (by linarith) ((hexpge aj').trans hP'ge)
    exact_mod_cast this
  have hQ1 : 1 ≤ Q := by exact_mod_cast hQ1r
  have hQ'1 : 1 ≤ Q' := by exact_mod_cast hQ'1r
  have hH1 : 1 ≤ H := one_le_mul_of_one_le_of_one_le (by nlinarith) (Real.one_le_exp (by linarith))
  have hH'1 : 1 ≤ H' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj1) (Real.one_le_exp (by linarith))
  -- `X` is large
  have hfilt : 2 * log (Q : ℝ) ^ 2 ≤ log (Y : ℝ) := by
    have := (List.mem_filter.mp hmem).2
    simpa using this
  have hjQ : (j : ℝ) ≤ log (Q : ℝ) := by
    have : (j : ℝ) + 1 ≤ bj := by
      have a1 : (j : ℝ) ^ 2 * L ≥ j + 1 := by nlinarith
      linarith
    linarith
  have hj2Y : (j : ℝ) ^ 2 ≤ log (Y : ℝ) := by
    have : (j : ℝ) ^ 2 ≤ log (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hjQ 2
    nlinarith
  have hXj : 394240 * (j : ℝ) ^ 2 / ε ≤ X := by
    refine le_trans ?_ (hY.trans hX1)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hε]
    linarith
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hXj
  have hX1' : 1 ≤ X := by
    have : 0 < X := by exact_mod_cast hXpos
    omega
  -- the intervals of `Il` other than `(P, Q)` are disjoint from `[P, Q]`
  have hrest : ∀ pr ∈ Il, pr = (P, Q) ∨ pr.2 < P ∨ Q < pr.1 := by
    intro pr hpr
    rw [hIl, List.mem_filter] at hpr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hpr.1
    have hi1 := (List.mem_range'_1.mp hi).1
    rcases lt_trichotomy i j with hij | rfl | hij
    · right; left
      exact interval_sep L (by linarith) i j hi1 hij
    · left; rfl
    · right; right
      exact interval_sep L (by linarith) j i (by omega) hij
  have hfac : ∀ m p, p.Prime → p ∈ Finset.Icc P Q → ¬ p ∣ m →
      (fun m => if (∀ pr ∈ Il, ∃ q ∈ Finset.Icc pr.1 pr.2, q.Prime ∧ q ∣ m) then f m else 0) (m * p) =
      (fun m => if (∀ pr ∈ Il, pr ≠ (P, Q) → ∃ q ∈ Finset.Icc pr.1 pr.2, q.Prime ∧ q ∣ m)
        then f m else 0) m * f p := by
    intro m p hp hpI hpm
    have hiff : (∀ pr ∈ Il, ∃ q ∈ Finset.Icc pr.1 pr.2, q.Prime ∧ q ∣ m * p) ↔
        (∀ pr ∈ Il, pr ≠ (P, Q) → ∃ q ∈ Finset.Icc pr.1 pr.2, q.Prime ∧ q ∣ m) := by
      constructor
      · intro hS pr hpr hne
        obtain ⟨q, hq, hqp, hqd⟩ := hS pr hpr
        refine ⟨q, hq, hqp, ?_⟩
        have hqne : q ≠ p := by
          have h1 := Finset.mem_Icc.mp hq
          have h2 := Finset.mem_Icc.mp hpI
          rcases hrest pr hpr with h | h | h
          · exact absurd h hne
          · omega
          · omega
        rcases (Nat.Prime.dvd_mul hqp).mp hqd with h | h
        · exact h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hp).mp h) hqne
      · intro hT pr hpr
        by_cases hpq : pr = (P, Q)
        · rw [hpq]; exact ⟨p, hpI, hp, dvd_mul_left p m⟩
        · obtain ⟨q, hq, hqp, hqd⟩ := hT pr hpr hpq
          exact ⟨q, hq, hqp, hqd.mul_right p⟩
    simp only
    by_cases hT : ∀ pr ∈ Il, pr ≠ (P, Q) → ∃ q ∈ Finset.Icc pr.1 pr.2, q.Prime ∧ q ∣ m
    · rw [if_pos (hiff.mpr hT), if_pos hT]
      exact hfm m p (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm))
    · rw [if_neg (fun h => hT (hiff.mp h)), if_neg hT, zero_mul]
  refine le_trans (L12.lemma12 560 (by norm_num) OMA.DirichletMVT.mean_value_sharp X P Q hX1' hP1
    H hH1 _ _ f ?_ ?_ hfb hfac T hT _ ?_) ?_
  · intro n; split_ifs
    · exact hfb n
    · simp
  · intro n; split_ifs
    · exact hfb n
    · simp
  · exact (C_meas' _ _ _ (fun v => L12.poly_cont _ _)).inter (C_meas' _ _ _ (fun v => L12.poly_cont _ _)).compl
  -- the coprime term vanishes
  have hB3 : ∑ n ∈ Finset.Icc X (4 * X), (if L12.om P Q n = 0 then
      ‖(fun m => if (∀ pr ∈ Il, ∃ q ∈ Finset.Icc pr.1 pr.2, q.Prime ∧ q ∣ m) then f m else 0) n‖ ^ 2
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro n _
    split_ifs with h0
    · simp only
      rw [if_neg]
      · simp
      intro hS
      obtain ⟨q, hq, hqp, hqd⟩ := hS (P, Q) hmem
      have : q ∈ (Finset.Icc P Q).filter (fun q => q.Prime ∧ q ∣ n) :=
        Finset.mem_filter.mpr ⟨hq, hqp, hqd⟩
      have := Finset.card_pos.mpr ⟨q, this⟩
      unfold L12.om at h0; omega
    · rfl
  rw [hB3]
  have hβ : ∀ m, ‖(fun m => (if (∀ pr ∈ Il, pr ≠ (P, Q) → ∃ q ∈ Finset.Icc pr.1 pr.2, q.Prime ∧ q ∣ m)
      then f m else 0) / ((L12.om P Q m : ℂ) + 1)) m‖ ≤ 1 := by
    intro m
    simp only
    rw [norm_div]
    have h1 : (1 : ℝ) ≤ ‖((L12.om P Q m : ℂ) + 1)‖ := by
      rw [show ((L12.om P Q m : ℂ) + 1) = ((L12.om P Q m + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos _
    have h2 : ‖(if (∀ pr ∈ Il, pr ≠ (P, Q) → ∃ q ∈ Finset.Icc pr.1 pr.2, q.Prime ∧ q ∣ m)
        then f m else 0)‖ ≤ 1 := by
      split_ifs
      · exact hfb m
      · simp
    rw [div_le_one (by linarith)]; linarith
  have hδ : 0 ≤ ε / (4 * (j : ℝ) ^ 2) := by positivity
  have hmain := main_term f _ hfb hβ P Q P' Q' X hX1' H H' α α' aj bj aj' bj' (ε / (4 * (j : ℝ) ^ 2))
    hH1 hH'1 hlogP hlogQ hQ1 hlogP' (by exact_mod_cast hP'pos) hP'100 hlogQ' hQ'1 (by linarith) hδ
    harith T hT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hB0 : 0 ≤ T / X + 1 := by positivity
  have hj0 : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
  have hjL0 : (0 : ℝ) < (j : ℝ) ^ 2 * L := by positivity
  have e1 : 40 / H ≤ 960 / ((j : ℝ) ^ 2 * L) := by
    have h1 : L / 24 ≤ exp (L / 24) := by have := Real.add_one_le_exp (L / 24); linarith
    have h2 : (j : ℝ) ^ 2 * L / 24 ≤ H := by
      rw [hH]; have := mul_le_mul_of_nonneg_left h1 hj0.le; linarith
    calc 40 / H ≤ 40 / ((j : ℝ) ^ 2 * L / 24) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
      _ = 960 / ((j : ℝ) ^ 2 * L) := by field_simp; ring
  have e2 : 88 / (P : ℝ) ≤ 88 / ((j : ℝ) ^ 2 * L) := by
    apply div_le_div_of_nonneg_left (by norm_num) hjL0
    exact hj2L.trans ((hexpge aj).trans hPge)
  have e3 : 8 / (X : ℝ) ≤ ε / (49280 * (j : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ hXpos (by positivity)]
    rw [div_le_iff₀ hε] at hXj
    linarith
  have e4 : 12320 * (1048 / ((j : ℝ) ^ 2 * L)) ≤ ε / (4 * (j : ℝ) ^ 2) := by
    rw [show 12320 * (1048 / ((j : ℝ) ^ 2 * L)) = (12320 * 1048) / ((j : ℝ) ^ 2 * L) by ring,
      div_le_div_iff₀ hjL0 (by positivity)]
    rw [div_le_iff₀ hε] at hLe
    have := mul_le_mul_of_nonneg_left hLe hj0.le
    nlinarith
  have herr : 22 * 560 * (T / X + 1) * (40 / H + 8 / X + 88 / P + 0 / X) ≤
      ε / (2 * (j : ℝ) ^ 2) * (T / X + 1) := by
    rw [zero_div, add_zero]
    have h1 : 40 / H + 8 / X + 88 / P ≤ 1048 / ((j : ℝ) ^ 2 * L) + ε / (49280 * (j : ℝ) ^ 2) := by
      have : 960 / ((j : ℝ) ^ 2 * L) + 88 / ((j : ℝ) ^ 2 * L) = 1048 / ((j : ℝ) ^ 2 * L) := by ring
      linarith
    have h2 : 12320 * (ε / (49280 * (j : ℝ) ^ 2)) = ε / (4 * (j : ℝ) ^ 2) := by field_simp; ring
    have h3 : ε / (4 * (j : ℝ) ^ 2) + ε / (4 * (j : ℝ) ^ 2) = ε / (2 * (j : ℝ) ^ 2) := by field_simp; ring
    calc 22 * 560 * (T / X + 1) * (40 / H + 8 / X + 88 / P)
        ≤ 22 * 560 * (T / X + 1) * (1048 / ((j : ℝ) ^ 2 * L) + ε / (49280 * (j : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (12320 * (1048 / ((j : ℝ) ^ 2 * L)) + 12320 * (ε / (49280 * (j : ℝ) ^ 2))) * (T / X + 1) := by
          ring
      _ ≤ ε / (2 * (j : ℝ) ^ 2) * (T / X + 1) := by
          apply mul_le_mul_of_nonneg_right _ hB0
          linarith
  refine le_trans (add_le_add hmain herr) ?_
  have h4 : ε / (4 * (j : ℝ) ^ 2) * (T / X + 1) + ε / (2 * (j : ℝ) ^ 2) * (T / X + 1) =
      3 / 4 * (ε * (T / X + 1) / (j : ℝ) ^ 2) := by field_simp; ring
  have h5 : 0 ≤ ε * (T / X + 1) / (j : ℝ) ^ 2 := by positivity
  rw [h4]; linarith

end OMA.T2

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := OMA.T2.T2_holds
