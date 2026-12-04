import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @chunter18

/-!
# High frequencies in Matomäki–Radziwiłł's Lemma 14

With `S(y) = ∑_{X ≤ n ≤ 4X, n < y} a_n`, `f(v) = e^{-v} S(e^v)` and the Poisson kernel
`P_Λ(u) = (Λ/2) e^{-Λ|u|}`, the high-pass part `G = S - S_Λ` is `G(y) = y g(log y)` with
`g = f - P_Λ * f`.

* `𝓕 f(ξ) = A(1 + 2πiξ)/(1 + 2πiξ)` by elementary integrals, and `𝓕 P_Λ(ξ) = Λ²/(Λ² + 4π²ξ²)`.
  Mathlib's convolution theorem then gives `𝓕 g = 𝓕 f · (1 - 𝓕 P_Λ)`.
* Plancherel for integrable, square-integrable functions (proved here from Mathlib's `L²` Fourier
  isometry through tempered distributions) gives `∫ |g|² = ∫ |𝓕 g|²`. After `t = 2πξ` this becomes
  `(2π)⁻¹ ∫ |A(1+it)|² t⁴/((1+t²)(Λ²+t²)²) dt`.
* The weight is at most `min((t/Λ)², (Λ/t)²)/Λ²`. The range `t > Λ` is summed dyadically with the
  hypothesis on `B`.
* The window `(G(y+h) - G(y))/h` is bounded by `|G(y+h)| + |G(y)|`. Substituting `y = e^v` on
  `[X-1, 3X]` costs at most `(3X)³`, and `X/h ≤ Λ`.
-/

namespace OMA.L14H1


open MeasureTheory Set Complex FourierTransform

/-- `v ↦ e^{-v} 1_{v > c}` -/
noncomputable def phi (c : ℝ) : ℝ → ℂ := Set.indicator (Set.Ioi c) (fun v => ((Real.exp (-v) : ℝ) : ℂ))

lemma phi_integrable (c : ℝ) : Integrable (phi c) := by
  unfold phi
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact (integrableOn_exp_neg_Ioi c).ofReal

lemma phi_norm_le (c v : ℝ) : ‖phi c v‖ ≤ Real.exp (-c) := by
  unfold phi
  by_cases h : v ∈ Set.Ioi c
  · rw [Set.indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by simp only [Set.mem_Ioi] at h; linarith)
  · rw [Set.indicator_of_notMem h, norm_zero]; exact (Real.exp_pos _).le

lemma fourier_phi (c ξ : ℝ) :
    𝓕 (phi c) ξ = Complex.exp (-(1 + 2 * Real.pi * ξ * I) * c) / (1 + 2 * Real.pi * ξ * I) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold phi
  have e : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * I) •
      Set.indicator (Set.Ioi c) (fun v => ((Real.exp (-v) : ℝ) : ℂ)) v =
      Set.indicator (Set.Ioi c) (fun v => Complex.exp ((-(1 + 2 * Real.pi * ξ * I)) * v)) v := by
    intro v
    by_cases h : v ∈ Set.Ioi c
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, smul_eq_mul, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero]
  simp_rw [e]
  rw [integral_indicator measurableSet_Ioi, integral_exp_mul_complex_Ioi (by simp) c]
  have h1 : (1 + 2 * Real.pi * ξ * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  field_simp

/-- the Poisson kernel `(Λ/2) e^{-Λ|u|}` -/
noncomputable def Pk (Λ : ℝ) (u : ℝ) : ℂ := ((Λ / 2 * Real.exp (-(Λ * |u|)) : ℝ) : ℂ)

lemma Pk_Ioi (Λ u : ℝ) (hu : 0 < u) : Pk Λ u = (Λ / 2 : ℂ) * Complex.exp ((-Λ : ℂ) * u) := by
  unfold Pk; rw [abs_of_pos hu]; push_cast; ring_nf

lemma Pk_Iic (Λ u : ℝ) (hu : u ≤ 0) : Pk Λ u = (Λ / 2 : ℂ) * Complex.exp ((Λ : ℂ) * u) := by
  unfold Pk; rw [abs_of_nonpos hu]; push_cast; ring_nf

lemma Pk_integrable (Λ : ℝ) (hΛ : 0 < Λ) : Integrable (Pk Λ) := by
  have h1' : IntegrableOn (fun u : ℝ => (Λ / 2 : ℂ) * Complex.exp ((-Λ : ℂ) * u)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := (-Λ : ℂ)) (by simp; linarith) 0).const_mul _
  have h2' : IntegrableOn (fun u : ℝ => (Λ / 2 : ℂ) * Complex.exp ((Λ : ℂ) * u)) (Set.Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (a := (Λ : ℂ)) (by simp; linarith) 0).const_mul _
  have h1 : IntegrableOn (Pk Λ) (Set.Ioi 0) :=
    h1'.congr_fun (fun u hu => (Pk_Ioi Λ u hu).symm) measurableSet_Ioi
  have h2 : IntegrableOn (Pk Λ) (Set.Iic 0) :=
    h2'.congr_fun (fun u hu => (Pk_Iic Λ u hu).symm) measurableSet_Iic
  have := h2.union h1
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at this

lemma Pk_cont (Λ : ℝ) : Continuous (Pk Λ) := by unfold Pk; fun_prop

lemma Pk_norm_le (Λ : ℝ) (hΛ : 0 < Λ) (u : ℝ) : ‖Pk Λ u‖ ≤ Λ / 2 := by
  unfold Pk
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have : Real.exp (-(Λ * |u|)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg u])
  nlinarith

lemma fourier_Pk (Λ : ℝ) (hΛ : 0 < Λ) (ξ : ℝ) :
    𝓕 (Pk Λ) ξ = (Λ ^ 2 / (Λ ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2) : ℝ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set e : ℝ → ℂ := fun u => Complex.exp (↑(-2 * Real.pi * u * ξ) * I) • Pk Λ u with he
  have eR : ∀ u ∈ Set.Ioi (0 : ℝ), e u = (Λ / 2 : ℂ) * Complex.exp ((-Λ - 2 * Real.pi * ξ * I) * u) := by
    intro u hu
    simp only [he]; rw [Pk_Ioi Λ u hu, smul_eq_mul, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have eL : ∀ u ∈ Set.Iic (0 : ℝ), e u = (Λ / 2 : ℂ) * Complex.exp ((Λ - 2 * Real.pi * ξ * I) * u) := by
    intro u hu
    simp only [he]; rw [Pk_Iic Λ u hu, smul_eq_mul, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have iR' : IntegrableOn (fun u : ℝ => (Λ / 2 : ℂ) * Complex.exp ((-Λ - 2 * Real.pi * ξ * I) * u))
      (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := (-Λ - 2 * Real.pi * ξ * I)) (by simp; linarith) 0).const_mul _
  have iL' : IntegrableOn (fun u : ℝ => (Λ / 2 : ℂ) * Complex.exp ((Λ - 2 * Real.pi * ξ * I) * u))
      (Set.Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (a := (Λ - 2 * Real.pi * ξ * I)) (by simp; linarith) 0).const_mul _
  have iR : IntegrableOn e (Set.Ioi 0) :=
    iR'.congr_fun (fun u hu => (eR u hu).symm) measurableSet_Ioi
  have iL : IntegrableOn e (Set.Iic 0) :=
    iL'.congr_fun (fun u hu => (eL u hu).symm) measurableSet_Iic
  rw [← intervalIntegral.integral_Iic_add_Ioi iL iR, setIntegral_congr_fun measurableSet_Ioi eR,
    setIntegral_congr_fun measurableSet_Iic eL, integral_const_mul, integral_const_mul,
    integral_exp_mul_complex_Ioi (by simp; linarith), integral_exp_mul_complex_Iic (by simp; linarith)]
  have hA : (-(Λ : ℂ) - 2 * Real.pi * ξ * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hB : ((Λ : ℂ) - 2 * Real.pi * ξ * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hC : ((Λ ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Λ ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2 := by positivity
    exact_mod_cast this.ne'
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hprod : ((Λ : ℂ) - 2 * Real.pi * ξ * I) * (-(Λ : ℂ) - 2 * Real.pi * ξ * I) =
      -((Λ ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [Complex.ofReal_div, eq_div_iff hC]
  field_simp
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring_nf


lemma integrable_exp_smul (ξ : ℝ) (h : ℝ → ℂ) (hh : Integrable h) :
    Integrable (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * I) • h v) := by
  refine hh.norm.mono' ?_ ?_
  · have hc : Continuous (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * I)) := by fun_prop
    exact hc.aestronglyMeasurable.smul hh.aestronglyMeasurable
  · filter_upwards with v
    rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- the partial sums `S(y) = ∑_{X ≤ n ≤ 4X, n < y} a_n` -/
noncomputable def Ssum (a : ℕ → ℂ) (X : ℕ) (y : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc X (4 * X)).filter (fun n : ℕ => (n : ℝ) < y), a n

/-- `f(v) = e^{-v} S(e^v)` -/
noncomputable def fv (a : ℕ → ℂ) (X : ℕ) (v : ℝ) : ℂ := ((Real.exp (-v) : ℝ) : ℂ) * Ssum a X (Real.exp v)

lemma fv_eq (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) :
    fv a X = fun v => ∑ n ∈ Finset.Icc X (4 * X), a n * phi (Real.log n) v := by
  funext v
  unfold fv Ssum
  rw [Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n hn
  have hn0 : (0 : ℝ) < n := by
    have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show 0 < n by omega)
  have hiff : (n : ℝ) < Real.exp v ↔ Real.log n < v := (Real.log_lt_iff_lt_exp hn0).symm
  unfold phi
  by_cases h : Real.log n < v
  · rw [if_pos (hiff.mpr h), Set.indicator_of_mem (show v ∈ Set.Ioi (Real.log n) from h)]; ring
  · rw [if_neg (fun h' => h (hiff.mp h')),
      Set.indicator_of_notMem (show v ∉ Set.Ioi (Real.log n) from h)]; ring

lemma fv_integrable (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) : Integrable (fv a X) := by
  rw [fv_eq a X hX]
  exact integrable_finsetSum _ (fun n _ => (phi_integrable _).const_mul _)

lemma fv_norm_le (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (v : ℝ) :
    ‖fv a X v‖ ≤ 4 := by
  rw [fv_eq a X hX]
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  calc ‖∑ n ∈ Finset.Icc X (4 * X), a n * phi (Real.log n) v‖
      ≤ ∑ n ∈ Finset.Icc X (4 * X), ‖a n * phi (Real.log n) v‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc X (4 * X), (1 / (X : ℝ)) := by
        apply Finset.sum_le_sum; intro n hn
        have hn' := (Finset.mem_Icc.mp hn).1
        have hnr : (X : ℝ) ≤ n := by exact_mod_cast hn'
        have hn0 : (0 : ℝ) < n := by linarith
        rw [norm_mul]
        have h1 := phi_norm_le (Real.log n) v
        rw [Real.exp_neg, Real.exp_log hn0] at h1
        have h2 : (n : ℝ)⁻¹ ≤ 1 / X := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by linarith) hnr
        calc ‖a n‖ * ‖phi (Real.log ↑n) v‖ ≤ 1 * (n : ℝ)⁻¹ :=
              mul_le_mul (ha n) h1 (norm_nonneg _) zero_le_one
          _ ≤ 1 / X := by linarith
    _ ≤ 4 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : ((4 * X + 1 - X : ℕ) : ℝ) = 3 * X + 1 := by
          rw [show 4 * X + 1 - X = 3 * X + 1 by omega]; push_cast; ring
        rw [this, mul_one_div, div_le_iff₀ (by linarith)]; linarith

lemma fourier_fv (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (ξ : ℝ) :
    𝓕 (fv a X) ξ = (∑ n ∈ Finset.Icc X (4 * X), a n * (n : ℂ) ^ (-(1 + (2 * Real.pi * ξ : ℝ) * I))) /
      (1 + (2 * Real.pi * ξ : ℝ) * I) := by
  have hφ : ∀ n ∈ Finset.Icc X (4 * X), 𝓕 (phi (Real.log n)) ξ =
      (n : ℂ) ^ (-(1 + (2 * Real.pi * ξ : ℝ) * I)) / (1 + (2 * Real.pi * ξ : ℝ) * I) := by
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show n ≠ 0 by omega)
    have hn0r : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [fourier_phi, Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hn0r]
    push_cast
    congr 2; ring
  rw [fv_eq a X hX, Real.fourier_real_eq_integral_exp_smul]
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro n hn
    have : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * I) • (a n * phi (Real.log ↑n) v) =
        a n * (Complex.exp (↑(-2 * Real.pi * v * ξ) * I) • phi (Real.log ↑n) v) := by
      intro v; simp only [smul_eq_mul]; ring
    simp_rw [this]
    rw [integral_const_mul, ← Real.fourier_real_eq_integral_exp_smul, hφ n hn, mul_div_assoc]
  · intro n _
    exact integrable_exp_smul ξ _ ((phi_integrable (Real.log n)).const_mul (a n))

/-- the Poisson smoothing `P_Λ * f` -/
noncomputable def cv (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) : ℝ → ℂ :=
  MeasureTheory.convolution (Pk Λ) (fv a X) (ContinuousLinearMap.mul ℂ ℂ) volume

/-- the high-pass part `f - P_Λ * f` -/
noncomputable def gv (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) : ℝ → ℂ := fun v => fv a X v - cv a X Λ v

lemma cv_apply (a : ℕ → ℂ) (X : ℕ) (Λ v : ℝ) : cv a X Λ v = ∫ t, Pk Λ t * fv a X (v - t) := by
  rw [cv, convolution_def]; simp

lemma cv_integrable (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) :
    Integrable (cv a X Λ) :=
  (Pk_integrable Λ hΛ).integrable_convolution _ (fv_integrable a X hX)

lemma cv_cont (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) : Continuous (cv a X Λ) := by
  apply BddAbove.continuous_convolution_left_of_integrable _ _ (Pk_cont Λ) (fv_integrable a X hX)
  exact ⟨Λ / 2, by rintro _ ⟨x, rfl⟩; exact Pk_norm_le Λ hΛ x⟩

lemma fourier_zero_eq_integral (h : ℝ → ℂ) : 𝓕 h 0 = ∫ v, h v := by
  rw [Real.fourier_real_eq_integral_exp_smul]; simp

lemma Pk_int_norm (Λ : ℝ) (hΛ : 0 < Λ) : ∫ t, ‖Pk Λ t‖ = 1 := by
  have h1 : ∀ t, ‖Pk Λ t‖ = (Pk Λ t).re := by
    intro t; unfold Pk
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), Complex.ofReal_re]
  simp_rw [h1, ← RCLike.re_to_complex]
  rw [integral_re (Pk_integrable Λ hΛ), ← fourier_zero_eq_integral, fourier_Pk Λ hΛ 0]
  rw [RCLike.re_to_complex, Complex.ofReal_re]
  field_simp
  ring

lemma cv_norm_le (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ)
    (v : ℝ) : ‖cv a X Λ v‖ ≤ 4 := by
  rw [cv_apply]
  calc ‖∫ t, Pk Λ t * fv a X (v - t)‖ ≤ ∫ t, 4 * ‖Pk Λ t‖ := by
        apply norm_integral_le_of_norm_le ((Pk_integrable Λ hΛ).norm.const_mul 4)
        filter_upwards with t
        rw [norm_mul]
        nlinarith [fv_norm_le a ha X hX (v - t), norm_nonneg (Pk Λ t)]
    _ = 4 := by rw [integral_const_mul, Pk_int_norm Λ hΛ, mul_one]

lemma gv_integrable (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) :
    Integrable (gv a X Λ) :=
  (fv_integrable a X hX).sub (cv_integrable a X hX Λ hΛ)

lemma gv_norm_le (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ)
    (v : ℝ) : ‖gv a X Λ v‖ ≤ 8 := by
  unfold gv
  have := norm_sub_le (fv a X v) (cv a X Λ v)
  linarith [fv_norm_le a ha X hX v, cv_norm_le a ha X hX Λ hΛ v]

lemma gv_memLp (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) :
    MemLp (gv a X Λ) 2 := by
  have hi := gv_integrable a X hX Λ hΛ
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  refine (hi.norm.const_mul 8).mono' (hi.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards with v
  have h1 := gv_norm_le a ha X hX Λ hΛ v
  have h0 := norm_nonneg (gv a X Λ v)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith

lemma fourier_gv (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) (ξ : ℝ) :
    𝓕 (gv a X Λ) ξ = 𝓕 (fv a X) ξ * (1 - 𝓕 (Pk Λ) ξ) := by
  have hc : 𝓕 (cv a X Λ) ξ = 𝓕 (Pk Λ) ξ * 𝓕 (fv a X) ξ :=
    Real.fourier_mul_convolution_eq (Pk_integrable Λ hΛ) (fv_integrable a X hX) ξ
  have hsub : 𝓕 (gv a X Λ) ξ = 𝓕 (fv a X) ξ - 𝓕 (cv a X Λ) ξ := by
    simp only [Real.fourier_real_eq_integral_exp_smul, gv, smul_sub]
    exact integral_sub (integrable_exp_smul ξ _ (fv_integrable a X hX))
      (integrable_exp_smul ξ _ (cv_integrable a X hX Λ hΛ))
  rw [hsub, hc]; ring

/-! ## Plancherel and the weight -/

lemma fourier_def (h : ℝ → ℂ) : 𝓕 h = VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ) h := rfl

lemma integral_fourier_flip (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    ∫ x, g x * 𝓕 f x = ∫ x, 𝓕 g x * f x := by
  have := (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hg hf)
  simp only [smul_eq_mul] at this
  rw [fourier_def, fourier_def]
  rw [this]; simp

lemma L2_norm_sq (G : Lp ℂ 2 (volume : Measure ℝ)) : ‖G‖ ^ 2 = ∫ x, ‖(G : ℝ → ℂ) x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
  have : ∀ x, inner ℂ ((G : ℝ → ℂ) x) ((G : ℝ → ℂ) x) = ((‖(G : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    intro x; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  simp_rw [this]
  rw [integral_complex_ofReal]; rfl

open scoped ContDiff in
/-- **Plancherel** for integrable, square-integrable functions on `ℝ`. -/
theorem plancherel (f : ℝ → ℂ) (h1 : Integrable f) (h2 : MemLp f 2) :
    MemLp (𝓕 f) 2 ∧ ∫ x, ‖𝓕 f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  set F : Lp ℂ 2 (volume : Measure ℝ) := h2.toLp f with hF
  set G : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 F with hG
  have hcont : Continuous (𝓕 f) := by
    rw [fourier_def]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h1
  have hae : (G : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
    apply ae_eq_of_integral_contDiff_smul_eq
    · exact (Lp.memLp G).locallyIntegrable (by norm_num)
    · exact hcont.locallyIntegrable
    · intro g hg hgc
      set gc : ℝ → ℂ := fun x => (g x : ℂ) with hgcdef
      have hgcs : HasCompactSupport gc := hgc.comp_left Complex.ofReal_zero
      have hgcd : ContDiff ℝ ∞ gc := Complex.ofRealCLM.contDiff.comp hg
      set gS : SchwartzMap ℝ ℂ := hgcs.toSchwartzMap hgcd with hgS
      have h1' : ∫ x, g x • (G : ℝ → ℂ) x =
          (G : TemperedDistribution ℝ ℂ) gS := by
        rw [Lp.toTemperedDistribution_apply]
        congr 1
      have h2' : (G : TemperedDistribution ℝ ℂ) gS = (F : TemperedDistribution ℝ ℂ) (𝓕 gS) := by
        rw [hG, ← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
      have h3' : (F : TemperedDistribution ℝ ℂ) (𝓕 gS) = ∫ x, 𝓕 gc x * f x := by
        rw [Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards [h2.coeFn_toLp] with x hx
        rw [hx]; rfl
      have h4' : ∫ x, 𝓕 gc x * f x = ∫ x, g x • 𝓕 f x := by
        rw [← integral_fourier_flip f gc h1 (hgcd.continuous.integrable_of_hasCompactSupport hgcs)]
        congr 1
      rw [h1', h2', h3', h4']
  have hmem : MemLp (𝓕 f) 2 := (Lp.memLp G).ae_eq hae
  refine ⟨hmem, ?_⟩
  have hn : ‖G‖ = ‖F‖ := Lp.norm_fourier_eq F
  have e1 : ∫ x, ‖𝓕 f x‖ ^ 2 = ‖G‖ ^ 2 := by
    rw [L2_norm_sq]
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
  have e2 : ‖F‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    rw [L2_norm_sq]
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  rw [e1, hn, e2]

/-- the Dirichlet polynomial `A(s) = ∑_{X ≤ m ≤ 4X} a_m m^{-s}` -/
noncomputable def Adir (a : ℕ → ℂ) (X : ℕ) (s : ℂ) : ℂ := ∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-s)

lemma Adir_norm_le (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (s : ℂ) (hs : s.re = 1) :
    ‖Adir a X s‖ ≤ 4 := by
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  unfold Adir
  calc ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-s)‖
      ≤ ∑ m ∈ Finset.Icc X (4 * X), ‖a m * (m : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc X (4 * X), (1 / (X : ℝ)) := by
        apply Finset.sum_le_sum; intro m hm
        have hm' := (Finset.mem_Icc.mp hm).1
        have hmr : (X : ℝ) ≤ m := by exact_mod_cast hm'
        have hm0 : (0 : ℝ) < m := by linarith
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm0]
        have : (-s).re = -1 := by simp [hs]
        rw [this, Real.rpow_neg_one]
        have h2 : (m : ℝ)⁻¹ ≤ 1 / X := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by linarith) hmr
        calc ‖a m‖ * (m : ℝ)⁻¹ ≤ 1 * (m : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (ha m) (by positivity)
          _ ≤ 1 / X := by linarith
    _ ≤ 4 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : ((4 * X + 1 - X : ℕ) : ℝ) = 3 * X + 1 := by
          rw [show 4 * X + 1 - X = 3 * X + 1 by omega]; push_cast; ring
        rw [this, mul_one_div, div_le_iff₀ (by linarith)]; linarith

lemma Adir_cont (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (σ : ℂ → ℂ) (hσ : Continuous σ) :
    Continuous (fun t : ℝ => Adir a X (σ t)) := by
  unfold Adir
  apply continuous_finsetSum; intro m hm
  have hm0 : (m : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (show m ≠ 0 by omega)
  exact continuous_const.mul (Continuous.const_cpow ((hσ.comp Complex.continuous_ofReal).neg) (Or.inl hm0))

/-- the weight `t⁴ / ((1 + t²)(Λ² + t²)²)` -/
noncomputable def wt (Λ t : ℝ) : ℝ := t ^ 4 / ((1 + t ^ 2) * (Λ ^ 2 + t ^ 2) ^ 2)

noncomputable def Wt (a : ℕ → ℂ) (X : ℕ) (Λ t : ℝ) : ℝ := ‖Adir a X (1 + t * I)‖ ^ 2 * wt Λ t

lemma fourier_gv_norm (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) (ξ : ℝ) :
    ‖𝓕 (gv a X Λ) ξ‖ ^ 2 = Wt a X Λ (2 * Real.pi * ξ) := by
  rw [fourier_gv a X hX Λ hΛ, fourier_fv a X hX, fourier_Pk Λ hΛ]
  set t : ℝ := 2 * Real.pi * ξ with ht
  have e1 : (1 : ℂ) - ((Λ ^ 2 / (Λ ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2) : ℝ) : ℂ) =
      ((t ^ 2 / (Λ ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    have h0 : (0 : ℝ) < Λ ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2 := by positivity
    have h0' : (0 : ℝ) < Λ ^ 2 + t ^ 2 := by positivity
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    congr 1
    rw [ht]; field_simp; ring
  have e2 : ‖(1 : ℂ) + (t : ℂ) * I‖ ^ 2 = 1 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have e3 : (1 + (t : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [e1, norm_mul, norm_div, mul_pow, div_pow, e2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold Wt wt Adir
  have h0 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h0' : (0 : ℝ) < Λ ^ 2 + t ^ 2 := by positivity
  field_simp

lemma integral_gv_sq (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∫ v, ‖gv a X Λ v‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ t, Wt a X Λ t := by
  rw [← (plancherel _ (gv_integrable a X hX Λ hΛ) (gv_memLp a ha X hX Λ hΛ)).2]
  simp_rw [fourier_gv_norm a X hX Λ hΛ]
  rw [Measure.integral_comp_mul_left (fun t => Wt a X Λ t) (2 * Real.pi)]
  rw [abs_of_pos (by positivity), smul_eq_mul]

lemma wt_nonneg (Λ t : ℝ) : 0 ≤ wt Λ t := by unfold wt; positivity

lemma wt_le_inv (Λ t : ℝ) : wt Λ t ≤ (1 + t ^ 2)⁻¹ := by
  unfold wt
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h2 : t ^ 4 ≤ (Λ ^ 2 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg Λ, sq_nonneg t, sq_nonneg (Λ * t)]
  rcases eq_or_lt_of_le (sq_nonneg (Λ ^ 2 + t ^ 2)) with h | h
  · rw [← h, mul_zero, div_zero]; positivity
  · rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h1]
    nlinarith

lemma wt_cont (Λ : ℝ) (hΛ : 0 < Λ) : Continuous (wt Λ) := by
  unfold wt
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t; positivity

lemma Wt_cont (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) : Continuous (Wt a X Λ) := by
  unfold Wt
  exact ((Adir_cont a X hX (fun z => 1 + z * I) (by fun_prop)).norm.pow 2).mul (wt_cont Λ hΛ)

lemma Wt_integrable (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) :
    Integrable (Wt a X Λ) := by
  refine (integrable_inv_one_add_sq.const_mul 16).mono' (Wt_cont a X hX Λ hΛ).aestronglyMeasurable ?_
  filter_upwards with t
  unfold Wt
  have h1 := Adir_norm_le a ha X hX (1 + t * I) (by simp)
  have h2 := wt_le_inv Λ t
  have h3 := wt_nonneg Λ t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h4 : ‖Adir a X (1 + t * I)‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg (Adir a X (1 + t * I))]
  calc ‖Adir a X (1 + t * I)‖ ^ 2 * wt Λ t ≤ 16 * (1 + t ^ 2)⁻¹ :=
        mul_le_mul h4 h2 h3 (by norm_num)
    _ = 16 * (1 + t ^ 2)⁻¹ := rfl

/-- `F(t) = |A(1+it)|² + |A(1-it)|²` -/
noncomputable def Fq (a : ℕ → ℂ) (X : ℕ) (t : ℝ) : ℝ :=
  ‖Adir a X (1 + t * I)‖ ^ 2 + ‖Adir a X (1 - t * I)‖ ^ 2

lemma Fq_cont (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) : Continuous (Fq a X) := by
  unfold Fq
  exact ((Adir_cont a X hX (fun z => 1 + z * I) (by fun_prop)).norm.pow 2).add
    ((Adir_cont a X hX (fun z => 1 - z * I) (by fun_prop)).norm.pow 2)

lemma Fq_nonneg (a : ℕ → ℂ) (X : ℕ) (t : ℝ) : 0 ≤ Fq a X t := by unfold Fq; positivity

lemma Wt_pair (a : ℕ → ℂ) (X : ℕ) (Λ t : ℝ) : Wt a X Λ t + Wt a X Λ (-t) = Fq a X t * wt Λ t := by
  unfold Wt Fq
  have e1 : wt Λ (-t) = wt Λ t := by unfold wt; ring
  have e2 : Adir a X (1 + ((-t : ℝ) : ℂ) * I) = Adir a X (1 - (t : ℂ) * I) := by
    congr 1; push_cast; ring
  rw [e1, e2]; ring

lemma Wt_sym (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∫ t, Wt a X Λ t = ∫ t in Set.Ioi 0, Fq a X t * wt Λ t := by
  have hi := Wt_integrable a ha X hX Λ hΛ
  rw [← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  have h1 : ∫ t in Set.Iic 0, Wt a X Λ t = ∫ t in Set.Ioi 0, Wt a X Λ (-t) := by
    have := integral_comp_neg_Iic 0 (fun t => Wt a X Λ (-t))
    simpa using this
  rw [h1, ← integral_add hi.comp_neg.integrableOn hi.integrableOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only
  rw [← Wt_pair]; ring

lemma wt_le_small (Λ t : ℝ) (hΛ : 0 < Λ) : Λ ^ 2 * wt Λ t ≤ (t / Λ) ^ 2 := by
  unfold wt
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h2 : (0 : ℝ) < Λ ^ 2 + t ^ 2 := by positivity
  rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : Λ ^ 4 ≤ (Λ ^ 2 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg Λ]
  have h4 : t ^ 2 ≤ 1 + t ^ 2 := by linarith
  have h5 : t ^ 2 * Λ ^ 4 ≤ (1 + t ^ 2) * (Λ ^ 2 + t ^ 2) ^ 2 :=
    mul_le_mul h4 h3 (by positivity) (by positivity)
  nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (sq_nonneg Λ)]

lemma wt_le_large (Λ t : ℝ) (hΛ : 0 < Λ) (ht : 0 < t) : Λ ^ 2 * wt Λ t ≤ (Λ / t) ^ 2 := by
  unfold wt
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h2 : (0 : ℝ) < Λ ^ 2 + t ^ 2 := by positivity
  rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : t ^ 4 ≤ (Λ ^ 2 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg Λ]
  have h4 : t ^ 2 ≤ 1 + t ^ 2 := by linarith
  have h5 : t ^ 2 * t ^ 4 ≤ (1 + t ^ 2) * (Λ ^ 2 + t ^ 2) ^ 2 :=
    mul_le_mul h4 h3 (by positivity) (by positivity)
  nlinarith [pow_pos ht 2, mul_nonneg (sq_nonneg Λ) (pow_pos ht 4).le]

lemma Fq_le (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (t : ℝ) : Fq a X t ≤ 32 := by
  unfold Fq
  have h1 := Adir_norm_le a ha X hX (1 + t * I) (by simp)
  have h2 := Adir_norm_le a ha X hX (1 - t * I) (by simp)
  nlinarith [norm_nonneg (Adir a X (1 + t * I)), norm_nonneg (Adir a X (1 - t * I))]

lemma phi_integrable' (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) :
    Integrable (fun t => Fq a X t * (Λ ^ 2 * wt Λ t)) := by
  refine (integrable_inv_one_add_sq.const_mul (32 * Λ ^ 2)).mono'
    (((Fq_cont a X hX).mul (continuous_const.mul (wt_cont Λ hΛ))).aestronglyMeasurable) ?_
  filter_upwards with t
  have h1 := Fq_le a ha X hX t
  have h0 := Fq_nonneg a X t
  have h2 := wt_le_inv Λ t
  have h3 := wt_nonneg Λ t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have : Λ ^ 2 * wt Λ t ≤ Λ ^ 2 * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc Fq a X t * (Λ ^ 2 * wt Λ t) ≤ 32 * (Λ ^ 2 * (1 + t ^ 2)⁻¹) :=
        mul_le_mul h1 this (by positivity) (by norm_num)
    _ = 32 * Λ ^ 2 * (1 + t ^ 2)⁻¹ := by ring

lemma tail_bound (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) (B : ℝ)
    (hB : ∀ T : ℝ, Λ ≤ T → Λ / T * ∫ t in T..(2 * T), Fq a X t ≤ B) :
    ∫ t in Set.Ioi Λ, Fq a X t * (Λ ^ 2 * wt Λ t) ≤ 2 * B := by
  set φ : ℝ → ℝ := fun t => Fq a X t * (Λ ^ 2 * wt Λ t) with hφ
  have hφi := phi_integrable' a ha X hX Λ hΛ
  have hFc := Fq_cont a X hX
  have hB0 : 0 ≤ B := by
    have h1 := hB Λ le_rfl
    have h2 : 0 ≤ ∫ t in Λ..(2 * Λ), Fq a X t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => Fq_nonneg a X t)
    have h3 : 0 ≤ Λ / Λ * ∫ t in Λ..(2 * Λ), Fq a X t := mul_nonneg (by positivity) h2
    linarith
  have hblock : ∀ k : ℕ, ∫ t in (2 ^ k * Λ)..(2 ^ (k + 1) * Λ), φ t ≤ B / 2 ^ k := by
    intro k
    set T : ℝ := 2 ^ k * Λ with hT
    have hTpos : 0 < T := by positivity
    have hT2 : 2 ^ (k + 1) * Λ = 2 * T := by rw [hT, pow_succ]; ring
    rw [hT2]
    have hFk : ∫ t in T..(2 * T), Fq a X t ≤ 2 ^ k * B := by
      have h1 := hB T (by rw [hT]; nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := k)])
      have e : Λ / T = 1 / 2 ^ k := by rw [hT]; field_simp
      rw [e] at h1
      have : (0 : ℝ) < 2 ^ k := by positivity
      rw [one_div_mul_eq_div, div_le_iff₀ this] at h1
      linarith
    have hpt : ∀ t ∈ Set.Icc T (2 * T), φ t ≤ Fq a X t * (1 / 4 ^ k) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hTpos ht.1
      simp only [hφ]
      apply mul_le_mul_of_nonneg_left _ (Fq_nonneg a X t)
      refine (wt_le_large Λ t hΛ ht0).trans ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have : (2 : ℝ) ^ k * Λ ≤ t := ht.1
      have h4 : ((2 : ℝ) ^ k * Λ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      calc Λ ^ 2 * 4 ^ k = ((2 : ℝ) ^ k * Λ) ^ 2 := by
            rw [mul_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
        _ ≤ t ^ 2 := h4
    calc ∫ t in T..(2 * T), φ t ≤ ∫ t in T..(2 * T), Fq a X t * (1 / 4 ^ k) :=
          intervalIntegral.integral_mono_on (by linarith) (hφi.intervalIntegrable)
            ((hFc.mul continuous_const).intervalIntegrable _ _) hpt
      _ = (1 / 4 ^ k) * ∫ t in T..(2 * T), Fq a X t := by
          rw [intervalIntegral.integral_mul_const]; ring
      _ ≤ (1 / 4 ^ k) * (2 ^ k * B) := mul_le_mul_of_nonneg_left hFk (by positivity)
      _ = B / 2 ^ k := by
          rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]; field_simp
  have hsum : ∀ n : ℕ, ∫ t in Λ..(2 ^ n * Λ), φ t ≤ 2 * B := by
    intro n
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := φ)
      (a := fun k : ℕ => 2 ^ k * Λ) (n := n) (fun k _ => hφi.intervalIntegrable)
    simp only [pow_zero, one_mul] at hadj
    rw [← hadj]
    calc ∑ k ∈ Finset.range n, ∫ t in (2 ^ k * Λ)..(2 ^ (k + 1) * Λ), φ t
        ≤ ∑ k ∈ Finset.range n, B / 2 ^ k := Finset.sum_le_sum fun k _ => hblock k
      _ = B * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
          rw [div_eq_mul_one_div, one_div_pow]
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hB0
      _ = 2 * B := by ring
  have hlim := intervalIntegral_tendsto_integral_Ioi Λ hφi.integrableOn
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).atTop_mul_const hΛ)
  exact le_of_tendsto' hlim hsum

lemma high_bound (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ T₀ B : ℝ)
    (hT₀ : 1 ≤ T₀) (hT₀Λ : T₀ ≤ Λ)
    (hB : ∀ T : ℝ, Λ ≤ T → Λ / T * ∫ t in T..(2 * T), Fq a X t ≤ B) :
    Λ ^ 2 * ∫ v, ‖gv a X Λ v‖ ^ 2 ≤ (2 * Real.pi)⁻¹ *
      ((T₀ / Λ) ^ 2 * (∫ t in (0 : ℝ)..T₀, Fq a X t) + (∫ t in T₀..Λ, Fq a X t) + 2 * B) := by
  have hΛ : 0 < Λ := by linarith
  set φ : ℝ → ℝ := fun t => Fq a X t * (Λ ^ 2 * wt Λ t) with hφ
  have hφi := phi_integrable' a ha X hX Λ hΛ
  have hFc := Fq_cont a X hX
  rw [integral_gv_sq a ha X hX Λ hΛ, Wt_sym a ha X hX Λ hΛ]
  have e : Λ ^ 2 * ((2 * Real.pi)⁻¹ * ∫ t in Set.Ioi 0, Fq a X t * wt Λ t) =
      (2 * Real.pi)⁻¹ * ∫ t in Set.Ioi 0, φ t := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi; intro t _; simp only [hφ]; ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd1 : Disjoint (Set.Ioc 0 T₀) (Set.Ioi T₀) := by
    rw [Set.disjoint_left]; intro t h1 h2; exact absurd h1.2 (not_le.mpr h2)
  have hd2 : Disjoint (Set.Ioc T₀ Λ) (Set.Ioi Λ) := by
    rw [Set.disjoint_left]; intro t h1 h2; exact absurd h1.2 (not_le.mpr h2)
  have s1 : ∫ t in Set.Ioi 0, φ t = (∫ t in Set.Ioc 0 T₀, φ t) + ∫ t in Set.Ioi T₀, φ t := by
    rw [← setIntegral_union hd1 measurableSet_Ioi hφi.integrableOn hφi.integrableOn,
      Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
  have s2 : ∫ t in Set.Ioi T₀, φ t = (∫ t in Set.Ioc T₀ Λ, φ t) + ∫ t in Set.Ioi Λ, φ t := by
    rw [← setIntegral_union hd2 measurableSet_Ioi hφi.integrableOn hφi.integrableOn,
      Set.Ioc_union_Ioi_eq_Ioi hT₀Λ]
  have b1 : ∫ t in Set.Ioc 0 T₀, φ t ≤ (T₀ / Λ) ^ 2 * ∫ t in (0 : ℝ)..T₀, Fq a X t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
    apply setIntegral_mono_on hφi.integrableOn
      ((hFc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _) measurableSet_Ioc
    intro t ht
    show Fq a X t * (Λ ^ 2 * wt Λ t) ≤ (T₀ / Λ) ^ 2 * Fq a X t
    rw [mul_comm ((T₀ / Λ) ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (Fq_nonneg a X t)
    refine (wt_le_small Λ t hΛ).trans ?_
    have : t / Λ ≤ T₀ / Λ := div_le_div_of_nonneg_right ht.2 hΛ.le
    exact pow_le_pow_left₀ (div_nonneg ht.1.le hΛ.le) this 2
  have b2 : ∫ t in Set.Ioc T₀ Λ, φ t ≤ ∫ t in T₀..Λ, Fq a X t := by
    rw [intervalIntegral.integral_of_le hT₀Λ]
    apply setIntegral_mono_on hφi.integrableOn
      (hFc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
    intro t ht
    show Fq a X t * (Λ ^ 2 * wt Λ t) ≤ Fq a X t
    have h1 : Λ ^ 2 * wt Λ t ≤ 1 := by
      refine (wt_le_small Λ t hΛ).trans ?_
      have : t / Λ ≤ 1 := by rw [div_le_one hΛ]; exact ht.2
      have h0 : 0 ≤ t / Λ := div_nonneg (by linarith [ht.1]) hΛ.le
      nlinarith
    nlinarith [Fq_nonneg a X t]
  have b3 := tail_bound a ha X hX Λ hΛ B hB
  rw [s1, s2]
  linarith

/-! ## Back to the variable `y = e^v` -/

lemma phi_meas (c : ℝ) : Measurable (phi c) := by
  unfold phi
  exact Measurable.indicator (by fun_prop) measurableSet_Ioi

lemma gv_meas (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) : Measurable (gv a X Λ) := by
  have hf : Measurable (fv a X) := by
    rw [fv_eq a X hX]
    exact Finset.measurable_sum _ (fun n _ => measurable_const.mul (phi_meas _))
  exact hf.sub (cv_cont a X hX Λ hΛ).measurable

/-- `G(y) = y g(log y)` -/
noncomputable def Gy (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) (y : ℝ) : ℂ := (y : ℂ) * gv a X Λ (Real.log y)

lemma Gy_meas (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) : Measurable (Gy a X Λ) := by
  unfold Gy
  exact Complex.measurable_ofReal.mul ((gv_meas a X hX Λ hΛ).comp Real.measurable_log)

lemma Gy_norm_le (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ)
    (y : ℝ) (hy : 0 ≤ y) : ‖Gy a X Λ y‖ ≤ 8 * y := by
  unfold Gy
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
  have := gv_norm_le a ha X hX Λ hΛ (Real.log y)
  nlinarith

lemma G_eq (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) (S G : ℝ → ℂ)
    (hS : ∀ y : ℝ, S y = ∑ n ∈ (Finset.Icc X (4 * X)).filter (fun n : ℕ => (n : ℝ) < y), a n)
    (hG : ∀ y : ℝ, G y = S y -
      ∫ u : ℝ, S (y * Real.exp (-u)) * ((Real.exp u * (Λ / 2 * Real.exp (-(Λ * |u|))) : ℝ) : ℂ))
    (y : ℝ) (hy : 0 < y) : G y = Gy a X Λ y := by
  have hSS : ∀ z, S z = Ssum a X z := fun z => by rw [hS]; rfl
  rw [hG, Gy, gv, mul_sub, cv_apply, ← integral_const_mul]
  have h1 : S y = (y : ℂ) * fv a X (Real.log y) := by
    rw [hSS]; unfold fv
    rw [Real.exp_log hy, Real.exp_neg, Real.exp_log hy]
    have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    push_cast; field_simp
  have h2 : ∀ u : ℝ, S (y * Real.exp (-u)) * ((Real.exp u * (Λ / 2 * Real.exp (-(Λ * |u|))) : ℝ) : ℂ) =
      (y : ℂ) * (Pk Λ u * fv a X (Real.log y - u)) := by
    intro u
    have e1 : Real.exp (Real.log y - u) = y * Real.exp (-u) := by
      rw [Real.exp_sub, Real.exp_log hy, Real.exp_neg, div_eq_mul_inv]
    have e2 : Real.exp (-(Real.log y - u)) = Real.exp u / y := by
      rw [neg_sub, Real.exp_sub, Real.exp_log hy]
    rw [hSS]; unfold Pk fv
    rw [e1, e2]
    have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    push_cast
    field_simp
  rw [h1]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall h2)

lemma change_var (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 2 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∫ y in ((X : ℝ) - 1)..(3 * X), ‖Gy a X Λ y‖ ^ 2 ≤ (3 * X) ^ 3 * ∫ v, ‖gv a X Λ v‖ ^ 2 := by
  have hX1 : 1 ≤ X := by omega
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X - 1 := by linarith
  rw [intervalIntegral.integral_of_le (by linarith)]
  have himg : Real.exp '' Set.Ioc (Real.log (X - 1)) (Real.log (3 * X)) = Set.Ioc ((X : ℝ) - 1) (3 * X) := by
    rw [Real.image_exp_Ioc, Real.exp_log hX0, Real.exp_log (by linarith)]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun v _ => (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn]
  have hpt : ∀ v ∈ Set.Ioc (Real.log (X - 1)) (Real.log (3 * X)),
      |Real.exp v| • ‖Gy a X Λ (Real.exp v)‖ ^ 2 ≤ (3 * X) ^ 3 * ‖gv a X Λ v‖ ^ 2 := by
    intro v hv
    have hev : Real.exp v ≤ 3 * X := by
      rw [← Real.exp_log (show (0:ℝ) < 3 * X by linarith)]; exact Real.exp_le_exp.mpr hv.2
    unfold Gy
    rw [smul_eq_mul, abs_of_pos (Real.exp_pos v), Real.log_exp, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos v), mul_pow]
    have h0 := Real.exp_pos v
    have h1 : Real.exp v * (Real.exp v ^ 2) ≤ (3 * X) ^ 3 := by
      have := pow_le_pow_left₀ h0.le hev 3; nlinarith
    have h2 := sq_nonneg ‖gv a X Λ v‖
    nlinarith
  have hgi : Integrable (fun v => ‖gv a X Λ v‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (gv_integrable a X hX1 Λ hΛ).aestronglyMeasurable).mp
      (gv_memLp a ha X hX1 Λ hΛ)
  have hli : IntegrableOn (fun v => |Real.exp v| • ‖Gy a X Λ (Real.exp v)‖ ^ 2)
      (Set.Ioc (Real.log (X - 1)) (Real.log (3 * X))) := by
    refine Measure.integrableOn_of_bounded (M := (3 * X) * (8 * (3 * X)) ^ 2) measure_Ioc_lt_top.ne ?_ ?_
    · exact ((Real.continuous_exp.abs).measurable.smul
        (((Gy_meas a X hX1 Λ hΛ).comp Real.measurable_exp).norm.pow_const 2)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with v hv
      have hev : Real.exp v ≤ 3 * X := by
        rw [← Real.exp_log (show (0:ℝ) < 3 * X by linarith)]; exact Real.exp_le_exp.mpr hv.2
      have h1 := Gy_norm_le a ha X hX1 Λ hΛ (Real.exp v) (Real.exp_pos v).le
      rw [smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_abs, abs_of_pos (Real.exp_pos v),
        norm_pow, Real.norm_eq_abs, abs_norm]
      have h2 : ‖Gy a X Λ (Real.exp v)‖ ≤ 8 * (3 * X) := by linarith
      have h3 : ‖Gy a X Λ (Real.exp v)‖ ^ 2 ≤ (8 * (3 * X)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      exact mul_le_mul hev h3 (by positivity) (by positivity)
  calc ∫ v in Set.Ioc (Real.log (X - 1)) (Real.log (3 * X)), |Real.exp v| • ‖Gy a X Λ (Real.exp v)‖ ^ 2
      ≤ ∫ v in Set.Ioc (Real.log (X - 1)) (Real.log (3 * X)), (3 * X) ^ 3 * ‖gv a X Λ v‖ ^ 2 :=
        setIntegral_mono_on hli (hgi.const_mul _).integrableOn measurableSet_Ioc hpt
    _ ≤ ∫ v, (3 * X) ^ 3 * ‖gv a X Λ v‖ ^ 2 :=
        setIntegral_le_integral (hgi.const_mul _) (Filter.Eventually.of_forall fun v => by positivity)
    _ = (3 * X) ^ 3 * ∫ v, ‖gv a X Λ v‖ ^ 2 := integral_const_mul _ _

lemma Gy_sq_intervalIntegrable (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 2 ≤ X) (Λ : ℝ)
    (hΛ : 0 < Λ) (lo hi : ℝ) (hlo : 0 ≤ lo) (hle : lo ≤ hi) :
    IntervalIntegrable (fun y => ‖Gy a X Λ y‖ ^ 2) volume lo hi := by
  have hX1 : 1 ≤ X := by omega
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  refine Measure.integrableOn_of_bounded (M := (8 * hi) ^ 2) measure_Ioc_lt_top.ne ?_ ?_
  · exact ((Gy_meas a X hX1 Λ hΛ).norm.pow_const 2).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with y hy
    have h1 := Gy_norm_le a ha X hX1 Λ hΛ y (by linarith [hy.1])
    rw [norm_pow, Real.norm_eq_abs, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [hy.2]) 2

/-- **High frequencies** (`H1` of the reduction of Matomäki–Radziwiłł's Lemma 14). -/
theorem H1_holds :
  ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → ∀ X h : ℕ, 2 ≤ X → 1 ≤ h → h ≤ X →
    ∀ Λ T₀ B : ℝ, 1 ≤ T₀ → T₀ ≤ Λ → (X : ℝ) / h ≤ Λ → ∀ F : ℝ → ℝ,
    (∀ t : ℝ, F t = ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 +
      ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 - t * Complex.I))‖ ^ 2) →
    (∀ T : ℝ, Λ ≤ T → Λ / T * ∫ t in T..(2 * T), F t ≤ B) →
    ∀ S G : ℝ → ℂ,
    (∀ y : ℝ, S y = ∑ n ∈ (Finset.Icc X (4 * X)).filter (fun n : ℕ => (n : ℝ) < y), a n) →
    (∀ y : ℝ, G y = S y -
      ∫ u : ℝ, S (y * Real.exp (-u)) * ((Real.exp u * (Λ / 2 * Real.exp (-(Λ * |u|))) : ℝ) : ℂ)) →
    IntervalIntegrable (fun y : ℝ => ‖(G (y + h) - G y) / h‖ ^ 2) volume ((X : ℝ) - 1) (2 * X - 1) ∧
    (1 / (X : ℝ)) * ∫ y in ((X : ℝ) - 1)..(2 * X - 1), ‖(G (y + h) - G y) / h‖ ^ 2 ≤
      C * ((T₀ / Λ) ^ 2 * (∫ t in (0 : ℝ)..T₀, F t) + (∫ t in T₀..Λ, F t) + B) := by
  refine ⟨108 / Real.pi, by positivity, ?_⟩
  intro a ha X h hX hh hhX Λ T₀ B hT₀ hT₀Λ hXhΛ F hF hB S G hS hG
  have hX1 : 1 ≤ X := by omega
  have hΛ : 0 < Λ := by linarith
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhX' : (h : ℝ) ≤ X := by exact_mod_cast hhX
  have hFfun : F = Fq a X := funext fun t => (hF t).trans rfl
  subst hFfun
  have hGy : ∀ y, 0 < y → G y = Gy a X Λ y := G_eq a X Λ S G hS hG
  set Hw : ℝ → ℝ := fun y => ‖(Gy a X Λ (y + h) - Gy a X Λ y) / h‖ ^ 2 with hHw
  have heq : Set.EqOn (fun y : ℝ => ‖(G (y + h) - G y) / h‖ ^ 2) Hw
      (Set.uIcc ((X : ℝ) - 1) (2 * X - 1)) := by
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    simp only [hHw]
    rw [hGy y hy0, hGy (y + h) (by linarith)]
  -- integrability
  have hsq := Gy_sq_intervalIntegrable a ha X hX Λ hΛ ((X : ℝ) - 1) (3 * X) (by linarith) (by linarith)
  have hHwi : IntervalIntegrable Hw volume ((X : ℝ) - 1) (2 * X - 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    refine Measure.integrableOn_of_bounded (M := (48 * X) ^ 2) measure_Ioc_lt_top.ne ?_ ?_
    · have hm := Gy_meas a X hX1 Λ hΛ
      exact (((hm.comp (measurable_id.add_const _)).sub hm).div_const _).norm.pow_const 2
        |>.aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with y hy
      have h1 := Gy_norm_le a ha X hX1 Λ hΛ (y + h) (by linarith [hy.1])
      have h2 := Gy_norm_le a ha X hX1 Λ hΛ y (by linarith [hy.1])
      simp only [hHw]
      rw [norm_pow, Real.norm_eq_abs, abs_norm, norm_div, Complex.norm_natCast]
      have h3 : ‖Gy a X Λ (y + h) - Gy a X Λ y‖ ≤ 48 * X := by
        have := norm_sub_le (Gy a X Λ (y + h)) (Gy a X Λ y)
        nlinarith [hy.2]
      have h4 : ‖Gy a X Λ (y + h) - Gy a X Λ y‖ / h ≤ 48 * X := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg (Gy a X Λ (y + h) - Gy a X Λ y)]
      exact pow_le_pow_left₀ (by positivity) h4 2
  have hint : IntervalIntegrable (fun y : ℝ => ‖(G (y + h) - G y) / h‖ ^ 2) volume
      ((X : ℝ) - 1) (2 * X - 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hHwi ⊢
    refine hHwi.congr_fun (fun y hy => (heq (Set.Ioc_subset_Icc_self.trans
      (by rw [Set.uIcc_of_le (by linarith)]) hy)).symm) measurableSet_Ioc
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_congr heq]
  -- the window bound
  have hpt : ∀ y ∈ Set.Icc ((X : ℝ) - 1) (2 * X - 1), Hw y ≤
      2 / (h : ℝ) ^ 2 * (‖Gy a X Λ (y + h)‖ ^ 2 + ‖Gy a X Λ y‖ ^ 2) := by
    intro y _
    simp only [hHw]
    rw [norm_div, Complex.norm_natCast, div_pow]
    have := norm_sub_le (Gy a X Λ (y + h)) (Gy a X Λ y)
    have h0 := norm_nonneg (Gy a X Λ (y + h) - Gy a X Λ y)
    rw [div_le_iff₀ (by positivity)]
    have : ‖Gy a X Λ (y + h) - Gy a X Λ y‖ ^ 2 ≤ 2 * (‖Gy a X Λ (y + h)‖ ^ 2 + ‖Gy a X Λ y‖ ^ 2) := by
      nlinarith [norm_nonneg (Gy a X Λ (y + h)), norm_nonneg (Gy a X Λ y),
        sq_nonneg (‖Gy a X Λ (y + h)‖ - ‖Gy a X Λ y‖)]
    calc ‖Gy a X Λ (y + h) - Gy a X Λ y‖ ^ 2 ≤ 2 * (‖Gy a X Λ (y + h)‖ ^ 2 + ‖Gy a X Λ y‖ ^ 2) := this
      _ = 2 / (h : ℝ) ^ 2 * (‖Gy a X Λ (y + h)‖ ^ 2 + ‖Gy a X Λ y‖ ^ 2) * (h : ℝ) ^ 2 := by
          field_simp
  have hshift : IntervalIntegrable (fun y => ‖Gy a X Λ (y + h)‖ ^ 2) volume ((X : ℝ) - 1) (2 * X - 1) := by
    have := Gy_sq_intervalIntegrable a ha X hX Λ hΛ ((X : ℝ) - 1 + h) (2 * X - 1 + h) (by linarith) (by linarith)
    have h2 := this.comp_add_right (h : ℝ)
    simp only [add_sub_cancel_right] at h2
    exact h2
  have hbase : IntervalIntegrable (fun y => ‖Gy a X Λ y‖ ^ 2) volume ((X : ℝ) - 1) (2 * X - 1) :=
    Gy_sq_intervalIntegrable a ha X hX Λ hΛ _ _ (by linarith) (by linarith)
  have hsum := intervalIntegral.integral_mono_on (by linarith) hHwi
    ((hshift.add hbase).const_mul (2 / (h : ℝ) ^ 2)) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hshift hbase,
    intervalIntegral.integral_comp_add_right (fun y => ‖Gy a X Λ y‖ ^ 2)] at hsum
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc ((X : ℝ) - 1) (3 * X))] (fun y => ‖Gy a X Λ y‖ ^ 2) :=
    Filter.Eventually.of_forall fun y => by positivity
  have hm1 : ∫ y in ((X : ℝ) - 1 + h)..(2 * X - 1 + h), ‖Gy a X Λ y‖ ^ 2 ≤
      ∫ y in ((X : ℝ) - 1)..(3 * X), ‖Gy a X Λ y‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) hnn hsq
  have hm2 : ∫ y in ((X : ℝ) - 1)..(2 * X - 1), ‖Gy a X Λ y‖ ^ 2 ≤
      ∫ y in ((X : ℝ) - 1)..(3 * X), ‖Gy a X Λ y‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith) hnn hsq
  have hcv := change_var a ha X hX Λ hΛ
  have hhb := high_bound a ha X hX1 Λ T₀ B hT₀ hT₀Λ hB
  have hg0 : 0 ≤ ∫ v, ‖gv a X Λ v‖ ^ 2 := integral_nonneg fun v => by positivity
  have hXΛ : ((X : ℝ) / h) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ (by positivity) hXhΛ 2
  have hI1 : 0 ≤ ∫ t in (0 : ℝ)..T₀, Fq a X t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => Fq_nonneg a X t)
  have hI2 : 0 ≤ ∫ t in T₀..Λ, Fq a X t :=
    intervalIntegral.integral_nonneg hT₀Λ (fun t _ => Fq_nonneg a X t)
  have hB0 : 0 ≤ B := by
    have h1 := hB Λ le_rfl
    have h2 : 0 ≤ ∫ t in Λ..(2 * Λ), Fq a X t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => Fq_nonneg a X t)
    have h3 : 0 ≤ Λ / Λ * ∫ t in Λ..(2 * Λ), Fq a X t := mul_nonneg (by positivity) h2
    linarith
  set R := (T₀ / Λ) ^ 2 * (∫ t in (0 : ℝ)..T₀, Fq a X t) + (∫ t in T₀..Λ, Fq a X t) with hR
  have hR0 : 0 ≤ R := by positivity
  set I := ∫ v, ‖gv a X Λ v‖ ^ 2 with hI
  have hXpos : (0 : ℝ) < X := by linarith
  have step1 : ∫ y in ((X : ℝ) - 1)..(2 * X - 1), Hw y ≤ 4 / (h : ℝ) ^ 2 * ((3 * X) ^ 3 * I) := by
    have e := add_le_add (hm1.trans hcv) (hm2.trans hcv)
    calc ∫ y in ((X : ℝ) - 1)..(2 * X - 1), Hw y
        ≤ 2 / (h : ℝ) ^ 2 * ((∫ y in ((X : ℝ) - 1 + h)..(2 * X - 1 + h), ‖Gy a X Λ y‖ ^ 2) +
          ∫ y in ((X : ℝ) - 1)..(2 * X - 1), ‖Gy a X Λ y‖ ^ 2) := hsum
      _ ≤ 2 / (h : ℝ) ^ 2 * ((3 * X) ^ 3 * I + (3 * X) ^ 3 * I) :=
          mul_le_mul_of_nonneg_left e (by positivity)
      _ = 4 / (h : ℝ) ^ 2 * ((3 * X) ^ 3 * I) := by ring
  have step2 : (1 / (X : ℝ)) * (4 / (h : ℝ) ^ 2 * ((3 * X) ^ 3 * I)) = 108 * ((X : ℝ) / h) ^ 2 * I := by
    field_simp; ring
  have step3 : 108 * ((X : ℝ) / h) ^ 2 * I ≤ 108 * (Λ ^ 2 * I) := by
    have := mul_le_mul_of_nonneg_right hXΛ hg0
    linarith
  have step4 : 108 * (Λ ^ 2 * I) ≤ 108 * ((2 * Real.pi)⁻¹ * (R + 2 * B)) := by
    have : Λ ^ 2 * I ≤ (2 * Real.pi)⁻¹ * (R + 2 * B) := by rw [hR]; linarith [hhb]
    linarith
  have step5 : 108 * ((2 * Real.pi)⁻¹ * (R + 2 * B)) ≤ 108 / Real.pi * (R + B) := by
    have hpi := Real.pi_pos
    rw [show 108 * ((2 * Real.pi)⁻¹ * (R + 2 * B)) = 108 / Real.pi * (R / 2 + B) by field_simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  calc (1 / (X : ℝ)) * ∫ y in ((X : ℝ) - 1)..(2 * X - 1), Hw y
      ≤ (1 / (X : ℝ)) * (4 / (h : ℝ) ^ 2 * ((3 * X) ^ 3 * I)) :=
        mul_le_mul_of_nonneg_left step1 (by positivity)
    _ = 108 * ((X : ℝ) / h) ^ 2 * I := step2
    _ ≤ 108 / Real.pi * (R + B) := step3.trans (step4.trans step5)
    _ = 108 / Real.pi * ((T₀ / Λ) ^ 2 * (∫ t in (0 : ℝ)..T₀, Fq a X t) +
          (∫ t in T₀..Λ, Fq a X t) + B) := by rw [hR]

end OMA.L14H1

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := OMA.L14H1.H1_holds
