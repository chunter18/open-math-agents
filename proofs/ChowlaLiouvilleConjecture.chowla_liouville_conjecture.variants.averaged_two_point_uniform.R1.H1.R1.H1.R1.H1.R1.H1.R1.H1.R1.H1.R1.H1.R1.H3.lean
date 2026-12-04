import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @chunter18

/-!
# Low frequencies in Matomäki–Radziwiłł's Lemma 14

Notation as in `H1`/`H2`: `f(v) = e^{-v} S(e^v)`, `P_Λ(u) = (Λ/2) e^{-Λ|u|}`. The smoothed sum is
`S_T(y) = y g(log y)` with `g = P_T * f`.

* By the closed form from `H2`, `S_T'(y) = u(log y)` with
  `u = g + g' = ∑ a_n n⁻¹ P_T(v - log n)`.
  So `u` is explicit, and away from the points `log n` it has derivative
  `u' = ∑ a_n n⁻¹ P_T'(v - log n)`, where `P_T'(v) = -T sgn(v) P_T(v)`.
  The countable-exception fundamental theorem of calculus gives
  `S_T'(z) - S_T'(y) = ∫_y^z u'(log w)/w dw`.
* Fourier side: `𝓕 P_T' = 2πiξ 𝓕 P_T` (explicit integrals). With the shift rule this gives
  `𝓕 u' = 2πiξ 𝓕 u`, and `𝓕 u(ξ) = A(1+it) T²/(T²+t²)` at `t = 2πξ`.
  Plancherel gives `∫ |u'|² = (2π)⁻¹ ∫ |A(1+it)|² t² (T²/(T²+t²))² dt`.
  The weight is at most `T²` on `[0,T]` and `T² (T/t)²` beyond; the tail is summed dyadically.
* Window: each average `(S_T(y+h) - S_T(y))/h` lies within `N(y) = ∫_y^{y+h₂} |S_T''|` of
  `S_T'(y)`, and `N(y)² ≤ h₂ ∫_y^{y+h₂} |S_T''|²`.
  Averaging over `y` with the monotone primitive gives a factor `h₂²`.
  Finally `∫_{X-1}^{3X} |S_T''|² ≤ (X-1)⁻¹ ∫ |u'|²` by `y = e^v`.
-/

namespace OMA.L14H3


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

/-! ## Plancherel -/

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

/-- `F(t) = |A(1+it)|² + |A(1-it)|²` -/
noncomputable def Fq (a : ℕ → ℂ) (X : ℕ) (t : ℝ) : ℝ :=
  ‖Adir a X (1 + t * I)‖ ^ 2 + ‖Adir a X (1 - t * I)‖ ^ 2

lemma Fq_cont (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) : Continuous (Fq a X) := by
  unfold Fq
  exact ((Adir_cont a X hX (fun z => 1 + z * I) (by fun_prop)).norm.pow 2).add
    ((Adir_cont a X hX (fun z => 1 - z * I) (by fun_prop)).norm.pow 2)

lemma Fq_nonneg (a : ℕ → ℂ) (X : ℕ) (t : ℝ) : 0 ≤ Fq a X t := by unfold Fq; positivity

lemma Fq_le (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (t : ℝ) : Fq a X t ≤ 32 := by
  unfold Fq
  have h1 := Adir_norm_le a ha X hX (1 + t * I) (by simp)
  have h2 := Adir_norm_le a ha X hX (1 - t * I) (by simp)
  nlinarith [norm_nonneg (Adir a X (1 + t * I)), norm_nonneg (Adir a X (1 - t * I))]

/-! ## The derivative of `P_Λ * f` -/

/-- `K(x) = ∫_{t ≤ x} P_Λ(t) e^t dt` -/
noncomputable def Kf (Λ x : ℝ) : ℂ := ∫ t in Set.Iic x, Pk Λ t * ((Real.exp t : ℝ) : ℂ)

lemma Kf_cont_integrand (Λ : ℝ) : Continuous (fun t => Pk Λ t * ((Real.exp t : ℝ) : ℂ)) :=
  (Pk_cont Λ).mul (Complex.continuous_ofReal.comp Real.continuous_exp)

lemma Kf_intOn (Λ : ℝ) (hΛ : 0 < Λ) (x : ℝ) :
    IntegrableOn (fun t => Pk Λ t * ((Real.exp t : ℝ) : ℂ)) (Set.Iic x) := by
  have h : IntegrableOn (fun t => Real.exp x * ‖Pk Λ t‖) (Set.Iic x) :=
    ((Pk_integrable Λ hΛ).norm.const_mul _).integrableOn
  refine h.mono' (Kf_cont_integrand Λ).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Iic]
  filter_upwards with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) (norm_nonneg _)

lemma Kf_hasDeriv (Λ : ℝ) (hΛ : 0 < Λ) (x : ℝ) :
    HasDerivAt (Kf Λ) (Pk Λ x * ((Real.exp x : ℝ) : ℂ)) x := by
  have e : Kf Λ = fun y => Kf Λ 0 + ∫ t in (0 : ℝ)..y, Pk Λ t * ((Real.exp t : ℝ) : ℂ) := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic (Kf_intOn Λ hΛ 0) (Kf_intOn Λ hΛ y)]
    unfold Kf; ring
  rw [e]
  exact ((Kf_cont_integrand Λ).integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _

lemma cv_closed (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) (v : ℝ) :
    cv a X Λ v = ((Real.exp (-v) : ℝ) : ℂ) *
      ∑ n ∈ Finset.Icc X (4 * X), a n * Kf Λ (v - Real.log n) := by
  rw [cv_apply, fv_eq a X hX]
  have key : ∀ n : ℕ, ∀ t : ℝ, Pk Λ t * (a n * phi (Real.log n) (v - t)) =
      (a n * ((Real.exp (-v) : ℝ) : ℂ)) *
        Set.indicator (Set.Iio (v - Real.log n)) (fun t => Pk Λ t * ((Real.exp t : ℝ) : ℂ)) t := by
    intro n t
    unfold phi
    by_cases h : t < v - Real.log n
    · rw [Set.indicator_of_mem (show v - t ∈ Set.Ioi (Real.log n) by
          simp only [Set.mem_Ioi]; linarith),
        Set.indicator_of_mem (show t ∈ Set.Iio (v - Real.log n) from h)]
      rw [show -(v - t) = -v + t by ring, Real.exp_add]; push_cast; ring
    · rw [Set.indicator_of_notMem (show v - t ∉ Set.Ioi (Real.log n) by
          simp only [Set.mem_Ioi]; linarith),
        Set.indicator_of_notMem (show t ∉ Set.Iio (v - Real.log n) from h)]
      ring
  have hint : ∀ n ∈ Finset.Icc X (4 * X), Integrable (fun t => (a n * ((Real.exp (-v) : ℝ) : ℂ)) *
      Set.indicator (Set.Iio (v - Real.log n)) (fun t => Pk Λ t * ((Real.exp t : ℝ) : ℂ)) t) := by
    intro n _
    refine Integrable.const_mul ?_ _
    rw [integrable_indicator_iff measurableSet_Iio]
    exact (Kf_intOn Λ hΛ _).mono_set Set.Iio_subset_Iic_self
  simp_rw [Finset.mul_sum, key]
  rw [integral_finsetSum _ hint]
  apply Finset.sum_congr rfl; intro n _
  rw [integral_const_mul, integral_indicator measurableSet_Iio, Kf, integral_Iic_eq_integral_Iio]
  ring

/-- the derivative of `P_Λ * f` -/
noncomputable def dcv (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) (v : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc X (4 * X), a n * (((Real.exp (-Real.log n)) : ℝ) : ℂ) * Pk Λ (v - Real.log n)) -
    cv a X Λ v

lemma cv_hasDeriv (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) (v : ℝ) :
    HasDerivAt (cv a X Λ) (dcv a X Λ v) v := by
  have e : cv a X Λ = fun w => ((Real.exp (-w) : ℝ) : ℂ) *
      ∑ n ∈ Finset.Icc X (4 * X), a n * Kf Λ (w - Real.log n) := by
    funext w; exact cv_closed a X hX Λ hΛ w
  have h1 : HasDerivAt (fun w : ℝ => ((Real.exp (-w) : ℝ) : ℂ)) (((-Real.exp (-v)) : ℝ) : ℂ) v := by
    have := ((Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)).ofReal_comp
    simp only [Function.comp_def, mul_neg, mul_one] at this
    exact this
  have h2 : HasDerivAt (fun w => ∑ n ∈ Finset.Icc X (4 * X), a n * Kf Λ (w - Real.log n))
      (∑ n ∈ Finset.Icc X (4 * X), a n * (Pk Λ (v - Real.log n) *
        ((Real.exp (v - Real.log n) : ℝ) : ℂ))) v := by
    apply HasDerivAt.fun_sum
    intro n _
    exact ((Kf_hasDeriv Λ hΛ (v - Real.log n)).comp_sub_const v (Real.log n)).const_mul (a n)
  have h3 := h1.mul h2
  rw [e]
  refine h3.congr_deriv ?_
  unfold dcv
  have : ∀ n ∈ Finset.Icc X (4 * X), a n * (((Real.exp (-Real.log n)) : ℝ) : ℂ) * Pk Λ (v - Real.log n) =
      ((Real.exp (-v) : ℝ) : ℂ) * (a n * (Pk Λ (v - Real.log n) * ((Real.exp (v - Real.log n) : ℝ) : ℂ))) := by
    intro n _
    have : Real.exp (-Real.log n) = Real.exp (-v) * Real.exp (v - Real.log n) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; push_cast; ring
  rw [cv_closed a X hX Λ hΛ v, Finset.sum_congr rfl this, ← Finset.mul_sum, Complex.ofReal_neg]
  ring

lemma memLp_two_of_bdd (f : ℝ → ℂ) (hi : Integrable f) (M : ℝ) (hM : ∀ v, ‖f v‖ ≤ M) :
    MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  refine (hi.norm.const_mul M).mono' (hi.aestronglyMeasurable.norm.pow 2) ?_
  filter_upwards with v
  have h1 := hM v
  have h0 := norm_nonneg (f v)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith

lemma fourier_add' (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun v => f v + g v) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_add]
  exact integral_add (integrable_exp_smul ξ _ hf) (integrable_exp_smul ξ _ hg)

lemma fourier_sub' (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun v => f v - g v) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_sub]
  exact integral_sub (integrable_exp_smul ξ _ hf) (integrable_exp_smul ξ _ hg)

lemma dcv_cont (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) : Continuous (dcv a X Λ) := by
  unfold dcv
  refine Continuous.sub ?_ (cv_cont a X hX Λ hΛ)
  refine continuous_finsetSum _ (fun n _ => ?_)
  exact continuous_const.mul ((Pk_cont Λ).comp (continuous_id.sub continuous_const))

lemma dcv_integrable (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) :
    Integrable (dcv a X Λ) := by
  unfold dcv
  refine Integrable.sub ?_ (cv_integrable a X hX Λ hΛ)
  refine integrable_finsetSum _ (fun n _ => ?_)
  exact ((Pk_integrable Λ hΛ).comp_sub_right _).const_mul _

lemma dcv_norm_le (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ)
    (v : ℝ) : ‖dcv a X Λ v‖ ≤ (4 * X + 1) * (Λ / 2) + 4 := by
  unfold dcv
  refine (norm_sub_le _ _).trans (add_le_add ?_ (cv_norm_le a ha X hX Λ hΛ v))
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc X (4 * X), ‖a n * (((Real.exp (-Real.log n)) : ℝ) : ℂ) * Pk Λ (v - Real.log n)‖
      ≤ ∑ _n ∈ Finset.Icc X (4 * X), (Λ / 2) := by
        apply Finset.sum_le_sum; intro n hn
        have hn1 : (1 : ℝ) ≤ n := by
          have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show 1 ≤ n by omega)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 : Real.exp (-Real.log n) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_nonpos]; exact Real.log_nonneg hn1
        have h2 := Pk_norm_le Λ hΛ (v - Real.log n)
        have h3 : ‖a n‖ * Real.exp (-Real.log n) ≤ 1 :=
          by nlinarith [ha n, norm_nonneg (a n), Real.exp_pos (-Real.log n)]
        nlinarith [norm_nonneg (Pk Λ (v - Real.log n)), norm_nonneg (a n), Real.exp_pos (-Real.log n)]
    _ ≤ (4 * X + 1) * (Λ / 2) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        have : ((4 * X + 1 - X : ℕ) : ℝ) = 3 * X + 1 := by
          rw [show 4 * X + 1 - X = 3 * X + 1 by omega]; push_cast; ring
        rw [this]; have : (0:ℝ) ≤ X := Nat.cast_nonneg X; linarith

lemma cv_differentiable (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) :
    Differentiable ℝ (cv a X Λ) := fun v => (cv_hasDeriv a X hX Λ hΛ v).differentiableAt

lemma deriv_cv (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) :
    deriv (cv a X Λ) = dcv a X Λ := by
  funext v; exact (cv_hasDeriv a X hX Λ hΛ v).deriv

lemma fourier_dcv (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) (ξ : ℝ) :
    𝓕 (dcv a X Λ) ξ = (2 * Real.pi * ξ : ℝ) * I * 𝓕 (cv a X Λ) ξ := by
  have := Real.fourier_deriv (cv_integrable a X hX Λ hΛ) (cv_differentiable a X hX Λ hΛ)
    (by rw [deriv_cv a X hX Λ hΛ]; exact dcv_integrable a X hX Λ hΛ)
  rw [deriv_cv a X hX Λ hΛ] at this
  rw [this]; simp only [smul_eq_mul]; push_cast; ring

lemma tail_bound' (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) (B : ℝ)
    (w : ℝ → ℝ) (hwl : ∀ t : ℝ, 0 < t → w t ≤ (Λ / t) ^ 2)
    (hφi : Integrable (fun t => Fq a X t * w t))
    (hB : ∀ T : ℝ, Λ ≤ T → Λ / T * ∫ t in T..(2 * T), Fq a X t ≤ B) :
    ∫ t in Set.Ioi Λ, Fq a X t * w t ≤ 2 * B := by
  set φ : ℝ → ℝ := fun t => Fq a X t * w t with hφ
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
      refine (hwl t ht0).trans ?_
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

lemma smooth_eq (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) (S : ℝ → ℂ)
    (hS : ∀ y : ℝ, S y = ∑ n ∈ (Finset.Icc X (4 * X)).filter (fun n : ℕ => (n : ℝ) < y), a n)
    (y : ℝ) (hy : 0 < y) :
    (∫ u : ℝ, S (y * Real.exp (-u)) * ((Real.exp u * (Λ / 2 * Real.exp (-(Λ * |u|))) : ℝ) : ℂ)) =
      (y : ℂ) * cv a X Λ (Real.log y) := by
  have hSS : ∀ z, S z = Ssum a X z := fun z => by rw [hS]; rfl
  rw [cv_apply, ← integral_const_mul]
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
  exact integral_congr_ae (Filter.Eventually.of_forall h2)

/-- the (one-sided) derivative of the Poisson kernel: `-Λ sgn(u) P_Λ(u)` -/
noncomputable def Pd (Λ : ℝ) (u : ℝ) : ℂ := if 0 < u then -(Λ : ℂ) * Pk Λ u else (Λ : ℂ) * Pk Λ u

lemma Pk_hasDeriv (Λ x : ℝ) (hx : x ≠ 0) : HasDerivAt (Pk Λ) (Pd Λ x) x := by
  have hid : ∀ y : ℝ, HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := fun y => by
    simpa using (hasDerivAt_id y).ofReal_comp
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have h : HasDerivAt (fun y : ℝ => (Λ / 2 : ℂ) * Complex.exp ((Λ : ℂ) * y))
        ((Λ / 2 : ℂ) * (Complex.exp ((Λ : ℂ) * x) * ((Λ : ℂ) * 1))) x :=
      (((hid x).const_mul (Λ : ℂ)).cexp).const_mul _
    have he : Pk Λ =ᶠ[nhds x] fun y : ℝ => (Λ / 2 : ℂ) * Complex.exp ((Λ : ℂ) * y) := by
      filter_upwards [Iio_mem_nhds hneg] with y hy using Pk_Iic Λ y (le_of_lt hy)
    refine (h.congr_of_eventuallyEq he).congr_deriv ?_
    rw [Pd, if_neg (not_lt.mpr hneg.le), Pk_Iic Λ x hneg.le]; ring
  · have h : HasDerivAt (fun y : ℝ => (Λ / 2 : ℂ) * Complex.exp ((-Λ : ℂ) * y))
        ((Λ / 2 : ℂ) * (Complex.exp ((-Λ : ℂ) * x) * ((-Λ : ℂ) * 1))) x :=
      (((hid x).const_mul (-Λ : ℂ)).cexp).const_mul _
    have he : Pk Λ =ᶠ[nhds x] fun y : ℝ => (Λ / 2 : ℂ) * Complex.exp ((-Λ : ℂ) * y) := by
      filter_upwards [Ioi_mem_nhds hpos] with y hy using Pk_Ioi Λ y hy
    refine (h.congr_of_eventuallyEq he).congr_deriv ?_
    rw [Pd, if_pos hpos, Pk_Ioi Λ x hpos]; ring

lemma Pd_meas (Λ : ℝ) : Measurable (Pd Λ) :=
  Measurable.ite measurableSet_Ioi ((Pk_cont Λ).measurable.const_mul _)
    ((Pk_cont Λ).measurable.const_mul _)

lemma Pd_norm (Λ : ℝ) (hΛ : 0 < Λ) (u : ℝ) : ‖Pd Λ u‖ = Λ * ‖Pk Λ u‖ := by
  unfold Pd
  split_ifs <;> simp [abs_of_pos hΛ]

lemma Pd_integrable (Λ : ℝ) (hΛ : 0 < Λ) : Integrable (Pd Λ) := by
  refine ((Pk_integrable Λ hΛ).norm.const_mul Λ).mono' (Pd_meas Λ).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Pd_norm Λ hΛ u]

lemma Pd_norm_le (Λ : ℝ) (hΛ : 0 < Λ) (u : ℝ) : ‖Pd Λ u‖ ≤ Λ * (Λ / 2) := by
  rw [Pd_norm Λ hΛ u]
  exact mul_le_mul_of_nonneg_left (Pk_norm_le Λ hΛ u) hΛ.le

lemma fourier_Pd (Λ : ℝ) (hΛ : 0 < Λ) (ξ : ℝ) :
    𝓕 (Pd Λ) ξ = ((2 * Real.pi * ξ : ℝ) : ℂ) * I * (Λ ^ 2 / (Λ ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2) : ℝ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set e : ℝ → ℂ := fun u => Complex.exp (↑(-2 * Real.pi * u * ξ) * I) • Pd Λ u with he
  have eR : ∀ u ∈ Set.Ioi (0 : ℝ), e u =
      (-(Λ : ℂ) * (Λ / 2 : ℂ)) * Complex.exp ((-Λ - 2 * Real.pi * ξ * I) * u) := by
    intro u hu
    simp only [he]; rw [Pd, if_pos (show (0:ℝ) < u from hu), Pk_Ioi Λ u hu, smul_eq_mul]
    have : Complex.exp ((-Λ - 2 * Real.pi * ξ * I) * u) =
        Complex.exp (↑(-2 * Real.pi * u * ξ) * I) * Complex.exp ((-Λ : ℂ) * u) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have eL : ∀ u ∈ Set.Iic (0 : ℝ), e u =
      ((Λ : ℂ) * (Λ / 2 : ℂ)) * Complex.exp ((Λ - 2 * Real.pi * ξ * I) * u) := by
    intro u hu
    simp only [he]; rw [Pd, if_neg (not_lt.mpr (show u ≤ 0 from hu)), Pk_Iic Λ u hu, smul_eq_mul]
    have : Complex.exp ((Λ - 2 * Real.pi * ξ * I) * u) =
        Complex.exp (↑(-2 * Real.pi * u * ξ) * I) * Complex.exp ((Λ : ℂ) * u) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have iR' : IntegrableOn (fun u : ℝ => (-(Λ : ℂ) * (Λ / 2 : ℂ)) *
      Complex.exp ((-Λ - 2 * Real.pi * ξ * I) * u)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := (-Λ - 2 * Real.pi * ξ * I)) (by simp; linarith) 0).const_mul _
  have iL' : IntegrableOn (fun u : ℝ => ((Λ : ℂ) * (Λ / 2 : ℂ)) *
      Complex.exp ((Λ - 2 * Real.pi * ξ * I) * u)) (Set.Iic 0) :=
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
  have hC' : ((Λ : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hC
  push_cast
  field_simp
  ring_nf
  have hD : ((Λ : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * 4) ≠ 0 := by
    rw [show ((Λ : ℂ) ^ 2 + (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * 4) =
      (Λ : ℂ) ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 by ring]; exact hC'
  rw [show I ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
  field_simp
  ring

lemma fourier_shift (f : ℝ → ℂ) (c ξ : ℝ) :
    𝓕 (fun v => f (v - c)) ξ = Complex.exp (↑(-2 * Real.pi * c * ξ) * I) * 𝓕 f ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  have := integral_add_right_eq_self (μ := volume)
    (fun v => Complex.exp (↑(-2 * Real.pi * v * ξ) * I) • f (v - c)) c
  rw [← this]
  congr 1; funext w
  simp only [add_sub_cancel_right, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

lemma fourier_trans_sum (P : ℝ → ℂ) (hP : Integrable P) (s : Finset ℕ) (k : ℕ → ℂ) (c : ℕ → ℝ)
    (ξ : ℝ) : 𝓕 (fun v => ∑ n ∈ s, k n * P (v - c n)) ξ =
      (∑ n ∈ s, k n * Complex.exp (↑(-2 * Real.pi * c n * ξ) * I)) * 𝓕 P ξ := by
  have hi : ∀ n ∈ s, Integrable (fun v => k n * P (v - c n)) :=
    fun n _ => (hP.comp_sub_right _).const_mul _
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum _ (fun n hn => integrable_exp_smul ξ _ (hi n hn)), Finset.sum_mul]
  apply Finset.sum_congr rfl; intro n _
  have e : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * ξ) * I) • (k n * P (v - c n)) =
      k n * (Complex.exp (↑(-2 * Real.pi * v * ξ) * I) • P (v - c n)) := by
    intro v; simp only [smul_eq_mul]; ring
  simp_rw [e]
  rw [integral_const_mul, ← Real.fourier_real_eq_integral_exp_smul, fourier_shift P (c n) ξ]
  ring

/-! ## `u = g + g'` for a single smoothing, and its derivative -/

/-- `u = P_Λ * f + (P_Λ * f)' = ∑ a_n n⁻¹ P_Λ(v - log n)` -/
noncomputable def ue (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) (v : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc X (4 * X), a n * (((Real.exp (-Real.log n)) : ℝ) : ℂ) * Pk Λ (v - Real.log n)

/-- `u' = ∑ a_n n⁻¹ P_Λ'(v - log n)` (off the points `log n`) -/
noncomputable def ud (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) (v : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc X (4 * X), a n * (((Real.exp (-Real.log n)) : ℝ) : ℂ) * Pd Λ (v - Real.log n)

lemma ue_eq (a : ℕ → ℂ) (X : ℕ) (Λ v : ℝ) : ue a X Λ v = cv a X Λ v + dcv a X Λ v := by
  unfold ue dcv; ring

lemma ue_cont (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) : Continuous (ue a X Λ) := by
  unfold ue
  exact continuous_finsetSum _ (fun n _ =>
    continuous_const.mul ((Pk_cont Λ).comp (continuous_id.sub continuous_const)))

lemma ud_meas (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) : Measurable (ud a X Λ) := by
  unfold ud
  exact Finset.measurable_sum _ (fun n _ =>
    measurable_const.mul ((Pd_meas Λ).comp (measurable_id.sub measurable_const)))

lemma ud_integrable (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) (hΛ : 0 < Λ) : Integrable (ud a X Λ) := by
  unfold ud
  exact integrable_finsetSum _ (fun n _ => ((Pd_integrable Λ hΛ).comp_sub_right _).const_mul _)

lemma ud_norm_le (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (Λ : ℝ) (hΛ : 0 < Λ) (v : ℝ) :
    ‖ud a X Λ v‖ ≤ (4 * X + 1) * (Λ * (Λ / 2)) := by
  unfold ud
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc X (4 * X), ‖a n * (((Real.exp (-Real.log n)) : ℝ) : ℂ) * Pd Λ (v - Real.log n)‖
      ≤ ∑ _n ∈ Finset.Icc X (4 * X), (Λ * (Λ / 2)) := by
        apply Finset.sum_le_sum; intro n hn
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have h1 : Real.exp (-Real.log n) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_nonpos]; exact Real.log_natCast_nonneg n
        have h2 := Pd_norm_le Λ hΛ (v - Real.log n)
        have h3 : ‖a n‖ * Real.exp (-Real.log n) ≤ 1 :=
          by nlinarith [ha n, norm_nonneg (a n), Real.exp_pos (-Real.log n)]
        have h4 : 0 ≤ ‖a n‖ * Real.exp (-Real.log n) := by positivity
        calc ‖a n‖ * Real.exp (-Real.log n) * ‖Pd Λ (v - Real.log n)‖ ≤ 1 * (Λ * (Λ / 2)) :=
              mul_le_mul h3 h2 (norm_nonneg _) zero_le_one
          _ = Λ * (Λ / 2) := one_mul _
    _ ≤ (4 * X + 1) * (Λ * (Λ / 2)) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : ((4 * X + 1 - X : ℕ) : ℝ) ≤ 4 * X + 1 := by
          have := Nat.sub_le (4 * X + 1) X
          exact_mod_cast this
        exact this

lemma ud_memLp (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (Λ : ℝ) (hΛ : 0 < Λ) :
    MemLp (ud a X Λ) 2 :=
  memLp_two_of_bdd _ (ud_integrable a X Λ hΛ) _ (ud_norm_le a ha X Λ hΛ)

lemma fourier_ue (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) (ξ : ℝ) :
    𝓕 (ue a X Λ) ξ = (1 + (2 * Real.pi * ξ : ℝ) * I) * 𝓕 (fv a X) ξ * 𝓕 (Pk Λ) ξ := by
  have e : ue a X Λ = fun v => cv a X Λ v + dcv a X Λ v := funext (ue_eq a X Λ)
  rw [e, fourier_add' (cv a X Λ) (dcv a X Λ) (cv_integrable a X hX Λ hΛ)
    (dcv_integrable a X hX Λ hΛ), fourier_dcv a X hX Λ hΛ]
  have k : 𝓕 (cv a X Λ) ξ = 𝓕 (Pk Λ) ξ * 𝓕 (fv a X) ξ :=
    Real.fourier_mul_convolution_eq (Pk_integrable Λ hΛ) (fv_integrable a X hX) ξ
  rw [k]; ring

lemma fourier_ud (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) (hΛ : 0 < Λ) (ξ : ℝ) :
    𝓕 (ud a X Λ) ξ = (2 * Real.pi * ξ : ℝ) * I * 𝓕 (ue a X Λ) ξ := by
  have h1 : 𝓕 (ud a X Λ) ξ = (∑ n ∈ Finset.Icc X (4 * X), (a n * (((Real.exp (-Real.log n)) : ℝ) : ℂ)) *
      Complex.exp (↑(-2 * Real.pi * Real.log n * ξ) * I)) * 𝓕 (Pd Λ) ξ :=
    fourier_trans_sum (Pd Λ) (Pd_integrable Λ hΛ) _ (fun n => a n * (((Real.exp (-Real.log n)) : ℝ) : ℂ))
      (fun n => Real.log n) ξ
  have h2 : 𝓕 (ue a X Λ) ξ = (∑ n ∈ Finset.Icc X (4 * X), (a n * (((Real.exp (-Real.log n)) : ℝ) : ℂ)) *
      Complex.exp (↑(-2 * Real.pi * Real.log n * ξ) * I)) * 𝓕 (Pk Λ) ξ :=
    fourier_trans_sum (Pk Λ) (Pk_integrable Λ hΛ) _ (fun n => a n * (((Real.exp (-Real.log n)) : ℝ) : ℂ))
      (fun n => Real.log n) ξ
  rw [h1, h2, fourier_Pd Λ hΛ, fourier_Pk Λ hΛ]
  ring

/-- the weight `t² (Λ²/(Λ²+t²))²` -/
noncomputable def wd (Λ t : ℝ) : ℝ := t ^ 2 * (Λ ^ 2 / (Λ ^ 2 + t ^ 2)) ^ 2

noncomputable def Wd (a : ℕ → ℂ) (X : ℕ) (Λ t : ℝ) : ℝ := ‖Adir a X (1 + t * I)‖ ^ 2 * wd Λ t

lemma fourier_ud_norm (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) (ξ : ℝ) :
    ‖𝓕 (ud a X Λ) ξ‖ ^ 2 = Wd a X Λ (2 * Real.pi * ξ) := by
  rw [fourier_ud a X Λ hΛ, fourier_ue a X hX Λ hΛ, fourier_fv a X hX, fourier_Pk Λ hΛ]
  set t : ℝ := 2 * Real.pi * ξ with ht
  have e3 : (1 + (t : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have e1 : Λ ^ 2 / (Λ ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2) = Λ ^ 2 / (Λ ^ 2 + t ^ 2) := by
    rw [ht]; ring
  rw [e1, mul_div_cancel₀ _ e3]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I]
  unfold Wd wd Adir
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [mul_pow, sq_abs, mul_one, div_pow]
  ring

lemma integral_ud_sq (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∫ v, ‖ud a X Λ v‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ t, Wd a X Λ t := by
  rw [← (plancherel _ (ud_integrable a X Λ hΛ) (ud_memLp a ha X Λ hΛ)).2]
  simp_rw [fourier_ud_norm a X hX Λ hΛ]
  rw [Measure.integral_comp_mul_left (fun t => Wd a X Λ t) (2 * Real.pi)]
  rw [abs_of_pos (by positivity), smul_eq_mul]

lemma wd_nonneg (Λ t : ℝ) : 0 ≤ wd Λ t := by unfold wd; positivity

lemma wd_le_sq (Λ t : ℝ) (hΛ : 0 < Λ) : wd Λ t ≤ t ^ 2 := by
  unfold wd
  have h0 : (0 : ℝ) < Λ ^ 2 + t ^ 2 := by positivity
  have h1 : Λ ^ 2 / (Λ ^ 2 + t ^ 2) ≤ 1 := by rw [div_le_one h0]; nlinarith [sq_nonneg t]
  have h2 : 0 ≤ Λ ^ 2 / (Λ ^ 2 + t ^ 2) := by positivity
  have h3 : (Λ ^ 2 / (Λ ^ 2 + t ^ 2)) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg t]

lemma wd_le_large (Λ t : ℝ) (hΛ : 0 < Λ) (ht : 0 < t) : wd Λ t / Λ ^ 2 ≤ (Λ / t) ^ 2 := by
  unfold wd
  have h0 : (0 : ℝ) < Λ ^ 2 + t ^ 2 := by positivity
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show t ^ 2 * ((Λ ^ 2) ^ 2 / (Λ ^ 2 + t ^ 2) ^ 2) * t ^ 2 =
    t ^ 2 * (Λ ^ 2) ^ 2 * t ^ 2 / (Λ ^ 2 + t ^ 2) ^ 2 by ring, div_le_iff₀ (by positivity)]
  have h4 : t ^ 4 ≤ (Λ ^ 2 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg Λ]
  have h5 : 0 ≤ Λ ^ 2 * Λ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 h5]

lemma wd_le_inv (Λ t : ℝ) (hΛ : 1 ≤ Λ) : wd Λ t ≤ Λ ^ 4 * (1 + t ^ 2)⁻¹ := by
  unfold wd
  have h0 : (0 : ℝ) < Λ ^ 2 + t ^ 2 := by positivity
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [div_pow, ← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (by positivity) h1]
  have hΛ2 : 1 ≤ Λ ^ 2 := by nlinarith
  have a1 : t ^ 2 * (1 + t ^ 2) ≤ (Λ ^ 2 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
  have a2 : 0 ≤ (Λ ^ 2) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left a1 a2
  nlinarith [this]

lemma wd_cont (Λ : ℝ) (hΛ : 0 < Λ) : Continuous (wd Λ) := by
  unfold wd
  refine continuous_id.pow 2 |>.mul ((Continuous.div continuous_const (by fun_prop)
    (fun t => by positivity)).pow 2)

lemma Wd_cont (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) : Continuous (Wd a X Λ) := by
  unfold Wd
  exact ((Adir_cont a X hX (fun z => 1 + z * I) (by fun_prop)).norm.pow 2).mul (wd_cont Λ hΛ)

lemma Wd_integrable (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    Integrable (Wd a X Λ) := by
  refine (integrable_inv_one_add_sq.const_mul (16 * Λ ^ 4)).mono'
    (Wd_cont a X hX Λ (by linarith)).aestronglyMeasurable ?_
  filter_upwards with t
  unfold Wd
  have h1 := Adir_norm_le a ha X hX (1 + t * I) (by simp)
  have h2 := wd_le_inv Λ t hΛ
  have h3 := wd_nonneg Λ t
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h4 : ‖Adir a X (1 + t * I)‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg (Adir a X (1 + t * I))]
  calc ‖Adir a X (1 + t * I)‖ ^ 2 * wd Λ t ≤ 16 * (Λ ^ 4 * (1 + t ^ 2)⁻¹) :=
        mul_le_mul h4 h2 h3 (by norm_num)
    _ = 16 * Λ ^ 4 * (1 + t ^ 2)⁻¹ := by ring

lemma Wd_pair (a : ℕ → ℂ) (X : ℕ) (Λ t : ℝ) : Wd a X Λ t + Wd a X Λ (-t) = Fq a X t * wd Λ t := by
  unfold Wd Fq
  have e1 : wd Λ (-t) = wd Λ t := by unfold wd; ring
  have e2 : Adir a X (1 + ((-t : ℝ) : ℂ) * I) = Adir a X (1 - (t : ℂ) * I) := by
    congr 1; push_cast; ring
  rw [e1, e2]; ring

lemma Wd_sym (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∫ t, Wd a X Λ t = ∫ t in Set.Ioi 0, Fq a X t * wd Λ t := by
  have hi := Wd_integrable a ha X hX Λ hΛ
  rw [← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  have e : ∫ t in Set.Iic 0, Wd a X Λ t = ∫ t in Set.Ioi 0, Wd a X Λ (-t) := by
    have := integral_comp_neg_Iic 0 (fun t => Wd a X Λ (-t))
    simpa using this
  rw [e, ← integral_add hi.comp_neg.integrableOn hi.integrableOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only
  rw [← Wd_pair]; ring

lemma low_bound (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ B : ℝ) (hΛ : 1 ≤ Λ)
    (hB : ∀ T' : ℝ, Λ ≤ T' → Λ / T' * ∫ t in T'..(2 * T'), Fq a X t ≤ B) :
    ∫ v, ‖ud a X Λ v‖ ^ 2 ≤ (2 * Real.pi)⁻¹ * (Λ ^ 2 * ((∫ t in (0 : ℝ)..Λ, Fq a X t) + 2 * B)) := by
  have hΛ0 : 0 < Λ := by linarith
  have hFc := Fq_cont a X hX
  have hφi : Integrable (fun t => Fq a X t * wd Λ t) := by
    refine (integrable_inv_one_add_sq.const_mul (32 * Λ ^ 4)).mono'
      ((hFc.mul (wd_cont Λ hΛ0)).aestronglyMeasurable) ?_
    filter_upwards with t
    have h3 := Fq_le a ha X hX t
    have h0 := Fq_nonneg a X t
    have h4 := wd_le_inv Λ t hΛ
    have h5 := wd_nonneg Λ t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc Fq a X t * wd Λ t ≤ 32 * (Λ ^ 4 * (1 + t ^ 2)⁻¹) := mul_le_mul h3 h4 h5 (by norm_num)
      _ = 32 * Λ ^ 4 * (1 + t ^ 2)⁻¹ := by ring
  rw [integral_ud_sq a ha X hX Λ hΛ0, Wd_sym a ha X hX Λ hΛ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd1 : Disjoint (Set.Ioc 0 Λ) (Set.Ioi Λ) := by
    rw [Set.disjoint_left]; intro t h1 h2; exact absurd h1.2 (not_le.mpr h2)
  have s1 : ∫ t in Set.Ioi 0, Fq a X t * wd Λ t =
      (∫ t in Set.Ioc 0 Λ, Fq a X t * wd Λ t) + ∫ t in Set.Ioi Λ, Fq a X t * wd Λ t := by
    rw [← setIntegral_union hd1 measurableSet_Ioi hφi.integrableOn hφi.integrableOn,
      Set.Ioc_union_Ioi_eq_Ioi hΛ0.le]
  have b1 : ∫ t in Set.Ioc 0 Λ, Fq a X t * wd Λ t ≤ Λ ^ 2 * ∫ t in (0 : ℝ)..Λ, Fq a X t := by
    rw [intervalIntegral.integral_of_le hΛ0.le, ← integral_const_mul]
    apply setIntegral_mono_on hφi.integrableOn
      ((hFc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _) measurableSet_Ioc
    intro t ht
    rw [mul_comm (Λ ^ 2)]
    apply mul_le_mul_of_nonneg_left _ (Fq_nonneg a X t)
    refine (wd_le_sq Λ t hΛ0).trans ?_
    exact pow_le_pow_left₀ ht.1.le ht.2 2
  have b2 : ∫ t in Set.Ioi Λ, Fq a X t * (wd Λ t / Λ ^ 2) ≤ 2 * B :=
    tail_bound' a X hX Λ hΛ0 B (fun t => wd Λ t / Λ ^ 2) (fun t ht => wd_le_large Λ t hΛ0 ht)
      (by
        have := hφi.div_const (Λ ^ 2)
        refine this.congr (Filter.Eventually.of_forall fun t => ?_)
        simp only; ring) hB
  have b2' : ∫ t in Set.Ioi Λ, Fq a X t * wd Λ t = Λ ^ 2 * ∫ t in Set.Ioi Λ, Fq a X t * (wd Λ t / Λ ^ 2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi; intro t _
    simp only
    field_simp
  rw [s1, b2']
  have : Λ ^ 2 * ∫ t in Set.Ioi Λ, Fq a X t * (wd Λ t / Λ ^ 2) ≤ Λ ^ 2 * (2 * B) :=
    mul_le_mul_of_nonneg_left b2 (by positivity)
  nlinarith [this, b1]

/-! ## Back to `y = e^v` for the low frequencies -/

/-- `S_Λ(y) = y (P_Λ * f)(log y)` -/
noncomputable def Gs (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) (y : ℝ) : ℂ := (y : ℂ) * cv a X Λ (Real.log y)

/-- `S_Λ'(y) = u(log y)` -/
noncomputable def Uy (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) (z : ℝ) : ℂ := ue a X Λ (Real.log z)

/-- `S_Λ''(y) = u'(log y)/y` (off the integers) -/
noncomputable def Udy (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) (z : ℝ) : ℂ := ((z⁻¹ : ℝ) : ℂ) * ud a X Λ (Real.log z)

lemma Gs_hasDeriv (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (Gs a X Λ) (Uy a X Λ y) y := by
  have hc := (cv_hasDeriv a X hX Λ hΛ (Real.log y)).scomp y (Real.hasDerivAt_log hy.ne')
  have hid : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := by
    simpa using (hasDerivAt_id y).ofReal_comp
  have := hid.mul hc
  refine this.congr_deriv ?_
  unfold Uy
  rw [ue_eq, Complex.real_smul]
  have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  field_simp
  simp only [Function.comp_apply]

lemma Uy_contOn (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) : ContinuousOn (Uy a X Λ) (Set.Ioi 0) :=
  (ue_cont a X Λ).comp_continuousOn (Real.continuousOn_log.mono (fun z (hz : 0 < z) => hz.ne'))

lemma Uy_hasDeriv (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (z : ℝ) (hz : 0 < z)
    (hzn : ∀ n ∈ Finset.Icc X (4 * X), z ≠ n) : HasDerivAt (Uy a X Λ) (Udy a X Λ z) z := by
  have hd : ∀ n ∈ Finset.Icc X (4 * X), HasDerivAt
      (fun w => a n * (((Real.exp (-Real.log n)) : ℝ) : ℂ) * Pk Λ (Real.log w - Real.log n))
      (a n * (((Real.exp (-Real.log n)) : ℝ) : ℂ) * (z⁻¹ • Pd Λ (Real.log z - Real.log n))) z := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show 0 < n by omega)
    have hne : Real.log z - Real.log n ≠ 0 := by
      intro h
      exact hzn n hn (Real.log_injOn_pos (Set.mem_Ioi.mpr hz) (Set.mem_Ioi.mpr hn0) (sub_eq_zero.mp h))
    exact ((Pk_hasDeriv Λ _ hne).scomp z
      ((Real.hasDerivAt_log hz.ne').sub_const (Real.log n))).const_mul _
  have := HasDerivAt.fun_sum hd
  refine this.congr_deriv ?_
  unfold Udy ud
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n _
  rw [Complex.real_smul]; ring

lemma Udy_meas (a : ℕ → ℂ) (X : ℕ) (Λ : ℝ) : Measurable (Udy a X Λ) := by
  unfold Udy
  exact (Complex.measurable_ofReal.comp measurable_inv).mul ((ud_meas a X Λ).comp Real.measurable_log)

lemma Udy_norm_le (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (Λ : ℝ) (hΛ : 0 < Λ) (z : ℝ) (hz : 0 < z) :
    ‖Udy a X Λ z‖ ≤ z⁻¹ * ((4 * X + 1) * (Λ * (Λ / 2))) := by
  unfold Udy
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz)]
  exact mul_le_mul_of_nonneg_left (ud_norm_le a ha X Λ hΛ _) (inv_pos.mpr hz).le

lemma Udy_intOn (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (Λ : ℝ) (hΛ : 0 < Λ) (c d : ℝ)
    (hc : 0 < c) (_hcd : c ≤ d) : IntegrableOn (Udy a X Λ) (Set.Ioc c d) := by
  refine Measure.integrableOn_of_bounded (M := c⁻¹ * ((4 * X + 1) * (Λ * (Λ / 2))))
    measure_Ioc_lt_top.ne (Udy_meas a X Λ).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with z hz
  have hz0 : 0 < z := lt_trans hc hz.1
  refine (Udy_norm_le a ha X Λ hΛ z hz0).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact inv_anti₀ hc hz.1.le

lemma Uy_ftc (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) (c d : ℝ)
    (hc : 0 < c) (hcd : c ≤ d) : ∫ z in c..d, Udy a X Λ z = Uy a X Λ d - Uy a X Λ c := by
  refine integral_eq_of_hasDerivAt_off_countable_of_le _ _ hcd
    (Finset.countable_toSet ((Finset.Icc X (4 * X)).image (fun n : ℕ => (n : ℝ))))
    ((Uy_contOn a X Λ).mono (fun z hz => lt_of_lt_of_le hc hz.1)) ?_ ?_
  · intro z hz
    refine Uy_hasDeriv a X hX Λ z (lt_trans hc hz.1.1) (fun n hn hzn => hz.2 ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, hn, hzn.symm⟩)
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    exact Udy_intOn a ha X Λ hΛ c d hc hcd

lemma cs_interval' (φ : ℝ → ℝ) (a b : ℝ) (hab : a < b) (i1 : IntervalIntegrable φ volume a b)
    (i2 : IntervalIntegrable (fun x => φ x ^ 2) volume a b) :
    (∫ x in a..b, φ x) ^ 2 ≤ (b - a) * ∫ x in a..b, φ x ^ 2 := by
  set I := ∫ x in a..b, φ x with hI
  set J := ∫ x in a..b, φ x ^ 2 with hJ
  set A := I / (b - a) with hA
  have hpos : 0 < b - a := by linarith
  have h0 : 0 ≤ ∫ x in a..b, (φ x - A) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le (fun x _ => sq_nonneg _)
  have e : ∫ x in a..b, (φ x - A) ^ 2 = J - 2 * A * I + A ^ 2 * (b - a) := by
    have : ∀ x, (φ x - A) ^ 2 = (φ x ^ 2 - (2 * A) * φ x) + A ^ 2 := fun x => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e, hA] at h0
  have : J - 2 * (I / (b - a)) * I + (I / (b - a)) ^ 2 * (b - a) = (J * (b - a) - I ^ 2) / (b - a) := by
    field_simp; ring
  rw [this] at h0
  have := (div_nonneg_iff.mp h0)
  rcases this with ⟨h3, _⟩ | ⟨_, h4⟩
  · nlinarith
  · linarith

lemma prim_avg (ψ : ℝ → ℝ) (L R H M : ℝ) (hH : 0 ≤ H) (hLR : L + H ≤ R) (hRM : R + H ≤ M)
    (hi : IntervalIntegrable ψ volume L M) (h0 : ∀ z ∈ Set.Icc L M, 0 ≤ ψ z) :
    IntervalIntegrable (fun y => (∫ t in L..(y + H), ψ t) - ∫ t in L..y, ψ t) volume L R ∧
    ∫ y in L..R, ((∫ t in L..(y + H), ψ t) - ∫ t in L..y, ψ t) ≤ H * ∫ t in L..M, ψ t := by
  have hLM : L ≤ M := by linarith
  have hmem : ∀ z, L ≤ z → z ≤ M → z ∈ Set.uIcc L M := fun z h1 h2 => by
    rw [Set.uIcc_of_le hLM]; exact ⟨h1, h2⟩
  have hsub : ∀ c d, L ≤ c → c ≤ M → L ≤ d → d ≤ M → IntervalIntegrable ψ volume c d :=
    fun c d h1 h2 h3 h4 => hi.mono_set (Set.uIcc_subset_uIcc (hmem c h1 h2) (hmem d h3 h4))
  set Φ : ℝ → ℝ := fun z => ∫ t in L..z, ψ t with hΦ
  have hmono : MonotoneOn Φ (Set.Icc L M) := by
    intro z₁ hz₁ z₂ hz₂ hle
    have e := intervalIntegral.integral_interval_sub_left (hsub L z₂ le_rfl hLM hz₂.1 hz₂.2)
      (hsub L z₁ le_rfl hLM hz₁.1 hz₁.2)
    have : 0 ≤ ∫ t in z₁..z₂, ψ t := intervalIntegral.integral_nonneg hle
      (fun t ht => h0 t ⟨hz₁.1.trans ht.1, ht.2.trans hz₂.2⟩)
    simp only [hΦ]; linarith
  have hΦnn : ∀ z ∈ Set.Icc L M, 0 ≤ Φ z := by
    intro z hz
    have := hmono ⟨le_rfl, hLM⟩ hz hz.1
    simpa [hΦ] using this
  have hΦi : ∀ c d : ℝ, c ∈ Set.Icc L M → d ∈ Set.Icc L M → IntervalIntegrable Φ volume c d :=
    fun c d hc hd => (hmono.mono (Set.uIcc_subset_Icc hc hd)).intervalIntegrable
  have hm : ∀ z, L ≤ z → z ≤ M → z ∈ Set.Icc L M := fun z h1 h2 => ⟨h1, h2⟩
  have hshift : IntervalIntegrable (fun y => Φ (y + H)) volume L R := by
    have := hΦi (L + H) (R + H) (hm _ (by linarith) (by linarith)) (hm _ (by linarith) hRM)
    have := this.comp_add_right H
    simpa using this
  have hΦLR := hΦi L R (hm _ le_rfl hLM) (hm _ (by linarith) (by linarith))
  refine ⟨hshift.sub hΦLR, ?_⟩
  show ∫ y in L..R, (Φ (y + H) - Φ y) ≤ H * Φ M
  rw [intervalIntegral.integral_sub hshift hΦLR, intervalIntegral.integral_comp_add_right Φ H]
  have a1 := hΦi (L + H) R (hm _ (by linarith) (by linarith)) (hm _ (by linarith) (by linarith))
  have a2 := hΦi R (R + H) (hm _ (by linarith) (by linarith)) (hm _ (by linarith) hRM)
  have a3 := hΦi L (L + H) (hm _ le_rfl hLM) (hm _ (by linarith) (by linarith))
  rw [← intervalIntegral.integral_add_adjacent_intervals a1 a2,
    ← intervalIntegral.integral_add_adjacent_intervals a3 a1]
  have b1 : ∫ z in R..(R + H), Φ z ≤ ∫ z in R..(R + H), Φ M :=
    intervalIntegral.integral_mono_on (by linarith) a2 intervalIntegrable_const
      (fun z hz => hmono (hm z (by linarith [hz.1]) (by linarith [hz.2]))
        (hm _ hLM le_rfl) (by linarith [hz.2]))
  have b2 : 0 ≤ ∫ z in L..(L + H), Φ z :=
    intervalIntegral.integral_nonneg (by linarith)
      (fun z hz => hΦnn z (hm z hz.1 (by linarith [hz.2])))
  rw [intervalIntegral.integral_const, smul_eq_mul, show R + H - R = H by ring] at b1
  linarith

lemma change_var3 (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 2 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) :
    ∫ y in ((X : ℝ) - 1)..(3 * X), ‖Udy a X Λ y‖ ^ 2 ≤
      ((X : ℝ) - 1)⁻¹ * ∫ v, ‖ud a X Λ v‖ ^ 2 := by
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X - 1 := by linarith
  set M := (4 * X + 1) * (Λ * (Λ / 2)) with hM
  rw [intervalIntegral.integral_of_le (by linarith)]
  have himg : Real.exp '' Set.Ioc (Real.log (X - 1)) (Real.log (3 * X)) = Set.Ioc ((X : ℝ) - 1) (3 * X) := by
    rw [Real.image_exp_Ioc, Real.exp_log hX0, Real.exp_log (by linarith)]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun v _ => (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn]
  have e : ∀ v, |Real.exp v| • ‖Udy a X Λ (Real.exp v)‖ ^ 2 = Real.exp (-v) * ‖ud a X Λ v‖ ^ 2 := by
    intro v
    unfold Udy
    rw [smul_eq_mul, abs_of_pos (Real.exp_pos v), Real.log_exp, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.exp_pos v)), mul_pow, Real.exp_neg]
    have := Real.exp_pos v
    field_simp
  simp_rw [e]
  have hpt : ∀ v ∈ Set.Ioc (Real.log (X - 1)) (Real.log (3 * X)),
      Real.exp (-v) * ‖ud a X Λ v‖ ^ 2 ≤ ((X : ℝ) - 1)⁻¹ * ‖ud a X Λ v‖ ^ 2 := by
    intro v hv
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [Real.exp_neg]
    apply inv_anti₀ hX0
    rw [← Real.exp_log hX0]; exact Real.exp_le_exp.mpr hv.1.le
  have hgi : Integrable (fun v => ‖ud a X Λ v‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (ud_integrable a X Λ hΛ).aestronglyMeasurable).mp
      (ud_memLp a ha X Λ hΛ)
  have hli : IntegrableOn (fun v => Real.exp (-v) * ‖ud a X Λ v‖ ^ 2)
      (Set.Ioc (Real.log (X - 1)) (Real.log (3 * X))) := by
    refine Measure.integrableOn_of_bounded (M := ((X : ℝ) - 1)⁻¹ * M ^ 2) measure_Ioc_lt_top.ne ?_ ?_
    · exact ((Real.continuous_exp.comp continuous_neg).measurable.mul
        ((ud_meas a X Λ).norm.pow_const 2)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with v hv
      have h1 := hpt v hv
      have h2 := ud_norm_le a ha X Λ hΛ v
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  calc ∫ v in Set.Ioc (Real.log (X - 1)) (Real.log (3 * X)), Real.exp (-v) * ‖ud a X Λ v‖ ^ 2
      ≤ ∫ v in Set.Ioc (Real.log (X - 1)) (Real.log (3 * X)), ((X : ℝ) - 1)⁻¹ * ‖ud a X Λ v‖ ^ 2 :=
        setIntegral_mono_on hli (hgi.const_mul _).integrableOn measurableSet_Ioc hpt
    _ ≤ ∫ v, ((X : ℝ) - 1)⁻¹ * ‖ud a X Λ v‖ ^ 2 :=
        setIntegral_le_integral (hgi.const_mul _) (Filter.Eventually.of_forall fun v => by positivity)
    _ = ((X : ℝ) - 1)⁻¹ * ∫ v, ‖ud a X Λ v‖ ^ 2 := integral_const_mul _ _

lemma window_dev (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ : ℝ) (hΛ : 0 < Λ) (y : ℝ) (h : ℕ)
    (hy : 0 < y) (hh : 1 ≤ h) (N : ℝ)
    (hN : ∀ z ∈ Set.Icc y (y + h), ‖Uy a X Λ z - Uy a X Λ y‖ ≤ N) :
    ‖(Gs a X Λ (y + h) - Gs a X Λ y) / h - Uy a X Λ y‖ ≤ N := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hpos : Set.uIcc y (y + h) ⊆ Set.Ioi 0 := fun z hz =>
    lt_of_lt_of_le (lt_min hy (by linarith)) hz.1
  have hUi : IntervalIntegrable (Uy a X Λ) volume y (y + h) :=
    ((Uy_contOn a X Λ).mono hpos).intervalIntegrable
  have hftc : ∫ z in y..(y + h), Uy a X Λ z = Gs a X Λ (y + h) - Gs a X Λ y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => Gs_hasDeriv a X hX Λ hΛ z (hpos hz)) hUi
  have e : (Gs a X Λ (y + h) - Gs a X Λ y) / h - Uy a X Λ y =
      (∫ z in y..(y + h), (Uy a X Λ z - Uy a X Λ y)) / h := by
    rw [intervalIntegral.integral_sub hUi intervalIntegrable_const, intervalIntegral.integral_const,
      hftc, add_sub_cancel_left, Complex.real_smul]
    have : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
    push_cast
    field_simp
  rw [e, norm_div, Complex.norm_natCast, div_le_iff₀ hh0]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := y + h) (C := N)
    (f := fun z => Uy a X Λ z - Uy a X Λ y) (fun z hz => by
      rw [Set.uIoc_of_le (by linarith)] at hz
      exact hN z ⟨hz.1.le, hz.2⟩)
  rw [add_sub_cancel_left, abs_of_pos hh0] at this
  exact this

set_option maxHeartbeats 1000000 in
/-- **Low frequencies** (`H3` of the reduction of Matomäki–Radziwiłł's Lemma 14). -/
theorem H3_holds :
  ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → ∀ X h₁ h₂ : ℕ, 2 ≤ X → 1 ≤ h₁ → h₁ ≤ h₂ →
    h₂ ≤ X → ∀ T B : ℝ, 1 ≤ T → ∀ F : ℝ → ℝ,
    (∀ t : ℝ, F t = ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 +
      ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 - t * Complex.I))‖ ^ 2) →
    (∀ T' : ℝ, T ≤ T' → T / T' * ∫ t in T'..(2 * T'), F t ≤ B) →
    ∀ S G : ℝ → ℂ,
    (∀ y : ℝ, S y = ∑ n ∈ (Finset.Icc X (4 * X)).filter (fun n : ℕ => (n : ℝ) < y), a n) →
    (∀ y : ℝ, G y =
      ∫ u : ℝ, S (y * Real.exp (-u)) * ((Real.exp u * (T / 2 * Real.exp (-(T * |u|))) : ℝ) : ℂ)) →
    IntervalIntegrable (fun y : ℝ => ‖(G (y + h₁) - G y) / h₁ - (G (y + h₂) - G y) / h₂‖ ^ 2)
      volume ((X : ℝ) - 1) (2 * X - 1) ∧
    (1 / (X : ℝ)) * ∫ y in ((X : ℝ) - 1)..(2 * X - 1),
        ‖(G (y + h₁) - G y) / h₁ - (G (y + h₂) - G y) / h₂‖ ^ 2 ≤
      C * (h₂ * T / X) ^ 2 * ((∫ t in (0 : ℝ)..T, F t) + B) := by
  refine ⟨8 / Real.pi, by positivity, ?_⟩
  intro a ha X h₁ h₂ hX hh1 h12 h2X T B hT F hF hB S G hS hG
  have hX1 : 1 ≤ X := by omega
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hh1r : (1 : ℝ) ≤ h₁ := by exact_mod_cast hh1
  have h12r : (h₁ : ℝ) ≤ h₂ := by exact_mod_cast h12
  have h2Xr : (h₂ : ℝ) ≤ X := by exact_mod_cast h2X
  have hT0 : 0 < T := by linarith
  have hFfun : F = Fq a X := funext fun t => (hF t).trans rfl
  subst hFfun
  have hGG : ∀ y : ℝ, 0 < y → G y = Gs a X T y := by
    intro y hy; rw [hG, smooth_eq a X T S hS y hy]; rfl
  set L : ℝ := (X : ℝ) - 1 with hL
  set R : ℝ := 2 * (X : ℝ) - 1 with hR
  have hL0 : 0 < L := by rw [hL]; linarith
  have hLR : L ≤ R := by rw [hL, hR]; linarith
  set M := (4 * X + 1) * (T * (T / 2)) with hM
  set ψ : ℝ → ℝ := fun z => ‖Udy a X T z‖ ^ 2 with hψ
  have hψi : ∀ c d : ℝ, L ≤ c → c ≤ d → IntervalIntegrable ψ volume c d := by
    intro c d hc hcd
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    refine Measure.integrableOn_of_bounded (M := (L⁻¹ * M) ^ 2) measure_Ioc_lt_top.ne
      ((Udy_meas a X T).norm.pow_const 2).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with z hz
    have hz0 : 0 < z := by linarith [hz.1]
    have h1 := Udy_norm_le a ha X T hT0 z hz0
    have h2 : z⁻¹ ≤ L⁻¹ := inv_anti₀ hL0 (by linarith [hz.1])
    have h3 : ‖Udy a X T z‖ ≤ L⁻¹ * M := h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    rw [norm_pow, Real.norm_eq_abs, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hnUi : ∀ c d : ℝ, 0 < c → c ≤ d →
      IntervalIntegrable (fun z => ‖Udy a X T z‖) volume c d := by
    intro c d hc hcd
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    exact (Udy_intOn a ha X T hT0 c d hc hcd).norm
  -- the pointwise bound
  set Φ : ℝ → ℝ := fun z => ∫ t in L..z, ψ t with hΦ
  have hpt : ∀ y ∈ Set.Icc L R,
      ‖(G (y + h₁) - G y) / h₁ - (G (y + h₂) - G y) / h₂‖ ^ 2 ≤
        4 * (h₂ : ℝ) * (Φ (y + h₂) - Φ y) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hL0 hy.1
    set N := ∫ z in y..(y + h₂), ‖Udy a X T z‖ with hN
    have hNb : ∀ z ∈ Set.Icc y (y + h₂), ‖Uy a X T z - Uy a X T y‖ ≤ N := by
      intro z hz
      rw [← Uy_ftc a ha X hX1 T hT0 y z hy0 hz.1]
      refine (intervalIntegral.norm_integral_le_integral_norm hz.1).trans ?_
      exact intervalIntegral.integral_mono_interval le_rfl hz.1 hz.2
        (Filter.Eventually.of_forall fun z => norm_nonneg _) (hnUi y (y + h₂) hy0 (by linarith))
    have d1 := window_dev a X hX1 T hT0 y h₁ hy0 hh1 N
      (fun z hz => hNb z ⟨hz.1, by linarith [hz.2]⟩)
    have d2 := window_dev a X hX1 T hT0 y h₂ hy0 (le_trans hh1 h12) N hNb
    have hcs := cs_interval' (fun z => ‖Udy a X T z‖) y (y + h₂) (by linarith)
      (hnUi y (y + h₂) hy0 (by linarith)) (hψi y (y + h₂) hy.1 (by linarith))
    rw [add_sub_cancel_left] at hcs
    have hΦe : Φ (y + h₂) - Φ y = ∫ z in y..(y + h₂), ψ z :=
      intervalIntegral.integral_interval_sub_left (hψi L (y + h₂) le_rfl (by linarith [hy.1]))
        (hψi L y le_rfl hy.1)
    rw [hGG (y + h₁) (by linarith), hGG (y + h₂) (by linarith), hGG y hy0, hΦe]
    have htri : ‖(Gs a X T (y + h₁) - Gs a X T y) / h₁ - (Gs a X T (y + h₂) - Gs a X T y) / h₂‖ ≤ 2 * N := by
      have := norm_sub_le ((Gs a X T (y + h₁) - Gs a X T y) / h₁ - Uy a X T y)
        ((Gs a X T (y + h₂) - Gs a X T y) / h₂ - Uy a X T y)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    have hN0 : 0 ≤ N := intervalIntegral.integral_nonneg (by linarith) (fun z _ => norm_nonneg _)
    calc ‖(Gs a X T (y + h₁) - Gs a X T y) / h₁ - (Gs a X T (y + h₂) - Gs a X T y) / h₂‖ ^ 2
        ≤ (2 * N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = 4 * N ^ 2 := by ring
      _ ≤ 4 * ((h₂ : ℝ) * ∫ z in y..(y + h₂), ψ z) := mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ = 4 * (h₂ : ℝ) * ∫ z in y..(y + h₂), ψ z := by ring
  -- continuity of the window difference
  have hGc : ∀ y : ℝ, 0 < y → ContinuousAt (Gs a X T) y :=
    fun y hy => (Gs_hasDeriv a X hX1 T hT0 y hy).continuousAt
  have hcw : ContinuousOn (fun y : ℝ => ‖(Gs a X T (y + h₁) - Gs a X T y) / h₁ -
      (Gs a X T (y + h₂) - Gs a X T y) / h₂‖ ^ 2) (Set.Icc L R) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hL0 hy.1
    have c1 : ContinuousAt (fun y : ℝ => Gs a X T (y + h₁)) y :=
      ContinuousAt.comp (g := Gs a X T) (f := fun y : ℝ => y + (h₁ : ℝ))
        (hGc (y + h₁) (by linarith)) (by fun_prop)
    have c2 : ContinuousAt (fun y : ℝ => Gs a X T (y + h₂)) y :=
      ContinuousAt.comp (g := Gs a X T) (f := fun y : ℝ => y + (h₂ : ℝ))
        (hGc (y + h₂) (by linarith)) (by fun_prop)
    have c0 := hGc y hy0
    exact ((((c1.sub c0).div_const _).sub ((c2.sub c0).div_const _)).norm.pow 2).continuousWithinAt
  have hcw' : ContinuousOn (fun y : ℝ => ‖(G (y + h₁) - G y) / h₁ - (G (y + h₂) - G y) / h₂‖ ^ 2)
      (Set.Icc L R) := by
    refine hcw.congr (fun y hy => ?_)
    have hy0 : 0 < y := lt_of_lt_of_le hL0 hy.1
    simp only
    rw [hGG (y + h₁) (by linarith), hGG (y + h₂) (by linarith), hGG y hy0]
  have hwin : IntervalIntegrable
      (fun y : ℝ => ‖(G (y + h₁) - G y) / h₁ - (G (y + h₂) - G y) / h₂‖ ^ 2) volume L R :=
    (hcw'.mono (by rw [Set.uIcc_of_le hLR])).intervalIntegrable
  refine ⟨hwin, ?_⟩
  -- integrate
  have hpa := prim_avg ψ L R (h₂ : ℝ) (3 * X) (by positivity) (by rw [hL, hR]; linarith)
    (by rw [hR]; linarith) (hψi L (3 * X) le_rfl (by rw [hL]; linarith))
    (fun z _ => by positivity)
  have hI1 : ∫ y in L..R, ‖(G (y + h₁) - G y) / h₁ - (G (y + h₂) - G y) / h₂‖ ^ 2 ≤
      ∫ y in L..R, 4 * (h₂ : ℝ) * (Φ (y + h₂) - Φ y) :=
    intervalIntegral.integral_mono_on hLR hwin (hpa.1.const_mul _) hpt
  have hI2 : ∫ y in L..R, 4 * (h₂ : ℝ) * (Φ (y + h₂) - Φ y) ≤
      4 * (h₂ : ℝ) * ((h₂ : ℝ) * ∫ t in L..(3 * X), ψ t) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hpa.2 (by positivity)
  have hI3 : ∫ t in L..(3 * X), ψ t ≤ L⁻¹ * ∫ v, ‖ud a X T v‖ ^ 2 := change_var3 a ha X hX T hT0
  have hI4 := low_bound a ha X hX1 T B hT hB
  have hB0 : 0 ≤ B := by
    have h1 := hB T le_rfl
    have h2 : 0 ≤ ∫ t in T..(2 * T), Fq a X t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => Fq_nonneg a X t)
    have h3 : 0 ≤ T / T * ∫ t in T..(2 * T), Fq a X t := mul_nonneg (by positivity) h2
    linarith
  have hP0 : 0 ≤ ∫ t in (0 : ℝ)..T, Fq a X t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => Fq_nonneg a X t)
  set P := ∫ t in (0 : ℝ)..T, Fq a X t with hPdef
  set Iu := ∫ v, ‖ud a X T v‖ ^ 2 with hIu
  set J := ∫ t in L..(3 * X), ψ t with hJ
  set W := ∫ y in L..R, ‖(G (y + h₁) - G y) / h₁ - (G (y + h₂) - G y) / h₂‖ ^ 2 with hW
  have hXpos : (0 : ℝ) < X := by linarith
  have hpi := Real.pi_pos
  have hIu0 : 0 ≤ Iu := integral_nonneg (fun v => by positivity)
  have hLinv : L⁻¹ ≤ 2 / X := by
    rw [inv_eq_one_div, div_le_div_iff₀ hL0 hXpos, hL]; linarith
  have k1 : W ≤ 4 * (h₂ : ℝ) * ((h₂ : ℝ) * (L⁻¹ * Iu)) := by
    refine hI1.trans (hI2.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hI3 (by positivity)
  have k2 : W ≤ 4 * (h₂ : ℝ) * ((h₂ : ℝ) * (2 / X * ((2 * Real.pi)⁻¹ * (T ^ 2 * (P + 2 * B))))) := by
    refine k1.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul hLinv hI4 hIu0 (by positivity)
  have k3 : (1 / (X : ℝ)) * W ≤
      (1 / (X : ℝ)) * (4 * (h₂ : ℝ) * ((h₂ : ℝ) * (2 / X * ((2 * Real.pi)⁻¹ * (T ^ 2 * (P + 2 * B)))))) :=
    mul_le_mul_of_nonneg_left k2 (by positivity)
  have k4 : (1 / (X : ℝ)) * (4 * (h₂ : ℝ) * ((h₂ : ℝ) * (2 / X * ((2 * Real.pi)⁻¹ * (T ^ 2 * (P + 2 * B)))))) =
      4 / Real.pi * ((h₂ : ℝ) * T / X) ^ 2 * (P + 2 * B) := by
    field_simp
  have k5 : 4 / Real.pi * ((h₂ : ℝ) * T / X) ^ 2 * (P + 2 * B) ≤
      8 / Real.pi * ((h₂ : ℝ) * T / X) ^ 2 * (P + B) := by
    have hq : 0 ≤ ((h₂ : ℝ) * T / X) ^ 2 := sq_nonneg _
    have : 4 / Real.pi * (P + 2 * B) ≤ 8 / Real.pi * (P + B) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpi]; linarith
    nlinarith [mul_le_mul_of_nonneg_right this hq]
  calc (1 / (X : ℝ)) * W ≤ _ := k3
    _ = _ := k4
    _ ≤ _ := k5

end OMA.L14H3

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := OMA.L14H3.H3_holds
