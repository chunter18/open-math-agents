import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @chunter18

/-!
# Middle frequencies in Matomäki–Radziwiłł's Lemma 14

Notation as in `H1`: `S(y) = ∑_{X ≤ n ≤ 4X, n < y} a_n`, `f(v) = e^{-v} S(e^v)`, and
`P_Λ(u) = (Λ/2) e^{-Λ|u|}`. The difference of the two smoothings is `G(y) = y g(log y)` with
`g = P_{Λ₂} * f - P_{Λ₁} * f`.

* Derivative, without a piecewise case split. With `K(x) = ∫_{t ≤ x} P_Λ(t) e^t dt` one has
  exactly `e^v (P_Λ * f)(v) = ∑ a_n K(v - log n)`.
  Hence `P_Λ * f` is differentiable everywhere, with continuous, integrable, bounded derivative
  `∑ a_n n⁻¹ P_Λ(v - log n) - P_Λ * f`.
  Mathlib's `Real.fourier_deriv` then gives `𝓕 (g') = 2πiξ 𝓕 g`.
* `G'(y) = (g + g')(log y)`. Plancherel (from `H1`) applied to `u = g + g'` gives
  `∫ |u|² = (2π)⁻¹ ∫ |A(1+it)|² m(t)² dt`, where `m(t) = Λ₂²/(Λ₂²+t²) - Λ₁²/(Λ₁²+t²)`.
  The bounds `0 ≤ m ≤ min(1, (t/Λ₁)², (Λ₂/t)²)` split this into `[0,T₀]`, `[T₀,Λ₂]` and a dyadic
  tail.
* Window: `(G(y+h) - G(y))/h = h⁻¹ ∫_y^{y+h} G'`, so by Cauchy–Schwarz
  `|window|² ≤ h⁻¹ ∫_y^{y+h} |G'|²`.
  Averaging over `y` uses only the primitive `Φ` of `|G'|²`, which is monotone, so no Fubini is
  needed. Finally `∫_{X-1}^{3X} |G'|² ≤ 3X ∫ |u|²` by `y = e^v`.
-/

namespace OMA.L14H2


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

/-! ## The band-pass function `g = (P_{Λ₂} - P_{Λ₁}) * f` and `u = g + g'` -/

noncomputable def um (a : ℕ → ℂ) (X : ℕ) (Λ₁ Λ₂ : ℝ) (v : ℝ) : ℂ :=
  (cv a X Λ₂ v - cv a X Λ₁ v) + (dcv a X Λ₂ v - dcv a X Λ₁ v)

lemma um_cont (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ₁ Λ₂ : ℝ) (h1 : 0 < Λ₁) (h2 : 0 < Λ₂) :
    Continuous (um a X Λ₁ Λ₂) := by
  unfold um
  exact ((cv_cont a X hX Λ₂ h2).sub (cv_cont a X hX Λ₁ h1)).add
    ((dcv_cont a X hX Λ₂ h2).sub (dcv_cont a X hX Λ₁ h1))

lemma um_integrable (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ₁ Λ₂ : ℝ) (h1 : 0 < Λ₁) (h2 : 0 < Λ₂) :
    Integrable (um a X Λ₁ Λ₂) := by
  unfold um
  exact ((cv_integrable a X hX Λ₂ h2).sub (cv_integrable a X hX Λ₁ h1)).add
    ((dcv_integrable a X hX Λ₂ h2).sub (dcv_integrable a X hX Λ₁ h1))

lemma um_norm_le (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ₁ Λ₂ : ℝ)
    (h1 : 0 < Λ₁) (h2 : 0 < Λ₂) (v : ℝ) :
    ‖um a X Λ₁ Λ₂ v‖ ≤ 8 + (((4 * X + 1) * (Λ₂ / 2) + 4) + ((4 * X + 1) * (Λ₁ / 2) + 4)) := by
  unfold um
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · linarith [cv_norm_le a ha X hX Λ₂ h2 v, cv_norm_le a ha X hX Λ₁ h1 v]
  · refine (norm_sub_le _ _).trans ?_
    linarith [dcv_norm_le a ha X hX Λ₂ h2 v, dcv_norm_le a ha X hX Λ₁ h1 v]

lemma um_memLp (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ₁ Λ₂ : ℝ)
    (h1 : 0 < Λ₁) (h2 : 0 < Λ₂) : MemLp (um a X Λ₁ Λ₂) 2 :=
  memLp_two_of_bdd _ (um_integrable a X hX Λ₁ Λ₂ h1 h2) _ (um_norm_le a ha X hX Λ₁ Λ₂ h1 h2)

/-- the band-pass multiplier `Λ₂²/(Λ₂²+t²) - Λ₁²/(Λ₁²+t²)` -/
noncomputable def mw (Λ₁ Λ₂ t : ℝ) : ℝ := Λ₂ ^ 2 / (Λ₂ ^ 2 + t ^ 2) - Λ₁ ^ 2 / (Λ₁ ^ 2 + t ^ 2)

noncomputable def Wm (a : ℕ → ℂ) (X : ℕ) (Λ₁ Λ₂ t : ℝ) : ℝ :=
  ‖Adir a X (1 + t * I)‖ ^ 2 * mw Λ₁ Λ₂ t ^ 2

lemma fourier_um (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ₁ Λ₂ : ℝ) (h1 : 0 < Λ₁) (h2 : 0 < Λ₂) (ξ : ℝ) :
    𝓕 (um a X Λ₁ Λ₂) ξ = (1 + (2 * Real.pi * ξ : ℝ) * I) * 𝓕 (fv a X) ξ *
      (𝓕 (Pk Λ₂) ξ - 𝓕 (Pk Λ₁) ξ) := by
  have c1 := cv_integrable a X hX Λ₁ h1
  have c2 := cv_integrable a X hX Λ₂ h2
  have d1 := dcv_integrable a X hX Λ₁ h1
  have d2 := dcv_integrable a X hX Λ₂ h2
  have e : um a X Λ₁ Λ₂ = fun v => (fun w => cv a X Λ₂ w - cv a X Λ₁ w) v +
      (fun w => dcv a X Λ₂ w - dcv a X Λ₁ w) v := rfl
  rw [e, fourier_add' (fun w => cv a X Λ₂ w - cv a X Λ₁ w) (fun w => dcv a X Λ₂ w - dcv a X Λ₁ w)
    (c2.sub c1) (d2.sub d1), fourier_sub' (cv a X Λ₂) (cv a X Λ₁) c2 c1,
    fourier_sub' (dcv a X Λ₂) (dcv a X Λ₁) d2 d1,
    fourier_dcv a X hX Λ₂ h2, fourier_dcv a X hX Λ₁ h1]
  have k2 : 𝓕 (cv a X Λ₂) ξ = 𝓕 (Pk Λ₂) ξ * 𝓕 (fv a X) ξ :=
    Real.fourier_mul_convolution_eq (Pk_integrable Λ₂ h2) (fv_integrable a X hX) ξ
  have k1 : 𝓕 (cv a X Λ₁) ξ = 𝓕 (Pk Λ₁) ξ * 𝓕 (fv a X) ξ :=
    Real.fourier_mul_convolution_eq (Pk_integrable Λ₁ h1) (fv_integrable a X hX) ξ
  rw [k1, k2]
  ring

lemma fourier_um_norm (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ₁ Λ₂ : ℝ) (h1 : 0 < Λ₁) (h2 : 0 < Λ₂)
    (ξ : ℝ) : ‖𝓕 (um a X Λ₁ Λ₂) ξ‖ ^ 2 = Wm a X Λ₁ Λ₂ (2 * Real.pi * ξ) := by
  rw [fourier_um a X hX Λ₁ Λ₂ h1 h2, fourier_fv a X hX, fourier_Pk Λ₂ h2, fourier_Pk Λ₁ h1]
  set t : ℝ := 2 * Real.pi * ξ with ht
  have e3 : (1 + (t : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have e1 : ((Λ₂ ^ 2 / (Λ₂ ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2) : ℝ) : ℂ) -
      ((Λ₁ ^ 2 / (Λ₁ ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2) : ℝ) : ℂ) = ((mw Λ₁ Λ₂ t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub]; congr 1; unfold mw; rw [ht]; ring
  rw [e1, mul_div_cancel₀ _ e3, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

lemma integral_um_sq (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ₁ Λ₂ : ℝ)
    (h1 : 0 < Λ₁) (h2 : 0 < Λ₂) :
    ∫ v, ‖um a X Λ₁ Λ₂ v‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ t, Wm a X Λ₁ Λ₂ t := by
  rw [← (plancherel _ (um_integrable a X hX Λ₁ Λ₂ h1 h2) (um_memLp a ha X hX Λ₁ Λ₂ h1 h2)).2]
  simp_rw [fourier_um_norm a X hX Λ₁ Λ₂ h1 h2]
  rw [Measure.integral_comp_mul_left (fun t => Wm a X Λ₁ Λ₂ t) (2 * Real.pi)]
  rw [abs_of_pos (by positivity), smul_eq_mul]

/-! ## Bounds for the multiplier -/

lemma mw_eq (Λ₁ Λ₂ t : ℝ) (h1 : 0 < Λ₁) (h2 : 0 < Λ₂) :
    mw Λ₁ Λ₂ t = t ^ 2 * (Λ₂ ^ 2 - Λ₁ ^ 2) / ((Λ₂ ^ 2 + t ^ 2) * (Λ₁ ^ 2 + t ^ 2)) := by
  unfold mw
  have : (0 : ℝ) < Λ₂ ^ 2 + t ^ 2 := by positivity
  have : (0 : ℝ) < Λ₁ ^ 2 + t ^ 2 := by positivity
  field_simp
  ring

lemma mw_nonneg (Λ₁ Λ₂ t : ℝ) (h1 : 0 < Λ₁) (h12 : Λ₁ ≤ Λ₂) : 0 ≤ mw Λ₁ Λ₂ t := by
  rw [mw_eq Λ₁ Λ₂ t h1 (by linarith)]
  have : Λ₁ ^ 2 ≤ Λ₂ ^ 2 := pow_le_pow_left₀ h1.le h12 2
  apply div_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) (by positivity)

lemma mw_le_one (Λ₁ Λ₂ t : ℝ) (h1 : 0 < Λ₁) (h12 : Λ₁ ≤ Λ₂) : mw Λ₁ Λ₂ t ≤ 1 := by
  have h2 : 0 < Λ₂ := by linarith
  rw [mw_eq Λ₁ Λ₂ t h1 (by linarith), div_le_one (by positivity)]
  nlinarith [sq_nonneg t, sq_nonneg Λ₁, sq_nonneg Λ₂, mul_nonneg (sq_nonneg t) (sq_nonneg Λ₁),
    mul_nonneg (sq_nonneg Λ₂) (sq_nonneg Λ₁), mul_nonneg (sq_nonneg t) (sq_nonneg t)]

lemma mw_le_small (Λ₁ Λ₂ t : ℝ) (h1 : 0 < Λ₁) (h12 : Λ₁ ≤ Λ₂) : mw Λ₁ Λ₂ t ≤ (t / Λ₁) ^ 2 := by
  have h2 : 0 < Λ₂ := by linarith
  rw [mw_eq Λ₁ Λ₂ t h1 (by linarith), div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (Λ₂ ^ 2 - Λ₁ ^ 2) * Λ₁ ^ 2 ≤ (Λ₂ ^ 2 + t ^ 2) * (Λ₁ ^ 2 + t ^ 2) := by
    nlinarith [sq_nonneg t, sq_nonneg Λ₁, sq_nonneg Λ₂, mul_nonneg (sq_nonneg t) (sq_nonneg Λ₁),
      mul_nonneg (sq_nonneg Λ₂) (sq_nonneg t), mul_nonneg (sq_nonneg t) (sq_nonneg t),
      mul_nonneg (sq_nonneg Λ₁) (sq_nonneg Λ₁)]
  have := mul_le_mul_of_nonneg_left key (sq_nonneg t)
  nlinarith [this]

lemma mw_le_t2 (Λ₁ Λ₂ t : ℝ) (h1 : 0 < Λ₁) (h12 : Λ₁ ≤ Λ₂) : t ^ 2 * mw Λ₁ Λ₂ t ≤ Λ₂ ^ 2 := by
  have h2 : 0 < Λ₂ := by linarith
  rw [mw_eq Λ₁ Λ₂ t h1 h2, mul_div_assoc', div_le_iff₀ (by positivity)]
  have a1 := mul_nonneg (mul_nonneg (sq_nonneg Λ₂) (sq_nonneg Λ₂)) (sq_nonneg Λ₁)
  have a2 := mul_nonneg (mul_nonneg (sq_nonneg Λ₂) (sq_nonneg Λ₂)) (sq_nonneg t)
  have a3 := mul_nonneg (mul_nonneg (sq_nonneg Λ₂) (sq_nonneg t)) (sq_nonneg Λ₁)
  have a4 := mul_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg t)) (sq_nonneg Λ₁)
  nlinarith [a1, a2, a3, a4]

lemma mw_sq_le_one (Λ₁ Λ₂ t : ℝ) (h1 : 0 < Λ₁) (h12 : Λ₁ ≤ Λ₂) : mw Λ₁ Λ₂ t ^ 2 ≤ 1 := by
  have := mw_nonneg Λ₁ Λ₂ t h1 h12
  have := mw_le_one Λ₁ Λ₂ t h1 h12
  nlinarith

lemma mw_sq_le_inv (Λ₁ Λ₂ t : ℝ) (h1 : 0 < Λ₁) (h12 : Λ₁ ≤ Λ₂) :
    mw Λ₁ Λ₂ t ^ 2 ≤ (1 + Λ₂ ^ 2) * (1 + t ^ 2)⁻¹ := by
  have a0 := mw_nonneg Λ₁ Λ₂ t h1 h12
  have a1 := mw_le_one Λ₁ Λ₂ t h1 h12
  have a2 := mw_le_t2 Λ₁ Λ₂ t h1 h12
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg t]

lemma mw_sq_le_large (Λ₁ Λ₂ t : ℝ) (h1 : 0 < Λ₁) (h12 : Λ₁ ≤ Λ₂) (ht : 0 < t) :
    mw Λ₁ Λ₂ t ^ 2 ≤ (Λ₂ / t) ^ 2 := by
  have a0 := mw_nonneg Λ₁ Λ₂ t h1 h12
  have a1 := mw_le_one Λ₁ Λ₂ t h1 h12
  have a2 := mw_le_t2 Λ₁ Λ₂ t h1 h12
  rw [div_pow, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg t]

lemma mw_cont (Λ₁ Λ₂ : ℝ) (h1 : 0 < Λ₁) (h2 : 0 < Λ₂) : Continuous (mw Λ₁ Λ₂) := by
  unfold mw
  apply Continuous.sub
  · exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)
  · exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

lemma Wm_cont (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ₁ Λ₂ : ℝ) (h1 : 0 < Λ₁) (h2 : 0 < Λ₂) :
    Continuous (Wm a X Λ₁ Λ₂) := by
  unfold Wm
  exact ((Adir_cont a X hX (fun z => 1 + z * I) (by fun_prop)).norm.pow 2).mul
    ((mw_cont Λ₁ Λ₂ h1 h2).pow 2)

lemma Wm_integrable (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ₁ Λ₂ : ℝ)
    (h1 : 0 < Λ₁) (h12 : Λ₁ ≤ Λ₂) : Integrable (Wm a X Λ₁ Λ₂) := by
  have h2 : 0 < Λ₂ := by linarith
  refine (integrable_inv_one_add_sq.const_mul (16 * (1 + Λ₂ ^ 2))).mono'
    (Wm_cont a X hX Λ₁ Λ₂ h1 h2).aestronglyMeasurable ?_
  filter_upwards with t
  unfold Wm
  have h3 := Adir_norm_le a ha X hX (1 + t * I) (by simp)
  have h4 := mw_sq_le_inv Λ₁ Λ₂ t h1 h12
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h5 : ‖Adir a X (1 + t * I)‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg (Adir a X (1 + t * I))]
  calc ‖Adir a X (1 + t * I)‖ ^ 2 * mw Λ₁ Λ₂ t ^ 2 ≤ 16 * ((1 + Λ₂ ^ 2) * (1 + t ^ 2)⁻¹) :=
        mul_le_mul h5 h4 (sq_nonneg _) (by norm_num)
    _ = 16 * (1 + Λ₂ ^ 2) * (1 + t ^ 2)⁻¹ := by ring

lemma Wm_pair (a : ℕ → ℂ) (X : ℕ) (Λ₁ Λ₂ t : ℝ) :
    Wm a X Λ₁ Λ₂ t + Wm a X Λ₁ Λ₂ (-t) = Fq a X t * mw Λ₁ Λ₂ t ^ 2 := by
  unfold Wm Fq
  have e1 : mw Λ₁ Λ₂ (-t) = mw Λ₁ Λ₂ t := by unfold mw; ring
  have e2 : Adir a X (1 + ((-t : ℝ) : ℂ) * I) = Adir a X (1 - (t : ℂ) * I) := by
    congr 1; push_cast; ring
  rw [e1, e2]; ring

lemma Wm_sym (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ₁ Λ₂ : ℝ)
    (h1 : 0 < Λ₁) (h12 : Λ₁ ≤ Λ₂) :
    ∫ t, Wm a X Λ₁ Λ₂ t = ∫ t in Set.Ioi 0, Fq a X t * mw Λ₁ Λ₂ t ^ 2 := by
  have hi := Wm_integrable a ha X hX Λ₁ Λ₂ h1 h12
  rw [← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn]
  have e : ∫ t in Set.Iic 0, Wm a X Λ₁ Λ₂ t = ∫ t in Set.Ioi 0, Wm a X Λ₁ Λ₂ (-t) := by
    have := integral_comp_neg_Iic 0 (fun t => Wm a X Λ₁ Λ₂ (-t))
    simpa using this
  rw [e, ← integral_add hi.comp_neg.integrableOn hi.integrableOn]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only
  rw [← Wm_pair]; ring

lemma phi_integrable_m (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ₁ Λ₂ : ℝ)
    (h1 : 0 < Λ₁) (h12 : Λ₁ ≤ Λ₂) : Integrable (fun t => Fq a X t * mw Λ₁ Λ₂ t ^ 2) := by
  have h2 : 0 < Λ₂ := by linarith
  refine (integrable_inv_one_add_sq.const_mul (32 * (1 + Λ₂ ^ 2))).mono'
    (((Fq_cont a X hX).mul ((mw_cont Λ₁ Λ₂ h1 h2).pow 2)).aestronglyMeasurable) ?_
  filter_upwards with t
  have h3 := Fq_le a ha X hX t
  have h0 := Fq_nonneg a X t
  have h4 := mw_sq_le_inv Λ₁ Λ₂ t h1 h12
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Fq a X t * mw Λ₁ Λ₂ t ^ 2 ≤ 32 * ((1 + Λ₂ ^ 2) * (1 + t ^ 2)⁻¹) :=
        mul_le_mul h3 h4 (sq_nonneg _) (by norm_num)
    _ = 32 * (1 + Λ₂ ^ 2) * (1 + t ^ 2)⁻¹ := by ring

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

lemma mid_bound (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (Λ₁ Λ₂ T₀ B : ℝ)
    (hT₀ : 1 ≤ T₀) (hT₀Λ : T₀ ≤ Λ₁) (h12 : Λ₁ ≤ Λ₂)
    (hB : ∀ T : ℝ, Λ₂ ≤ T → Λ₂ / T * ∫ t in T..(2 * T), Fq a X t ≤ B) :
    ∫ v, ‖um a X Λ₁ Λ₂ v‖ ^ 2 ≤ (2 * Real.pi)⁻¹ *
      ((T₀ / Λ₁) ^ 4 * (∫ t in (0 : ℝ)..T₀, Fq a X t) + (∫ t in T₀..Λ₂, Fq a X t) + 2 * B) := by
  have h1 : 0 < Λ₁ := by linarith
  have h2 : 0 < Λ₂ := by linarith
  set φ : ℝ → ℝ := fun t => Fq a X t * mw Λ₁ Λ₂ t ^ 2 with hφ
  have hφi : Integrable φ := phi_integrable_m a ha X hX Λ₁ Λ₂ h1 h12
  have hFc := Fq_cont a X hX
  rw [integral_um_sq a ha X hX Λ₁ Λ₂ h1 h2, Wm_sym a ha X hX Λ₁ Λ₂ h1 h12]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd1 : Disjoint (Set.Ioc 0 T₀) (Set.Ioi T₀) := by
    rw [Set.disjoint_left]; intro t h1 h2; exact absurd h1.2 (not_le.mpr h2)
  have hd2 : Disjoint (Set.Ioc T₀ Λ₂) (Set.Ioi Λ₂) := by
    rw [Set.disjoint_left]; intro t h1 h2; exact absurd h1.2 (not_le.mpr h2)
  have s1 : ∫ t in Set.Ioi 0, φ t = (∫ t in Set.Ioc 0 T₀, φ t) + ∫ t in Set.Ioi T₀, φ t := by
    rw [← setIntegral_union hd1 measurableSet_Ioi hφi.integrableOn hφi.integrableOn,
      Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
  have s2 : ∫ t in Set.Ioi T₀, φ t = (∫ t in Set.Ioc T₀ Λ₂, φ t) + ∫ t in Set.Ioi Λ₂, φ t := by
    rw [← setIntegral_union hd2 measurableSet_Ioi hφi.integrableOn hφi.integrableOn,
      Set.Ioc_union_Ioi_eq_Ioi (by linarith)]
  have b1 : ∫ t in Set.Ioc 0 T₀, φ t ≤ (T₀ / Λ₁) ^ 4 * ∫ t in (0 : ℝ)..T₀, Fq a X t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_const_mul]
    apply setIntegral_mono_on hφi.integrableOn
      ((hFc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _) measurableSet_Ioc
    intro t ht
    show Fq a X t * mw Λ₁ Λ₂ t ^ 2 ≤ (T₀ / Λ₁) ^ 4 * Fq a X t
    rw [mul_comm ((T₀ / Λ₁) ^ 4)]
    apply mul_le_mul_of_nonneg_left _ (Fq_nonneg a X t)
    have m0 := mw_nonneg Λ₁ Λ₂ t h1 h12
    have m1 := mw_le_small Λ₁ Λ₂ t h1 h12
    have : t / Λ₁ ≤ T₀ / Λ₁ := div_le_div_of_nonneg_right ht.2 h1.le
    have m2 : (t / Λ₁) ^ 2 ≤ (T₀ / Λ₁) ^ 2 := pow_le_pow_left₀ (div_nonneg ht.1.le h1.le) this 2
    have m3 : mw Λ₁ Λ₂ t ≤ (T₀ / Λ₁) ^ 2 := m1.trans m2
    calc mw Λ₁ Λ₂ t ^ 2 ≤ ((T₀ / Λ₁) ^ 2) ^ 2 := pow_le_pow_left₀ m0 m3 2
      _ = (T₀ / Λ₁) ^ 4 := by ring
  have b2 : ∫ t in Set.Ioc T₀ Λ₂, φ t ≤ ∫ t in T₀..Λ₂, Fq a X t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    apply setIntegral_mono_on hφi.integrableOn
      (hFc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
    intro t _
    show Fq a X t * mw Λ₁ Λ₂ t ^ 2 ≤ Fq a X t
    have := mw_sq_le_one Λ₁ Λ₂ t h1 h12
    nlinarith [Fq_nonneg a X t]
  have b3 := tail_bound' a X hX Λ₂ h2 B (fun t => mw Λ₁ Λ₂ t ^ 2)
    (fun t ht => mw_sq_le_large Λ₁ Λ₂ t h1 h12 ht) hφi hB
  rw [s1, s2]
  linarith

/-! ## Back to `y = e^v`: the derivative of `G` and the window -/

/-- `G(y) = y (g_{Λ₂} - g_{Λ₁})(log y)` with `g_Λ = P_Λ * f` -/
noncomputable def Gm (a : ℕ → ℂ) (X : ℕ) (Λ₁ Λ₂ : ℝ) (y : ℝ) : ℂ :=
  (y : ℂ) * (cv a X Λ₂ (Real.log y) - cv a X Λ₁ (Real.log y))

lemma Gm_hasDeriv (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (Λ₁ Λ₂ : ℝ) (h1 : 0 < Λ₁) (h2 : 0 < Λ₂)
    (y : ℝ) (hy : 0 < y) : HasDerivAt (Gm a X Λ₁ Λ₂) (um a X Λ₁ Λ₂ (Real.log y)) y := by
  have hg : HasDerivAt (fun w => cv a X Λ₂ w - cv a X Λ₁ w)
      (dcv a X Λ₂ (Real.log y) - dcv a X Λ₁ (Real.log y)) (Real.log y) :=
    (cv_hasDeriv a X hX Λ₂ h2 _).sub (cv_hasDeriv a X hX Λ₁ h1 _)
  have hc := hg.scomp y (Real.hasDerivAt_log hy.ne')
  have hid : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := by
    simpa using (hasDerivAt_id y).ofReal_comp
  have := hid.mul hc
  refine this.congr_deriv ?_
  unfold um
  rw [Complex.real_smul]
  have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  field_simp
  simp only [Function.comp_apply]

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

lemma cs_interval (φ : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hφ : ContinuousOn φ (Set.Icc a b)) :
    (∫ x in a..b, φ x) ^ 2 ≤ (b - a) * ∫ x in a..b, φ x ^ 2 := by
  have hu : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have i1 : IntervalIntegrable φ volume a b := (hu ▸ hφ).intervalIntegrable
  have i2 : IntervalIntegrable (fun x => φ x ^ 2) volume a b := (hu ▸ (hφ.pow 2)).intervalIntegrable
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

lemma change_var2 (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 2 ≤ X) (Λ₁ Λ₂ : ℝ)
    (h1 : 0 < Λ₁) (h2 : 0 < Λ₂) :
    ∫ y in ((X : ℝ) - 1)..(3 * X), ‖um a X Λ₁ Λ₂ (Real.log y)‖ ^ 2 ≤
      (3 * X) * ∫ v, ‖um a X Λ₁ Λ₂ v‖ ^ 2 := by
  have hX1 : 1 ≤ X := by omega
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X - 1 := by linarith
  set M := 8 + (((4 * X + 1) * (Λ₂ / 2) + 4) + ((4 * X + 1) * (Λ₁ / 2) + 4)) with hM
  have hMb := um_norm_le a ha X hX1 Λ₁ Λ₂ h1 h2
  have huc := um_cont a X hX1 Λ₁ Λ₂ h1 h2
  rw [intervalIntegral.integral_of_le (by linarith)]
  have himg : Real.exp '' Set.Ioc (Real.log (X - 1)) (Real.log (3 * X)) = Set.Ioc ((X : ℝ) - 1) (3 * X) := by
    rw [Real.image_exp_Ioc, Real.exp_log hX0, Real.exp_log (by linarith)]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
    (fun v _ => (Real.hasDerivAt_exp v).hasDerivWithinAt) Real.exp_injective.injOn]
  have hpt : ∀ v ∈ Set.Ioc (Real.log (X - 1)) (Real.log (3 * X)),
      |Real.exp v| • ‖um a X Λ₁ Λ₂ (Real.log (Real.exp v))‖ ^ 2 ≤ (3 * X) * ‖um a X Λ₁ Λ₂ v‖ ^ 2 := by
    intro v hv
    have hev : Real.exp v ≤ 3 * X := by
      rw [← Real.exp_log (show (0:ℝ) < 3 * X by linarith)]; exact Real.exp_le_exp.mpr hv.2
    rw [smul_eq_mul, abs_of_pos (Real.exp_pos v), Real.log_exp]
    exact mul_le_mul_of_nonneg_right hev (sq_nonneg _)
  have hgi : Integrable (fun v => ‖um a X Λ₁ Λ₂ v‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (um_integrable a X hX1 Λ₁ Λ₂ h1 h2).aestronglyMeasurable).mp
      (um_memLp a ha X hX1 Λ₁ Λ₂ h1 h2)
  have hli : IntegrableOn (fun v => |Real.exp v| • ‖um a X Λ₁ Λ₂ (Real.log (Real.exp v))‖ ^ 2)
      (Set.Ioc (Real.log (X - 1)) (Real.log (3 * X))) := by
    have e : (fun v => |Real.exp v| • ‖um a X Λ₁ Λ₂ (Real.log (Real.exp v))‖ ^ 2) =
        fun v => |Real.exp v| * ‖um a X Λ₁ Λ₂ v‖ ^ 2 := by
      funext v; rw [Real.log_exp, smul_eq_mul]
    rw [e]
    exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc |>.mono_set
      Set.Ioc_subset_Icc_self
  calc ∫ v in Set.Ioc (Real.log (X - 1)) (Real.log (3 * X)),
        |Real.exp v| • ‖um a X Λ₁ Λ₂ (Real.log (Real.exp v))‖ ^ 2
      ≤ ∫ v in Set.Ioc (Real.log (X - 1)) (Real.log (3 * X)), (3 * X) * ‖um a X Λ₁ Λ₂ v‖ ^ 2 :=
        setIntegral_mono_on hli (hgi.const_mul _).integrableOn measurableSet_Ioc hpt
    _ ≤ ∫ v, (3 * X) * ‖um a X Λ₁ Λ₂ v‖ ^ 2 :=
        setIntegral_le_integral (hgi.const_mul _) (Filter.Eventually.of_forall fun v => by positivity)
    _ = (3 * X) * ∫ v, ‖um a X Λ₁ Λ₂ v‖ ^ 2 := integral_const_mul _ _

set_option maxHeartbeats 1000000 in
/-- **Middle frequencies** (`H2` of the reduction of Matomäki–Radziwiłł's Lemma 14). -/
theorem H2_holds :
  ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → ∀ X h : ℕ, 2 ≤ X → 1 ≤ h → h ≤ X →
    ∀ Λ₁ Λ₂ T₀ B : ℝ, 1 ≤ T₀ → T₀ ≤ Λ₁ → Λ₁ ≤ Λ₂ → ∀ F : ℝ → ℝ,
    (∀ t : ℝ, F t = ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 +
      ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 - t * Complex.I))‖ ^ 2) →
    (∀ T : ℝ, Λ₂ ≤ T → Λ₂ / T * ∫ t in T..(2 * T), F t ≤ B) →
    ∀ S G : ℝ → ℂ,
    (∀ y : ℝ, S y = ∑ n ∈ (Finset.Icc X (4 * X)).filter (fun n : ℕ => (n : ℝ) < y), a n) →
    (∀ y : ℝ, G y =
      (∫ u : ℝ, S (y * Real.exp (-u)) * ((Real.exp u * (Λ₂ / 2 * Real.exp (-(Λ₂ * |u|))) : ℝ) : ℂ)) -
      ∫ u : ℝ, S (y * Real.exp (-u)) * ((Real.exp u * (Λ₁ / 2 * Real.exp (-(Λ₁ * |u|))) : ℝ) : ℂ)) →
    IntervalIntegrable (fun y : ℝ => ‖(G (y + h) - G y) / h‖ ^ 2) volume ((X : ℝ) - 1) (2 * X - 1) ∧
    (1 / (X : ℝ)) * ∫ y in ((X : ℝ) - 1)..(2 * X - 1), ‖(G (y + h) - G y) / h‖ ^ 2 ≤
      C * ((T₀ / Λ₁) ^ 4 * (∫ t in (0 : ℝ)..T₀, F t) + (∫ t in T₀..Λ₂, F t) + B) := by
  refine ⟨3 / Real.pi, by positivity, ?_⟩
  intro a ha X h hX h1h hhX Λ₁ Λ₂ T₀ B hT₀ hT₀Λ hΛ12 F hF hB S G hS hG
  have hX1 : 1 ≤ X := by omega
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast h1h
  have hhX' : (h : ℝ) ≤ X := by exact_mod_cast hhX
  have hΛ1 : 0 < Λ₁ := by linarith
  have hΛ2 : 0 < Λ₂ := by linarith
  have hFfun : F = Fq a X := funext fun t => (hF t).trans rfl
  subst hFfun
  have hGG : ∀ y : ℝ, 0 < y → G y = Gm a X Λ₁ Λ₂ y := by
    intro y hy
    rw [hG, smooth_eq a X Λ₂ S hS y hy, smooth_eq a X Λ₁ S hS y hy]
    unfold Gm; ring
  set L : ℝ := (X : ℝ) - 1 with hL
  set R : ℝ := 2 * (X : ℝ) - 1 with hR
  have hL0 : 0 < L := by rw [hL]; linarith
  have hLR : L ≤ R := by rw [hL, hR]; linarith
  set U : ℝ → ℂ := fun z => um a X Λ₁ Λ₂ (Real.log z) with hU
  have hUc : ContinuousOn U (Set.Ioi 0) :=
    (um_cont a X hX1 Λ₁ Λ₂ hΛ1 hΛ2).comp_continuousOn
      (Real.continuousOn_log.mono (fun z (hz : 0 < z) => hz.ne'))
  set ψ : ℝ → ℝ := fun z => ‖U z‖ ^ 2 with hψ
  have hψc : ContinuousOn ψ (Set.Ioi 0) := hUc.norm.pow 2
  have hpos : ∀ c d : ℝ, 0 < c → 0 < d → Set.uIcc c d ⊆ Set.Ioi 0 :=
    fun c d hc hd z hz => lt_of_lt_of_le (lt_min hc hd) hz.1
  have hψi : ∀ c d : ℝ, 0 < c → 0 < d → IntervalIntegrable ψ volume c d :=
    fun c d hc hd => (hψc.mono (hpos c d hc hd)).intervalIntegrable
  set Φ : ℝ → ℝ := fun z => ∫ t in L..z, ψ t with hΦ
  have h3X : (0 : ℝ) < 3 * X := by linarith
  have hmono : MonotoneOn Φ (Set.Icc L (3 * X)) := by
    intro z₁ hz₁ z₂ hz₂ hle
    have e := intervalIntegral.integral_interval_sub_left (hψi L z₂ hL0 (by linarith [hz₂.1]))
      (hψi L z₁ hL0 (by linarith [hz₁.1]))
    have : 0 ≤ ∫ t in z₁..z₂, ψ t := intervalIntegral.integral_nonneg hle (fun t _ => by positivity)
    simp only [hΦ]; linarith
  have hΦnn : ∀ z ∈ Set.Icc L (3 * X), 0 ≤ Φ z := by
    intro z hz
    have := hmono ⟨le_rfl, by linarith [hz.2, hz.1]⟩ hz hz.1
    simpa [hΦ] using this
  have hΦi : ∀ c d : ℝ, c ∈ Set.Icc L (3 * X) → d ∈ Set.Icc L (3 * X) →
      IntervalIntegrable Φ volume c d := fun c d hc hd =>
    (hmono.mono (Set.uIcc_subset_Icc hc hd)).intervalIntegrable
  -- the pointwise window bound
  have hpt : ∀ y ∈ Set.Icc L R, ‖(G (y + h) - G y) / h‖ ^ 2 ≤ (1 / (h : ℝ)) * (Φ (y + h) - Φ y) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hL0 hy.1
    have hyh : 0 < y + h := by linarith
    have hUi : IntervalIntegrable U volume y (y + h) :=
      (hUc.mono (hpos y (y + h) hy0 hyh)).intervalIntegrable
    have hftc : ∫ z in y..(y + h), U z = Gm a X Λ₁ Λ₂ (y + h) - Gm a X Λ₁ Λ₂ y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z hz => Gm_hasDeriv a X hX1 Λ₁ Λ₂ hΛ1 hΛ2 z (hpos y (y + h) hy0 hyh hz)) hUi
    have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := U)
      (show y ≤ y + h by linarith)
    have hcs := cs_interval (fun z => ‖U z‖) y (y + h) (by linarith)
      ((hUc.mono (fun z hz => lt_of_lt_of_le hy0 hz.1)).norm)
    rw [add_sub_cancel_left] at hcs
    have hΦe : Φ (y + h) - Φ y = ∫ z in y..(y + h), ψ z :=
      intervalIntegral.integral_interval_sub_left (hψi L (y + h) hL0 hyh) (hψi L y hL0 hy0)
    rw [hGG (y + h) hyh, hGG y hy0, ← hftc, hΦe, norm_div, div_pow, Complex.norm_natCast]
    have hh0 : (0 : ℝ) < (h : ℝ) ^ 2 := by positivity
    calc ‖∫ z in y..(y + h), U z‖ ^ 2 / (h : ℝ) ^ 2
        ≤ (∫ z in y..(y + h), ‖U z‖) ^ 2 / (h : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) hh0.le
      _ ≤ ((h : ℝ) * ∫ z in y..(y + h), ψ z) / (h : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hcs hh0.le
      _ = (1 / (h : ℝ)) * ∫ z in y..(y + h), ψ z := by field_simp
  -- continuity of the window
  have hcw : ContinuousOn (fun y : ℝ => ‖(Gm a X Λ₁ Λ₂ (y + h) - Gm a X Λ₁ Λ₂ y) / h‖ ^ 2)
      (Set.Icc L R) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hL0 hy.1
    have c1 : ContinuousAt (fun y : ℝ => Gm a X Λ₁ Λ₂ (y + h)) y :=
      ContinuousAt.comp (g := Gm a X Λ₁ Λ₂) (f := fun y : ℝ => y + (h : ℝ))
        (Gm_hasDeriv a X hX1 Λ₁ Λ₂ hΛ1 hΛ2 (y + h) (by linarith)).continuousAt (by fun_prop)
    have c2 : ContinuousAt (Gm a X Λ₁ Λ₂) y := (Gm_hasDeriv a X hX1 Λ₁ Λ₂ hΛ1 hΛ2 y hy0).continuousAt
    exact (((c1.sub c2).div_const _).norm.pow 2).continuousWithinAt
  have hcw' : ContinuousOn (fun y : ℝ => ‖(G (y + h) - G y) / h‖ ^ 2) (Set.Icc L R) := by
    refine hcw.congr (fun y hy => ?_)
    have hy0 : 0 < y := lt_of_lt_of_le hL0 hy.1
    simp only
    rw [hGG (y + h) (by linarith), hGG y hy0]
  have hwin : IntervalIntegrable (fun y : ℝ => ‖(G (y + h) - G y) / h‖ ^ 2) volume L R :=
    (hcw'.mono (by rw [Set.uIcc_of_le hLR])).intervalIntegrable
  refine ⟨hwin, ?_⟩
  -- integrate the pointwise bound
  have hmem : ∀ z, L ≤ z → z ≤ 3 * X → z ∈ Set.Icc L (3 * X) := fun z h1 h2 => ⟨h1, h2⟩
  have hRh : R + h ≤ 3 * X := by rw [hR]; linarith
  have hLh : L + h ≤ R := by rw [hL, hR]; linarith
  have hshift : IntervalIntegrable (fun y => Φ (y + h)) volume L R := by
    have := hΦi (L + h) (R + h) (hmem _ (by linarith) (by linarith)) (hmem _ (by linarith) hRh)
    have := this.comp_add_right (h : ℝ)
    simpa using this
  have hΦLR := hΦi L R (hmem _ le_rfl (by linarith)) (hmem _ hLR (by linarith))
  have hrhs : IntervalIntegrable (fun y => (1 / (h : ℝ)) * (Φ (y + h) - Φ y)) volume L R :=
    (hshift.sub hΦLR).const_mul _
  have hI1 : ∫ y in L..R, ‖(G (y + h) - G y) / h‖ ^ 2 ≤
      ∫ y in L..R, (1 / (h : ℝ)) * (Φ (y + h) - Φ y) :=
    intervalIntegral.integral_mono_on hLR hwin hrhs hpt
  have hI2 : ∫ y in L..R, (1 / (h : ℝ)) * (Φ (y + h) - Φ y) ≤ Φ (3 * X) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hshift hΦLR,
      intervalIntegral.integral_comp_add_right Φ (h : ℝ)]
    have a1 := hΦi (L + h) R (hmem _ (by linarith) (by linarith)) (hmem _ hLR (by linarith))
    have a2 := hΦi R (R + h) (hmem _ hLR (by linarith)) (hmem _ (by linarith) hRh)
    have a3 := hΦi L (L + h) (hmem _ le_rfl (by linarith)) (hmem _ (by linarith) (by linarith))
    rw [← intervalIntegral.integral_add_adjacent_intervals a1 a2,
      ← intervalIntegral.integral_add_adjacent_intervals a3 a1]
    have b1 : ∫ z in R..(R + h), Φ z ≤ ∫ z in R..(R + h), Φ (3 * X) :=
      intervalIntegral.integral_mono_on (by linarith) a2 intervalIntegrable_const
        (fun z hz => hmono (hmem z (by linarith [hz.1]) (by linarith [hz.2]))
          (hmem _ (by linarith) le_rfl) (by linarith [hz.2]))
    have b2 : 0 ≤ ∫ z in L..(L + h), Φ z :=
      intervalIntegral.integral_nonneg (by linarith)
        (fun z hz => hΦnn z (hmem z hz.1 (by linarith [hz.2])))
    rw [intervalIntegral.integral_const, smul_eq_mul, show R + h - R = (h : ℝ) by ring] at b1
    have hh0 : (0 : ℝ) < h := by linarith
    rw [show (1 / (h : ℝ)) * ((∫ z in (L + h)..R, Φ z) + (∫ z in R..(R + h), Φ z) -
        ((∫ z in L..(L + h), Φ z) + ∫ z in (L + h)..R, Φ z)) =
        (1 / (h : ℝ)) * ((∫ z in R..(R + h), Φ z) - ∫ z in L..(L + h), Φ z) by ring]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hh0]
    linarith
  have hI3 : Φ (3 * X) ≤ (3 * X) * ∫ v, ‖um a X Λ₁ Λ₂ v‖ ^ 2 :=
    change_var2 a ha X hX Λ₁ Λ₂ hΛ1 hΛ2
  have hI4 := mid_bound a ha X hX1 Λ₁ Λ₂ T₀ B hT₀ hT₀Λ hΛ12 hB
  -- nonnegativity of the pieces
  have hB0 : 0 ≤ B := by
    have h1 := hB Λ₂ le_rfl
    have h2 : 0 ≤ ∫ t in Λ₂..(2 * Λ₂), Fq a X t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => Fq_nonneg a X t)
    have h3 : 0 ≤ Λ₂ / Λ₂ * ∫ t in Λ₂..(2 * Λ₂), Fq a X t := mul_nonneg (by positivity) h2
    linarith
  have hP0 : 0 ≤ (T₀ / Λ₁) ^ 4 * (∫ t in (0 : ℝ)..T₀, Fq a X t) :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) (fun t _ => Fq_nonneg a X t))
  have hQ0 : 0 ≤ ∫ t in T₀..Λ₂, Fq a X t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => Fq_nonneg a X t)
  set P := (T₀ / Λ₁) ^ 4 * (∫ t in (0 : ℝ)..T₀, Fq a X t) with hPdef
  set Q := ∫ t in T₀..Λ₂, Fq a X t with hQdef
  set Iu := ∫ v, ‖um a X Λ₁ Λ₂ v‖ ^ 2 with hIu
  set W := ∫ y in L..R, ‖(G (y + h) - G y) / h‖ ^ 2 with hW
  have hXpos : (0 : ℝ) < X := by linarith
  have hpi := Real.pi_pos
  have k1 : W ≤ 3 * X * Iu := hI1.trans (hI2.trans hI3)
  have k2 : (1 / (X : ℝ)) * W ≤ 3 * Iu := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hXpos]; linarith
  have k3 : 3 * Iu ≤ 3 * ((2 * Real.pi)⁻¹ * (P + Q + 2 * B)) := by linarith
  have k4 : 3 * ((2 * Real.pi)⁻¹ * (P + Q + 2 * B)) ≤ 3 / Real.pi * (P + Q + B) := by
    rw [show 3 * ((2 * Real.pi)⁻¹ * (P + Q + 2 * B)) = 3 / Real.pi * (P / 2 + Q / 2 + B) by
      field_simp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  exact k2.trans (k3.trans k4)

end OMA.L14H2

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := OMA.L14H2.H2_holds
