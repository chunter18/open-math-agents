import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @chunter18

/-!
# Lemma 14 of Matomäki–Radziwiłł, split into three frequency ranges

Let `S(y) = ∑_{X ≤ n ≤ 4X, n < y} a_n`. For `Λ > 0` let
`S_Λ(y) = ∫ S(y e^{-u}) e^{u} (Λ/2) e^{-Λ|u|} du`. In the variable `v = log y` this is the
convolution of `f(v) = e^{-v} S(e^v)` with the Poisson kernel `(Λ/2) e^{-Λ|v|}`. The Fourier
transform of `f` is `A(1+it)/(1+it)`, and the Poisson kernel's transform is `Λ²/(Λ²+t²)`.

The sum over integers `x ∈ [X, 2X)` equals exactly the integral over `y ∈ [X-1, 2X-1]` of the
window differences of `S`. Write `S = S_{T₁} + (S_Λ - S_{T₁}) + (S - S_Λ)` with `Λ = X/h₁` and
`T₁ = √(X/(T₀h₂))`.

* `H1` (high frequencies): the windows of `S - S_Λ` are bounded by Plancherel applied to
  `f - P_Λ * f`, giving the weight `min((t/Λ)², (Λ/t)²)`.
* `H2` (middle frequencies): the windows of `S_{Λ₂} - S_{Λ₁}` are bounded through the derivative
  by `∫ |A|² |P̂_{Λ₂} - P̂_{Λ₁}|²`.
* `H3` (low frequencies): the difference of the two windows of `S_T` is bounded through the
  second derivative by `(h₂/X)² ∫ |A|² t² P̂_T²`.
* `H4`: the mean value theorem for Dirichlet polynomials (sharp form).

`main` proves the discrete-to-continuous identity, the splitting `(u+v+w)² ≤ 3(u²+v²+w²)`, and
the bounds on the low-frequency integrals by `H4`. If `T₀³h₂ > X` the bound is trivial.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset Filter MeasureTheory
open scoped Topology Interval

private lemma S_diff (a : ℕ → ℂ) (X x h : ℕ) (hXx : X ≤ x) (hxh : x + h ≤ 4 * X + 1) (y : ℝ)
    (hy1 : (x : ℝ) - 1 < y) (hy2 : y < x) :
    (∑ n ∈ (Finset.Icc X (4 * X)).filter (fun n : ℕ => (n : ℝ) < y + h), a n) -
      (∑ n ∈ (Finset.Icc X (4 * X)).filter (fun n : ℕ => (n : ℝ) < y), a n) =
      ∑ r ∈ range h, a (x + r) := by
  have e1 : (Finset.Icc X (4 * X)).filter (fun n : ℕ => (n : ℝ) < y + h) =
      (Finset.Icc X (4 * X)).filter (fun n : ℕ => n < x + h) := by
    apply filter_congr; intro n _
    constructor
    · intro hn
      have : (n : ℝ) < x + h := by linarith
      exact_mod_cast this
    · intro hn
      have : n + 1 ≤ x + h := hn
      have : (n : ℝ) + 1 ≤ x + h := by exact_mod_cast this
      linarith
  have e2 : (Finset.Icc X (4 * X)).filter (fun n : ℕ => (n : ℝ) < y) =
      (Finset.Icc X (4 * X)).filter (fun n : ℕ => n < x) := by
    apply filter_congr; intro n _
    constructor
    · intro hn
      have : (n : ℝ) < x := by linarith
      exact_mod_cast this
    · intro hn
      have : n + 1 ≤ x := hn
      have : (n : ℝ) + 1 ≤ x := by exact_mod_cast this
      linarith
  have e3 : (Finset.Icc X (4 * X)).filter (fun n : ℕ => n < x + h) =
      (Finset.Icc X (4 * X)).filter (fun n : ℕ => n < x) ∪ Finset.Ico x (x + h) := by
    ext n; simp only [mem_filter, Finset.mem_Icc, mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint ((Finset.Icc X (4 * X)).filter (fun n : ℕ => n < x)) (Finset.Ico x (x + h)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [mem_filter, Finset.mem_Ico] at h1 h2; omega
  rw [e1, e2, e3, sum_union hdisj, add_sub_cancel_left, sum_Ico_eq_sum_range]
  simp

private lemma piece (φ : ℝ → ℝ) (lo : ℝ) (c : ℝ) (hφ : ∀ y, lo < y → y < lo + 1 → φ y = c) :
    IntervalIntegrable φ volume lo (lo + 1) ∧ ∫ y in lo..(lo + 1), φ y = c := by
  have hae : ∀ᵐ y ∂volume, y ∈ Set.Ioc lo (lo + 1) → φ y = c := by
    filter_upwards [volume.ae_ne (lo + 1)] with y hy hmem
    exact hφ y hmem.1 (lt_of_le_of_ne hmem.2 hy)
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hc : IntegrableOn (fun _ : ℝ => c) (Set.Ioc lo (lo + 1)) volume := integrableOn_const (by simp)
    refine hc.congr_fun_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae] with y hy hmem
    exact (hy hmem).symm
  · have hae' : ∀ᵐ y ∂volume, y ∈ Set.Ioc (lo + 1) lo → φ y = c := by
      filter_upwards with y hy
      exact absurd (hy.1.trans_le hy.2) (by linarith)
    rw [intervalIntegral.integral_congr_ae' (g := fun _ => c) hae hae']
    simp

private lemma disc_cont (φ : ℝ → ℝ) (X : ℕ) (c : ℕ → ℝ)
    (hφ : ∀ k < X, ∀ y, (X : ℝ) - 1 + k < y → y < (X : ℝ) - 1 + k + 1 → φ y = c (X + k)) :
    IntervalIntegrable φ volume ((X : ℝ) - 1) (2 * X - 1) ∧
      ∫ y in ((X : ℝ) - 1)..(2 * X - 1), φ y = ∑ x ∈ Finset.Ico X (2 * X), c x := by
  set pt : ℕ → ℝ := fun k => (X : ℝ) - 1 + k with hpt
  have hp : ∀ k < X, IntervalIntegrable φ volume (pt k) (pt (k + 1)) ∧
      ∫ y in (pt k)..(pt (k + 1)), φ y = c (X + k) := by
    intro k hk
    have e : pt (k + 1) = pt k + 1 := by simp only [hpt]; push_cast; ring
    rw [e]
    exact piece φ (pt k) (c (X + k)) (fun y h1 h2 => hφ k hk y h1 h2)
  have h0 : pt 0 = (X : ℝ) - 1 := by simp [hpt]
  have hX : pt X = 2 * X - 1 := by simp only [hpt]; ring
  constructor
  · have := IntervalIntegrable.trans_iterate (fun k hk => (hp k hk).1)
    rwa [h0, hX] at this
  · rw [← h0, ← hX, ← intervalIntegral.sum_integral_adjacent_intervals (fun k hk => (hp k hk).1)]
    rw [sum_congr rfl (fun k hk => (hp k (mem_range.mp hk)).2)]
    rw [sum_Ico_eq_sum_range, show 2 * X - X = X by omega]

private lemma sq3 (u v w : ℂ) : ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
    (norm_add_le _ _).trans (by linarith [norm_add_le u v])
  have h0 : 0 ≤ ‖u + v + w‖ := norm_nonneg _
  nlinarith [norm_nonneg u, norm_nonneg v, norm_nonneg w, sq_nonneg (‖u‖ - ‖v‖),
    sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖u‖ - ‖w‖)]

private lemma sq2 (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_sub_le u v
  have h0 : 0 ≤ ‖u - v‖ := norm_nonneg _
  nlinarith [norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]


private lemma integrand_cont (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) (σ : ℂ → ℂ) (hσ : Continuous σ) :
    Continuous (fun t : ℝ => ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ σ (t : ℂ)‖ ^ 2) := by
  apply Continuous.pow; apply Continuous.norm
  apply continuous_finsetSum; intro m hm
  have hm0 : (m : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (show m ≠ 0 by omega)
  exact continuous_const.mul (Continuous.const_cpow (hσ.comp Complex.continuous_ofReal) (Or.inl hm0))

private lemma F_cont (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) :
    Continuous (fun t : ℝ =>
      ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 +
      ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 - t * Complex.I))‖ ^ 2) :=
  (integrand_cont a X hX (fun z => -(1 + z * Complex.I)) (by fun_prop)).add
    (integrand_cont a X hX (fun z => -(1 - z * Complex.I)) (by fun_prop))

private lemma F_int_le (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (CM : ℝ) (hCM : 0 < CM)
    (hMVT : ∀ b : ℕ → ℂ, ∀ N : ℕ, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
        CM * (T + N) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) (T : ℝ) (hT : 1 ≤ T) :
    ∫ t in (0 : ℝ)..T,
      (‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 +
       ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 - t * Complex.I))‖ ^ 2) ≤
      CM * (T + 4 * X) * (4 / X) := by
  set φ : ℝ → ℝ := fun t =>
    ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2 with hφ
  have hφc : Continuous φ := integrand_cont a X hX (fun z => -(1 + z * Complex.I)) (by fun_prop)
  have hneg : ∀ t : ℝ, ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 - t * Complex.I))‖ ^ 2 =
      φ (-t) := by
    intro t; simp only [hφ]; congr 4; ext m; congr 2; push_cast; ring
  simp_rw [hneg]
  have hφnc : Continuous (fun t => φ (-t)) := hφc.comp continuous_neg
  rw [intervalIntegral.integral_add (hφc.intervalIntegrable _ _) (hφnc.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg (fun t => φ t), neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hφc.intervalIntegrable _ _)
      (hφc.intervalIntegrable _ _)]
  -- `φ` as a Dirichlet polynomial with coefficients `a n / n`
  set b : ℕ → ℂ := fun n => if X ≤ n then a n / n else 0 with hb
  have hφb : ∀ t : ℝ, φ t = ‖∑ n ∈ Finset.Icc 1 (4 * X), b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
    intro t
    simp only [hφ]
    congr 2
    rw [← sum_subset (s₁ := Finset.Icc X (4 * X)) (s₂ := Finset.Icc 1 (4 * X))]
    · apply sum_congr rfl; intro m hm
      have hm' := Finset.mem_Icc.mp hm
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      simp only [hb, if_pos hm'.1]
      rw [show -(1 + (t : ℂ) * Complex.I) = -1 + (-(t : ℂ) * Complex.I) by ring,
        Complex.cpow_add _ _ hm0, Complex.cpow_neg_one]
      field_simp
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m hm hm'
      simp only [Finset.mem_Icc] at hm hm'
      simp only [hb]; rw [if_neg (by omega)]; simp
  simp_rw [hφb]
  have hbsum : ∑ n ∈ Finset.Icc 1 (4 * X), ‖b n‖ ^ 2 ≤ 4 / X := by
    have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
    calc ∑ n ∈ Finset.Icc 1 (4 * X), ‖b n‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 (4 * X), (if X ≤ n then (1 / (X : ℝ)) ^ 2 else 0) := by
          apply sum_le_sum; intro n hn
          simp only [hb]
          split_ifs with h
          · rw [norm_div, Complex.norm_natCast]
            have hn : (X : ℝ) ≤ n := by exact_mod_cast h
            have hn0 : (0 : ℝ) < n := by linarith
            have h1 : ‖a n‖ / n ≤ 1 / X := by
              rw [div_le_div_iff₀ hn0 (by linarith)]; nlinarith [ha n, norm_nonneg (a n)]
            exact pow_le_pow_left₀ (by positivity) h1 2
          · simp
      _ = ((Finset.Icc X (4 * X)).card : ℝ) * (1 / (X : ℝ)) ^ 2 := by
          rw [← sum_filter]
          have : (Finset.Icc 1 (4 * X)).filter (fun n => X ≤ n) = Finset.Icc X (4 * X) := by
            ext n; simp only [mem_filter, Finset.mem_Icc]; omega
          rw [this, sum_const, nsmul_eq_mul]
      _ ≤ 4 / X := by
          rw [Nat.card_Icc]
          have : ((4 * X + 1 - X : ℕ) : ℝ) = 3 * X + 1 := by
            rw [show 4 * X + 1 - X = 3 * X + 1 by omega]; push_cast; ring
          rw [this]
          rw [div_pow, one_pow, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hmv := hMVT b (4 * X) T hT
  push_cast at hmv
  calc _ ≤ CM * (T + 4 * X) * ∑ n ∈ Finset.Icc 1 (4 * X), ‖b n‖ ^ 2 := hmv
    _ ≤ CM * (T + 4 * X) * (4 / X) := by
        have : 0 ≤ CM * (T + 4 * X) := by positivity
        exact mul_le_mul_of_nonneg_left hbsum this


/-- High frequencies: the windows of `S - S_Λ`. -/
def H1 : Prop :=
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
      C * ((T₀ / Λ) ^ 2 * (∫ t in (0 : ℝ)..T₀, F t) + (∫ t in T₀..Λ, F t) + B)

/-- Middle frequencies: the windows of `S_{Λ₂} - S_{Λ₁}`. -/
def H2 : Prop :=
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
      C * ((T₀ / Λ₁) ^ 4 * (∫ t in (0 : ℝ)..T₀, F t) + (∫ t in T₀..Λ₂, F t) + B)

/-- Low frequencies: the difference of the two windows of `S_T`. -/
def H3 : Prop :=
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
      C * (h₂ * T / X) ^ 2 * ((∫ t in (0 : ℝ)..T, F t) + B)

/-- The mean value theorem for Dirichlet polynomials (sharp form). -/
def H4 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ → ℂ, ∀ N : ℕ, ∀ T : ℝ, 1 ≤ T →
    ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
      C * (T + N) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2


set_option maxHeartbeats 16000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hHi hMi hLo hMV
  obtain ⟨C₁, hC₁, hHi⟩ := hHi
  obtain ⟨C₂, hC₂, hMi⟩ := hMi
  obtain ⟨C₃, hC₃, hLo⟩ := hLo
  obtain ⟨CM, hCM, hMV⟩ := hMV
  refine ⟨4 + 132 * C₃ * CM + 240 * (C₁ + C₂) * CM + 12 * (C₁ + C₂), by positivity, ?_⟩
  intro a ha X h₁ h₂ hX hh₁ hh₁₂ hh₂X T₀ hT₀ hT₀X B hB
  have hX1 : 1 ≤ X := by omega
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hh₁r : (1 : ℝ) ≤ h₁ := by exact_mod_cast hh₁
  have hh₁₂r : (h₁ : ℝ) ≤ h₂ := by exact_mod_cast hh₁₂
  have hh₂Xr : (h₂ : ℝ) ≤ X := by exact_mod_cast hh₂X
  have hh₁X : h₁ ≤ X := le_trans hh₁₂ hh₂X
  set F : ℝ → ℝ := fun t =>
    ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 +
    ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 - t * Complex.I))‖ ^ 2 with hF
  have hFc : Continuous F := F_cont a X hX1
  have hF0 : ∀ t, 0 ≤ F t := fun t => by simp only [hF]; positivity
  have hI : ∀ T : ℝ, 1 ≤ T → ∫ t in (0 : ℝ)..T, F t ≤ CM * (T + 4 * X) * (4 / X) :=
    fun T hT => F_int_le a ha X hX1 CM hCM hMV T hT
  set Λ : ℝ := (X : ℝ) / h₁ with hΛ
  set Imid : ℝ := intervalIntegral F T₀ Λ volume with hImid
  have hΛX : Λ ≤ X := div_le_self hXpos.le hh₁r
  have hT₀X' : T₀ ≤ X := hT₀X.trans hΛX
  have hBΛ : ∀ T : ℝ, Λ ≤ T → Λ / T * ∫ t in T..(2 * T), F t ≤ B := by
    intro T hT
    have := hB T hT
    rwa [div_div] at *
  have hMid0 : 0 ≤ Imid := intervalIntegral.integral_nonneg hT₀X (fun t _ => hF0 t)
  have hB0 : 0 ≤ B := by
    have hΛ0 : 0 < Λ := lt_of_lt_of_le (by norm_num) (hT₀.trans hT₀X)
    have h1 := hBΛ Λ le_rfl
    have h2 : 0 ≤ ∫ t in Λ..(2 * Λ), F t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => hF0 t)
    have h3 : 0 ≤ Λ / Λ * ∫ t in Λ..(2 * Λ), F t := mul_nonneg (by positivity) h2
    linarith
  have hh₁sq : (h₁ : ℝ) ^ 2 ≤ T₀ * h₂ * X := by
    have h1 := mul_le_mul hh₁₂r hh₁₂r (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hh₂Xr (show (0:ℝ) ≤ h₂ by linarith)
    have h3 : (h₂ : ℝ) * X ≤ T₀ * h₂ * X := by nlinarith [mul_pos (show (0:ℝ) < h₂ by linarith) hXpos]
    nlinarith
  set ε₀ : ℝ := T₀ ^ 3 * h₂ / X with hε₀
  have hε₀0 : 0 ≤ ε₀ := by positivity
  have hRHS0 : 0 ≤ 1 / (h₁ : ℝ) := by positivity
  set Ctot : ℝ := 4 + 132 * C₃ * CM + 240 * (C₁ + C₂) * CM + 12 * (C₁ + C₂) with hCtot
  -- the window norms are at most one
  have hwin : ∀ (x h : ℕ), 1 ≤ h → ‖(1 / (h : ℂ)) * ∑ r ∈ range h, a (x + r)‖ ≤ 1 := by
    intro x h hh
    have hhr : (0 : ℝ) < h := by exact_mod_cast hh
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div_mul_eq_div, div_le_one hhr]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ range h, ‖a (x + r)‖ ≤ ∑ _r ∈ range h, (1 : ℝ) := sum_le_sum fun r _ => ha _
      _ = h := by simp
  by_cases htriv : (X : ℝ) < T₀ ^ 3 * h₂
  · ------------------------------------------------------------ trivial range
    have hε1 : 1 ≤ ε₀ := by rw [hε₀, le_div_iff₀ hXpos]; linarith
    have hc4 : ∀ x ∈ Finset.Ico X (2 * X), ‖(1 / (h₁ : ℂ)) * ∑ r ∈ range h₁, a (x + r) -
        (1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, a (x + r)‖ ^ 2 ≤ 4 := by
      intro x _
      have h1 := hwin x h₁ hh₁
      have h2 := hwin x h₂ (le_trans hh₁ hh₁₂)
      have h3 := norm_sub_le ((1 / (h₁ : ℂ)) * ∑ r ∈ range h₁, a (x + r))
        ((1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, a (x + r))
      have h4 := norm_nonneg ((1 / (h₁ : ℂ)) * ∑ r ∈ range h₁, a (x + r) -
        (1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, a (x + r))
      nlinarith
    calc (1 / (X : ℝ)) * ∑ x ∈ Finset.Ico X (2 * X), ‖(1 / (h₁ : ℂ)) * ∑ r ∈ range h₁, a (x + r) -
          (1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, a (x + r)‖ ^ 2
        ≤ (1 / (X : ℝ)) * ∑ _x ∈ Finset.Ico X (2 * X), (4 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hc4) (by positivity)
      _ = 4 := by
          rw [sum_const, Nat.card_Ico, show 2 * X - X = X by omega, nsmul_eq_mul]; field_simp
      _ ≤ Ctot * ε₀ := by
          have : 4 ≤ Ctot := by rw [hCtot]; nlinarith [mul_pos hC₃ hCM, mul_pos hC₁ hCM, mul_pos hC₂ hCM]
          nlinarith
      _ ≤ Ctot * (ε₀ + 1 / h₁ + Imid + B) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  · ------------------------------------------------------------ main range
    push Not at htriv
    have hε1 : ε₀ ≤ 1 := by rw [hε₀, div_le_one hXpos]; exact htriv
    set T₁ : ℝ := Real.sqrt (X / (T₀ * h₂)) with hT₁
    have hz0 : 0 ≤ (X : ℝ) / (T₀ * h₂) := by positivity
    have hT₁sq : T₁ ^ 2 = X / (T₀ * h₂) := Real.sq_sqrt hz0
    have hT₁0 : 0 ≤ T₁ := Real.sqrt_nonneg _
    have hT₀T₁ : T₀ ≤ T₁ := by
      rw [hT₁]; apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]; nlinarith
    have hT₁1 : 1 ≤ T₁ := hT₀.trans hT₀T₁
    have hT₁Λ : T₁ ≤ Λ := by
      have hΛsq : Λ = Real.sqrt (Λ ^ 2) := by rw [Real.sqrt_sq (by positivity)]
      rw [hT₁, hΛsq]
      apply Real.sqrt_le_sqrt
      rw [hΛ, div_pow, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
      have h4 := mul_le_mul_of_nonneg_left hh₁sq hXpos.le
      nlinarith
    have hT₁X : T₁ ≤ X := hT₁Λ.trans hΛX
    have e1 : (h₂ * T₁ / X) ^ 2 ≤ ε₀ := by
      rw [div_pow, mul_pow, hT₁sq, hε₀]
      rw [div_le_div_iff₀ (by positivity) hXpos]
      have hT03 : 1 ≤ T₀ ^ 4 := one_le_pow₀ hT₀
      field_simp
      nlinarith [mul_pos (show (0:ℝ) < h₂ by linarith) hXpos]
    have e2 : (T₀ / T₁) ^ 4 ≤ ε₀ := by
      have : (T₀ / T₁) ^ 4 = ε₀ ^ 2 := by
        rw [show (T₀ / T₁) ^ 4 = (T₀ ^ 2 / T₁ ^ 2) ^ 2 by ring, hT₁sq, hε₀]
        field_simp
      rw [this]; nlinarith
    have e3 : (T₀ / Λ) ^ 2 ≤ ε₀ := by
      rw [hΛ, hε₀, div_div_eq_mul_div, div_pow, div_le_div_iff₀ (by positivity) hXpos]
      have h4 := mul_le_mul_of_nonneg_left hh₁sq (show (0:ℝ) ≤ T₀ ^ 2 * X by positivity)
      nlinarith
    -- integrals of `F`
    have hI₀ : ∫ t in (0 : ℝ)..T₀, F t ≤ 20 * CM := by
      have := hI T₀ hT₀
      have : CM * (T₀ + 4 * X) * (4 / X) ≤ 20 * CM := by
        have h5 : (T₀ + 4 * X) * (4 / X) ≤ 20 := by
          rw [mul_div_assoc', div_le_iff₀ hXpos]; nlinarith
        calc CM * (T₀ + 4 * X) * (4 / X) = CM * ((T₀ + 4 * X) * (4 / X)) := by ring
          _ ≤ CM * 20 := mul_le_mul_of_nonneg_left h5 hCM.le
          _ = 20 * CM := by ring
      linarith
    have hI₁ : ∫ t in (0 : ℝ)..T₁, F t ≤ 20 * CM := by
      have := hI T₁ hT₁1
      have : CM * (T₁ + 4 * X) * (4 / X) ≤ 20 * CM := by
        have h5 : (T₁ + 4 * X) * (4 / X) ≤ 20 := by
          rw [mul_div_assoc', div_le_iff₀ hXpos]; nlinarith
        calc CM * (T₁ + 4 * X) * (4 / X) = CM * ((T₁ + 4 * X) * (4 / X)) := by ring
          _ ≤ CM * 20 := mul_le_mul_of_nonneg_left h5 hCM.le
          _ = 20 * CM := by ring
      linarith
    have hB' : ∀ T' : ℝ, T₁ ≤ T' → T₁ / T' * ∫ t in T'..(2 * T'), F t ≤ 24 * CM := by
      intro T' hT'
      have hT'0 : 0 < T' := by linarith
      have h1 : ∫ t in T'..(2 * T'), F t ≤ ∫ t in (0 : ℝ)..(2 * T'), F t := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (b := T')
          (hFc.intervalIntegrable (μ := volume) 0 T') (hFc.intervalIntegrable (μ := volume) T' (2 * T'))]
        have := intervalIntegral.integral_nonneg (μ := volume) hT'0.le (fun t _ => hF0 t)
        linarith
      have h2 := hI (2 * T') (by linarith)
      have h3 : T₁ / T' * (CM * (2 * T' + 4 * X) * (4 / X)) ≤ 24 * CM := by
        have : T₁ / T' * (CM * (2 * T' + 4 * X) * (4 / X)) =
            4 * CM * (2 * (T₁ / X) + 4 * (T₁ / T')) := by field_simp
        rw [this]
        have h4 : T₁ / X ≤ 1 := by rw [div_le_one hXpos]; exact hT₁X
        have h5 : T₁ / T' ≤ 1 := by rw [div_le_one hT'0]; exact hT'
        nlinarith
      calc T₁ / T' * ∫ t in T'..(2 * T'), F t ≤ T₁ / T' * (CM * (2 * T' + 4 * X) * (4 / X)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ ≤ 24 * CM := h3
    -- the partial sums and their smoothings
    set S : ℝ → ℂ := fun y => ∑ n ∈ (Finset.Icc X (4 * X)).filter (fun n : ℕ => (n : ℝ) < y), a n
      with hS
    set Sm : ℝ → ℝ → ℂ := fun L y =>
      ∫ u : ℝ, S (y * Real.exp (-u)) * ((Real.exp u * (L / 2 * Real.exp (-(L * |u|))) : ℝ) : ℂ)
      with hSm
    set Glo : ℝ → ℂ := fun y => Sm T₁ y with hGlo
    set Gmi : ℝ → ℂ := fun y => Sm Λ y - Sm T₁ y with hGmi
    set Ghi : ℝ → ℂ := fun y => S y - Sm Λ y with hGhi
    obtain ⟨iL, bL⟩ := hLo a ha X h₁ h₂ hX hh₁ hh₁₂ hh₂X T₁ (24 * CM) hT₁1 F (fun t => rfl) hB'
      S Glo (fun y => rfl) (fun y => rfl)
    obtain ⟨iM1, bM1⟩ := hMi a ha X h₁ hX hh₁ hh₁X T₁ Λ T₀ B hT₀ hT₀T₁ hT₁Λ F (fun t => rfl) hBΛ
      S Gmi (fun y => rfl) (fun y => rfl)
    obtain ⟨iM2, bM2⟩ := hMi a ha X h₂ hX (le_trans hh₁ hh₁₂) hh₂X T₁ Λ T₀ B hT₀ hT₀T₁ hT₁Λ F
      (fun t => rfl) hBΛ S Gmi (fun y => rfl) (fun y => rfl)
    obtain ⟨iH1, bH1⟩ := hHi a ha X h₁ hX hh₁ hh₁X Λ T₀ B hT₀ hT₀X le_rfl F (fun t => rfl) hBΛ
      S Ghi (fun y => rfl) (fun y => rfl)
    obtain ⟨iH2, bH2⟩ := hHi a ha X h₂ hX (le_trans hh₁ hh₁₂) hh₂X Λ T₀ B hT₀ hT₀X
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hh₁₂r) F (fun t => rfl) hBΛ
      S Ghi (fun y => rfl) (fun y => rfl)
    have hIeq : intervalIntegral (fun t => F t) T₀ Λ volume = Imid := rfl
    rw [hIeq] at bM1 bM2 bH1 bH2
    -- the discrete sum as an integral
    set Dc : ℝ → ℂ := fun y => (S (y + h₁) - S y) / h₁ - (S (y + h₂) - S y) / h₂ with hDc
    obtain ⟨iD, eD⟩ := disc_cont (fun y => ‖Dc y‖ ^ 2) X
      (fun x => ‖(1 / (h₁ : ℂ)) * ∑ r ∈ range h₁, a (x + r) -
        (1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, a (x + r)‖ ^ 2)
      (by
        intro k hk y hy1 hy2
        have hxk1 : (((X + k : ℕ) : ℝ)) - 1 < y := by push_cast; linarith
        have hxk2 : y < ((X + k : ℕ) : ℝ) := by push_cast; linarith
        have d1 := S_diff a X (X + k) h₁ (by omega) (by omega) y hxk1 hxk2
        have d2 := S_diff a X (X + k) h₂ (by omega) (by omega) y hxk1 hxk2
        simp only [hDc, hS]
        rw [d1, d2, div_eq_inv_mul, div_eq_inv_mul, one_div, one_div])
    -- splitting the window difference
    have hpt : ∀ y ∈ Set.Icc ((X : ℝ) - 1) (2 * X - 1), ‖Dc y‖ ^ 2 ≤
        3 * ‖(Glo (y + h₁) - Glo y) / h₁ - (Glo (y + h₂) - Glo y) / h₂‖ ^ 2 +
        6 * ‖(Gmi (y + h₁) - Gmi y) / h₁‖ ^ 2 + 6 * ‖(Gmi (y + h₂) - Gmi y) / h₂‖ ^ 2 +
        6 * ‖(Ghi (y + h₁) - Ghi y) / h₁‖ ^ 2 + 6 * ‖(Ghi (y + h₂) - Ghi y) / h₂‖ ^ 2 := by
      intro y _
      have hsplit : Dc y = ((Glo (y + h₁) - Glo y) / h₁ - (Glo (y + h₂) - Glo y) / h₂) +
          ((Gmi (y + h₁) - Gmi y) / h₁ - (Gmi (y + h₂) - Gmi y) / h₂) +
          ((Ghi (y + h₁) - Ghi y) / h₁ - (Ghi (y + h₂) - Ghi y) / h₂) := by
        simp only [hDc, hGlo, hGmi, hGhi]; ring
      rw [hsplit]
      refine (sq3 _ _ _).trans ?_
      have := sq2 ((Gmi (y + h₁) - Gmi y) / h₁) ((Gmi (y + h₂) - Gmi y) / h₂)
      have := sq2 ((Ghi (y + h₁) - Ghi y) / h₁) ((Ghi (y + h₂) - Ghi y) / h₂)
      linarith
    have hX12 : (X : ℝ) - 1 ≤ 2 * X - 1 := by linarith
    have hint := intervalIntegral.integral_mono_on hX12 iD
      ((((iL.const_mul 3).add (iM1.const_mul 6)).add (iM2.const_mul 6)).add (iH1.const_mul 6) |>.add
        (iH2.const_mul 6)) hpt
    rw [intervalIntegral.integral_add (((iL.const_mul 3).add (iM1.const_mul 6)).add (iM2.const_mul 6)
        |>.add (iH1.const_mul 6)) (iH2.const_mul 6),
      intervalIntegral.integral_add (((iL.const_mul 3).add (iM1.const_mul 6)).add (iM2.const_mul 6))
        (iH1.const_mul 6),
      intervalIntegral.integral_add ((iL.const_mul 3).add (iM1.const_mul 6)) (iM2.const_mul 6),
      intervalIntegral.integral_add (iL.const_mul 3) (iM1.const_mul 6),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hint
    rw [← eD]
    -- the final bounds
    have bL' : (1 / (X : ℝ)) * ∫ y in ((X : ℝ) - 1)..(2 * X - 1),
        ‖(Glo (y + h₁) - Glo y) / h₁ - (Glo (y + h₂) - Glo y) / h₂‖ ^ 2 ≤ C₃ * ε₀ * (44 * CM) := by
      refine bL.trans ?_
      have : (∫ t in (0 : ℝ)..T₁, F t) + 24 * CM ≤ 44 * CM := by linarith
      have h0 : 0 ≤ (∫ t in (0 : ℝ)..T₁, F t) + 24 * CM := by
        have := intervalIntegral.integral_nonneg (μ := volume) (show (0:ℝ) ≤ T₁ by linarith) (fun t _ => hF0 t)
        linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left e1 hC₃.le) this h0 (by positivity)
    have hI₀0 : 0 ≤ ∫ t in (0 : ℝ)..T₀, F t :=
      intervalIntegral.integral_nonneg (by linarith) (fun t _ => hF0 t)
    have bMx : C₂ * ((T₀ / T₁) ^ 4 * (∫ t in (0 : ℝ)..T₀, F t) + Imid + B) ≤
        C₂ * (ε₀ * (20 * CM) + Imid + B) := by
      apply mul_le_mul_of_nonneg_left _ hC₂.le
      have : (T₀ / T₁) ^ 4 * (∫ t in (0 : ℝ)..T₀, F t) ≤ ε₀ * (20 * CM) :=
        mul_le_mul e2 hI₀ hI₀0 hε₀0
      linarith
    have bHx : C₁ * ((T₀ / Λ) ^ 2 * (∫ t in (0 : ℝ)..T₀, F t) + Imid + B) ≤
        C₁ * (ε₀ * (20 * CM) + Imid + B) := by
      apply mul_le_mul_of_nonneg_left _ hC₁.le
      have : (T₀ / Λ) ^ 2 * (∫ t in (0 : ℝ)..T₀, F t) ≤ ε₀ * (20 * CM) :=
        mul_le_mul e3 hI₀ hI₀0 hε₀0
      linarith
    have hfinal : (1 / (X : ℝ)) * ∫ y in ((X : ℝ) - 1)..(2 * X - 1), ‖Dc y‖ ^ 2 ≤
        3 * (C₃ * ε₀ * (44 * CM)) + 12 * (C₂ * (ε₀ * (20 * CM) + Imid + B)) +
          12 * (C₁ * (ε₀ * (20 * CM) + Imid + B)) := by
      have hX0 : (0 : ℝ) ≤ 1 / X := by positivity
      have := mul_le_mul_of_nonneg_left hint hX0
      have e : (1 / (X : ℝ)) * (3 * (∫ y in ((X : ℝ) - 1)..(2 * X - 1),
          ‖(Glo (y + h₁) - Glo y) / h₁ - (Glo (y + h₂) - Glo y) / h₂‖ ^ 2) +
          6 * (∫ y in ((X : ℝ) - 1)..(2 * X - 1), ‖(Gmi (y + h₁) - Gmi y) / h₁‖ ^ 2) +
          6 * (∫ y in ((X : ℝ) - 1)..(2 * X - 1), ‖(Gmi (y + h₂) - Gmi y) / h₂‖ ^ 2) +
          6 * (∫ y in ((X : ℝ) - 1)..(2 * X - 1), ‖(Ghi (y + h₁) - Ghi y) / h₁‖ ^ 2) +
          6 * (∫ y in ((X : ℝ) - 1)..(2 * X - 1), ‖(Ghi (y + h₂) - Ghi y) / h₂‖ ^ 2)) =
          3 * ((1 / (X : ℝ)) * ∫ y in ((X : ℝ) - 1)..(2 * X - 1),
            ‖(Glo (y + h₁) - Glo y) / h₁ - (Glo (y + h₂) - Glo y) / h₂‖ ^ 2) +
          6 * ((1 / (X : ℝ)) * ∫ y in ((X : ℝ) - 1)..(2 * X - 1), ‖(Gmi (y + h₁) - Gmi y) / h₁‖ ^ 2) +
          6 * ((1 / (X : ℝ)) * ∫ y in ((X : ℝ) - 1)..(2 * X - 1), ‖(Gmi (y + h₂) - Gmi y) / h₂‖ ^ 2) +
          6 * ((1 / (X : ℝ)) * ∫ y in ((X : ℝ) - 1)..(2 * X - 1), ‖(Ghi (y + h₁) - Ghi y) / h₁‖ ^ 2) +
          6 * ((1 / (X : ℝ)) * ∫ y in ((X : ℝ) - 1)..(2 * X - 1), ‖(Ghi (y + h₂) - Ghi y) / h₂‖ ^ 2) := by
        ring
      rw [e] at this
      linarith [bM1.trans bMx, bM2.trans bMx, bH1.trans bHx, bH2.trans bHx]
    have hCB : 0 ≤ Imid + B := by linarith
    have hfin2 : 3 * (C₃ * ε₀ * (44 * CM)) + 12 * (C₂ * (ε₀ * (20 * CM) + Imid + B)) +
        12 * (C₁ * (ε₀ * (20 * CM) + Imid + B)) ≤ Ctot * (ε₀ + 1 / h₁ + Imid + B) := by
      have hr : 0 ≤ 1 / (h₁ : ℝ) + Imid + B := by linarith
      have key : Ctot * (ε₀ + 1 / h₁ + Imid + B) - (3 * (C₃ * ε₀ * (44 * CM)) +
          12 * (C₂ * (ε₀ * (20 * CM) + Imid + B)) + 12 * (C₁ * (ε₀ * (20 * CM) + Imid + B))) =
          4 * (ε₀ + 1 / h₁ + Imid + B) + 132 * (C₃ * CM * (1 / h₁ + Imid + B)) +
          240 * ((C₁ + C₂) * CM * (1 / h₁ + Imid + B)) + 12 * ((C₁ + C₂) * (ε₀ + 1 / h₁)) := by
        rw [hCtot]; ring
      have p1 : 0 ≤ C₃ * CM * (1 / (h₁ : ℝ) + Imid + B) := by positivity
      have p2 : 0 ≤ (C₁ + C₂) * CM * (1 / (h₁ : ℝ) + Imid + B) := by positivity
      have p3 : 0 ≤ (C₁ + C₂) * (ε₀ + 1 / (h₁ : ℝ)) := by positivity
      linarith
    exact hfinal.trans hfin2

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
