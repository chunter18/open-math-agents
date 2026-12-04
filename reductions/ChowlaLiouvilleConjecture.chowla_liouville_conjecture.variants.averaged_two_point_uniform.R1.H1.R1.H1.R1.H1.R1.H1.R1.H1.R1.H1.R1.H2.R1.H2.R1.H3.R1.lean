import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3
-- Credit: @chunter18

/-!
# The exceptional set `𝒰` of Proposition 1 (Matomäki–Radziwiłł §8.3)

With `P = exp((log X)^{47/48})`, `Q = exp(log X / log log X)`, `H = (log X)^{1/48}`, the prime
polynomials `Q_v(s) = ∑_{P ≤ p ≤ Q, e^{v/H} ≤ p < e^{(v+1)/H}} f(p) p^{-s}` and
`R_v(s) = ∑_{X e^{-v/H} ≤ m ≤ 4X e^{-v/H}} 1_S(m) f(m) m^{-s} / (#{q ∈ [P, Q] prime, q ∣ m} + 1)`:

* `H1`: the mean value theorem (the statement of `H4` of the reduction of Lemma 14).
* `H2`: Lemma 12 (Ramaré-type identity) for this interval, for every measurable set, with the
  error terms (including the sieve bound for integers without prime factors in `[P, Q]`)
  absorbed into `ε` for large `Y`.
* `H3`: on the exceptional set `E` where the prime polynomial `Q_v` is small, any bounded
  polynomial supported on `R_v`'s range contributes little (Lemma 8 at level `J` bounds `E`,
  then Lemma 9).
* `H4`: where `Q_v` is large (Lemmas 8 and 11, and Halász's bound for `R_v` from the prime-sum
  condition).

`main`: for `T ≤ X`, `H2` with `W = E`, then each `v`-term splits along `|Q_v| < (log X)^{-100}`
into `H3` and `H4`; there are at most `2 H log Q` values of `v`. For `T > X`, the mean value
theorem gives `≪ T/X`, which is `≤ ε T e^{L²}/X` for large `L`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

open Finset Filter Real MeasureTheory
open scoped Topology

private lemma cpow_cont (p : ℕ) (s : ℂ → ℂ) (hs : Continuous s) (hs0 : ∀ t : ℝ, s t ≠ 0) :
    Continuous (fun t : ℝ => (p : ℂ) ^ s t) := by
  by_cases hp : p = 0
  · subst hp
    have : (fun t : ℝ => ((0 : ℕ) : ℂ) ^ s t) = fun _ => 0 := by
      funext t; simp [Complex.zero_cpow (hs0 t)]
    rw [this]; exact continuous_const
  · exact (hs.comp Complex.continuous_ofReal).const_cpow (Or.inl (by exact_mod_cast hp))

private lemma poly_cont (S : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ p ∈ S, c p * (p : ℂ) ^ (-(1 + t * Complex.I))) := by
  refine continuous_finsetSum _ (fun p _ => continuous_const.mul ?_)
  refine cpow_cont p (fun z => -(1 + z * Complex.I)) (by fun_prop) (fun z h => ?_)
  have := congrArg Complex.re h; simp at this

private lemma poly_cont' (S : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ p ∈ S, c p * (p : ℂ) ^ (-(1 - t * Complex.I))) := by
  refine continuous_finsetSum _ (fun p _ => continuous_const.mul ?_)
  refine cpow_cont p (fun z => -(1 - z * Complex.I)) (by fun_prop) (fun z h => ?_)
  have := congrArg Complex.re h; simp at this

private lemma E_meas (C : ℝ) (d : ℕ → ℝ) (φ : ℕ → ℝ → ℂ) (hφ : ∀ v, Continuous (φ v)) :
    MeasurableSet {t : ℝ | ∃ v : ℕ, (v : ℝ) ≤ C ∧ d v < ‖φ v t‖} := by
  have : {t : ℝ | ∃ v : ℕ, (v : ℝ) ≤ C ∧ d v < ‖φ v t‖} =
      ⋃ v : ℕ, ({_t : ℝ | (v : ℝ) ≤ C} ∩ {t : ℝ | d v < ‖φ v t‖}) := by
    ext t; simp
  rw [this]
  exact MeasurableSet.iUnion fun v => (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (hφ v).norm.measurable)

private lemma ind_ii (g : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S) (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (S.indicator g) volume a b :=
  ⟨(hg.intervalIntegrable a b).1.indicator hS, (hg.intervalIntegrable a b).2.indicator hS⟩

private lemma split3 (g : ℝ → ℝ) (hg0 : ∀ t, 0 ≤ g t) (hgc : Continuous g) (P : ℝ → Prop)
    (φ : ℝ → ℝ) (c : ℝ) (hP : MeasurableSet {t | P t}) (hφ : Continuous φ) (a b B : ℝ) (hab : a ≤ b)
    (h1 : ∫ t in a..b, Set.indicator {t | P t ∧ φ t < c} g t ≤ B)
    (h2 : ∫ t in a..b, Set.indicator {t | c ≤ φ t} g t ≤ B) :
    ∫ t in a..b, Set.indicator {t | P t} g t ≤ 2 * B := by
  have hS1 : MeasurableSet {t | P t ∧ φ t < c} :=
    hP.inter (measurableSet_lt hφ.measurable measurable_const)
  have hS2 : MeasurableSet {t | c ≤ φ t} := measurableSet_le measurable_const hφ.measurable
  have hpt : ∀ t, Set.indicator {t | P t} g t ≤
      Set.indicator {t | P t ∧ φ t < c} g t + Set.indicator {t | c ≤ φ t} g t := by
    intro t
    by_cases hp : P t
    · by_cases hc : φ t < c
      · rw [Set.indicator_of_mem (show t ∈ {t | P t} from hp),
          Set.indicator_of_mem (show t ∈ {t | P t ∧ φ t < c} from ⟨hp, hc⟩)]
        have := Set.indicator_nonneg (fun t _ => hg0 t) (s := {t | c ≤ φ t}) t
        linarith
      · rw [Set.indicator_of_mem (show t ∈ {t | P t} from hp),
          Set.indicator_of_mem (show t ∈ {t | c ≤ φ t} from le_of_not_gt hc)]
        have := Set.indicator_nonneg (fun t _ => hg0 t) (s := {t | P t ∧ φ t < c}) t
        linarith
    · rw [Set.indicator_of_notMem (show t ∉ {t | P t} from hp)]
      have := Set.indicator_nonneg (fun t _ => hg0 t) (s := {t | P t ∧ φ t < c}) t
      have := Set.indicator_nonneg (fun t _ => hg0 t) (s := {t | c ≤ φ t}) t
      linarith
  have i0 := ind_ii g _ hP hgc a b
  have i1 := ind_ii g _ hS1 hgc a b
  have i2 := ind_ii g _ hS2 hgc a b
  calc ∫ t in a..b, Set.indicator {t | P t} g t
      ≤ ∫ t in a..b, (Set.indicator {t | P t ∧ φ t < c} g t + Set.indicator {t | c ≤ φ t} g t) :=
        intervalIntegral.integral_mono_on hab i0 (i1.add i2) (fun t _ => hpt t)
    _ = (∫ t in a..b, Set.indicator {t | P t ∧ φ t < c} g t) +
          ∫ t in a..b, Set.indicator {t | c ≤ φ t} g t := intervalIntegral.integral_add i1 i2
    _ ≤ 2 * B := by linarith

private lemma mvt_bound (C0 : ℝ) (hC0 : 0 < C0) (hmvt : ∀ b : ℕ → ℂ, ∀ N : ℕ, ∀ T : ℝ, 1 ≤ T →
    ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
      C0 * (T + N) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2)
    (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (X : ℕ) (hX : 1 ≤ X) (T : ℝ) (hT : 1 ≤ T) :
    ∫ t in (1 : ℝ)..T, ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 ≤
      16 * C0 * (T / X + 1) := by
  set b : ℕ → ℂ := fun n => if X ≤ n then a n / n else 0 with hb
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hrw : ∀ t : ℝ, ∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I)) =
      ∑ n ∈ Finset.Icc 1 (4 * X), b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
    intro t
    rw [← Finset.sum_subset (s₁ := Finset.Icc X (4 * X)) (s₂ := Finset.Icc 1 (4 * X))]
    · apply Finset.sum_congr rfl; intro m hm
      have hm' := Finset.mem_Icc.mp hm
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      simp only [hb, if_pos hm'.1]
      rw [show (-(1 + (t : ℂ) * Complex.I)) = (-1 : ℂ) + (-(t : ℂ) * Complex.I) by ring,
        Complex.cpow_add _ _ hm0, Complex.cpow_neg_one]
      field_simp
    · intro m hm; have := Finset.mem_Icc.mp hm; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    · intro n _ hn
      have : ¬ X ≤ n := by
        intro h; exact hn (Finset.mem_Icc.mpr ⟨h, (Finset.mem_Icc.mp ‹n ∈ _›).2⟩)
      simp [hb, this]
  have hnn : ∀ t : ℝ, 0 ≤ ‖∑ n ∈ Finset.Icc 1 (4 * X), b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 :=
    fun t => sq_nonneg _
  have hcont : Continuous (fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 (4 * X), b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) := by
    refine (continuous_finsetSum _ (fun n hn => continuous_const.mul ?_)).norm.pow 2
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (show n ≠ 0 by omega)
    exact ((by fun_prop : Continuous fun t : ℝ => -(t : ℂ) * Complex.I)).const_cpow (Or.inl hn0)
  have hb2 : ∑ n ∈ Finset.Icc 1 (4 * X), ‖b n‖ ^ 2 ≤ 4 / X := by
    have hpt : ∀ n ∈ Finset.Icc 1 (4 * X), ‖b n‖ ^ 2 ≤ 1 / (X : ℝ) ^ 2 := by
      intro n _
      simp only [hb]
      split_ifs with h
      · have hn : (X : ℝ) ≤ n := by exact_mod_cast h
        rw [norm_div, Complex.norm_natCast, div_pow]
        have h1 := ha n
        have h0 : (0 : ℝ) < n := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have : ‖a n‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (a n)]
        nlinarith [pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ X) hn 2]
      · simp
    calc ∑ n ∈ Finset.Icc 1 (4 * X), ‖b n‖ ^ 2 ≤ ∑ _n ∈ Finset.Icc 1 (4 * X), 1 / (X : ℝ) ^ 2 :=
          Finset.sum_le_sum hpt
      _ = 4 / X := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          push_cast; field_simp
  calc ∫ t in (1 : ℝ)..T, ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2
      = ∫ t in (1 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 (4 * X), b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 := by
        congr 1; funext t; rw [hrw t]
    _ ≤ ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 (4 * X), b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 :=
        intervalIntegral.integral_mono_interval (by linarith) hT le_rfl
          (Filter.Eventually.of_forall hnn) (hcont.intervalIntegrable _ _)
    _ ≤ C0 * (T + ((4 * X : ℕ) : ℝ)) * ∑ n ∈ Finset.Icc 1 (4 * X), ‖b n‖ ^ 2 := hmvt b (4 * X) T hT
    _ ≤ C0 * (T + ((4 * X : ℕ) : ℝ)) * (4 / X) :=
        mul_le_mul_of_nonneg_left hb2 (by positivity)
    _ = 16 * C0 * (T / X + 1) - 12 * C0 * T / X := by push_cast; field_simp; ring
    _ ≤ 16 * C0 * (T / X + 1) := by
        have : 0 ≤ 12 * C0 * T / X := by have : (0:ℝ) ≤ T := by linarith
                                         positivity
        linarith

private lemma arith (C1 ε ε₂ H lq S : ℝ) (n : ℕ) (hC1 : 0 < C1) (hHl : 1 ≤ H * lq)
    (hn : (n : ℝ) ≤ H * lq + 1) (hε₂ : ε₂ = ε / (8 * C1 + 1)) (hε : 0 < ε)
    (hS : S ≤ n * (2 * (ε₂ / (H * lq) ^ 2))) : ε / 2 + C1 * H * lq * S ≤ ε := by
  have h0 : 0 < H * lq := by linarith
  have hε₂0 : 0 < ε₂ := by rw [hε₂]; positivity
  have h1 : C1 * H * lq * S ≤ C1 * (H * lq) * (n * (2 * (ε₂ / (H * lq) ^ 2))) := by
    rw [show C1 * H * lq * S = C1 * (H * lq) * S by ring]
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have h2 : C1 * (H * lq) * (n * (2 * (ε₂ / (H * lq) ^ 2))) = 2 * C1 * ε₂ * (n / (H * lq)) := by
    field_simp
  have h3 : (n : ℝ) / (H * lq) ≤ 2 := by
    rw [div_le_iff₀ h0]; linarith
  have h4 : 2 * C1 * ε₂ * (n / (H * lq)) ≤ 4 * C1 * ε₂ := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * C1 * ε₂)
    linarith
  have h5 : 4 * C1 * ε₂ ≤ ε / 2 := by
    rw [hε₂, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

private lemma arith2 (C1 ε ε₂ H lq : ℝ) (s : Finset ℕ) (F : ℕ → ℝ) (hC1 : 0 < C1) (hHl : 1 ≤ H * lq)
    (hn : (s.card : ℝ) ≤ H * lq + 1) (hε₂ : ε₂ = ε / (8 * C1 + 1)) (hε : 0 < ε)
    (hF : ∀ v ∈ s, F v ≤ 2 * (ε₂ / (H * lq) ^ 2)) : ε / 2 + C1 * H * lq * ∑ v ∈ s, F v ≤ ε := by
  refine arith C1 ε ε₂ H lq _ s.card hC1 hHl hn hε₂ hε ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum hF

private lemma bnd (z : ℂ) (k : ℕ) (hz : ‖z‖ ≤ 1) : ‖z / ((k : ℂ) + 1)‖ ≤ 1 := by
  rw [norm_div]
  have h1 : (1 : ℝ) ≤ ‖(k : ℂ) + 1‖ := by
    rw [show (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos k
  rw [div_le_one (by linarith)]; linarith

private lemma ind_le_int (g : ℝ → ℝ) (E : Set ℝ) (hE : MeasurableSet E) (hg0 : ∀ t, 0 ≤ g t)
    (hgc : Continuous g) (a b : ℝ) (hab : a ≤ b) :
    ∫ t in a..b, E.indicator g t ≤ ∫ t in a..b, g t :=
  intervalIntegral.integral_mono_on hab (ind_ii g E hE hgc a b) (hgc.intervalIntegrable a b)
    (fun t _ => Set.indicator_le_self' (fun t _ => hg0 t) t)

/-- The mean value theorem for Dirichlet polynomials (Matomäki–Radziwiłł Lemma 6). -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ → ℂ, ∀ N : ℕ, ∀ T : ℝ, 1 ≤ T →
    ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
      C * (T + N) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2

/-- Lemma 12 of Matomäki–Radziwiłł (Ramaré-type decomposition) for the interval
`[exp((log X)^{47/48}), exp(log X / log log X)]`, with the errors absorbed into `ε`. -/
def H2 : Prop :=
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
                (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t

/-- Small values of the prime polynomial on the exceptional set `E` (Lemmas 8 and 9 of
Matomäki–Radziwiłł, after discretizing to well-spaced points). -/
def H3 : Prop :=
  ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ᶠ Y : ℕ in atTop,
    let J : ℕ := (((List.range' 1 Y).map fun j : ℕ =>
      (⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊, ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊)).filter
        (fun pr => 2 * log pr.2 ^ 2 ≤ log Y)).length
    let H' : ℝ := J ^ 2 * exp (L / 24)
    ∀ X : ℕ, sqrt Y ≤ X → X ≤ Y →
    let P := exp (log X ^ ((47 : ℝ) / 48))
    let Q := exp (log X / log (log X))
    let H := log X ^ ((1 : ℝ) / 48)
    ∀ v : ℕ, ⌊H * log P⌋₊ ≤ v → v ≤ ⌊H * log Q⌋₊ → ∀ b : ℕ → ℂ, (∀ m, ‖b m‖ ≤ 1) →
    ∀ T : ℝ, 1 ≤ T → T ≤ X →
      ∫ t in (1 : ℝ)..T, Set.indicator {t : ℝ | (∃ w : ℕ, (w : ℝ) ≤ H' * log ⌊exp ((J : ℝ) ^ (4 * J + 2) * L ^ (2 * J))⌋₊ ∧
          exp (-(w / (5 * H'))) < ‖∑ p ∈ (Finset.Icc ⌊exp ((J : ℝ) ^ (4 * J) * L ^ (2 * J - 1))⌋₊
            ⌊exp ((J : ℝ) ^ (4 * J + 2) * L ^ (2 * J))⌋₊).filter
              (fun p : ℕ => p.Prime ∧ exp (w / H') ≤ p ∧ (p : ℝ) < exp ((w + 1) / H')),
            f p * (p : ℂ) ^ (-(1 + t * Complex.I))‖) ∧
          ‖∑ p ∈ (Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ exp (v / H) ≤ p ∧
              (p : ℝ) < exp ((v + 1) / H)), f p * (p : ℂ) ^ (-(1 + t * Complex.I))‖ < log X ^ (-100 : ℝ)}
        (fun t : ℝ =>
          ‖(∑ p ∈ (Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ exp (v / H) ≤ p ∧
              (p : ℝ) < exp ((v + 1) / H)), f p * (p : ℂ) ^ (-(1 + t * Complex.I))) *
            ∑ m ∈ Finset.Icc ⌈X * exp (-(v / H))⌉₊ ⌊4 * X * exp (-(v / H))⌋₊,
              b m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t ≤ ε / (H * log Q) ^ 2

/-- Large values of the prime polynomial (Lemmas 8 and 11 of Matomäki–Radziwiłł, Brun–Titchmarsh,
and Halász's bound for `R_v` from the prime-sum condition), given Lemma 11. -/
def H4 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T → ∀ P : ℕ, 2 ≤ P → ∀ c : ℕ → ℂ, ∀ Ts : Finset ℝ,
    (∀ t ∈ Ts, |t| ≤ T) → (∀ t ∈ Ts, ∀ r ∈ Ts, t ≠ r → 1 ≤ |t - r|) →
    ∑ t ∈ Ts, ‖∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, c p * (p : ℂ) ^ (-(t * Complex.I))‖ ^ 2 ≤
      C * (P + Ts.card * P * exp (-(log P / log T ^ ((17 : ℝ) / 20))) * log T ^ 2) *
        ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, ‖c p‖ ^ 2 / log P) →
  ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n, Nat.Coprime m n → f (m * n) = f m * f n) → (∀ n, ‖f n‖ ≤ 1) →
  (∃ K : ℝ, ∀ u y z : ℝ, exp (log (|u| + 3) ^ ((17 : ℝ) / 20)) ≤ y → y ≤ z →
    (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, f p * (p : ℂ) ^ (-(1 + u * Complex.I))).re ≤ K) →
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ᶠ Y : ℕ in atTop,
    let I : List (ℕ × ℕ) := ((List.range' 1 Y).map fun j : ℕ =>
      (⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊, ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊)).filter
        (fun pr => 2 * log pr.2 ^ 2 ≤ log Y)
    ∀ X : ℕ, sqrt Y ≤ X → X ≤ Y →
    let P := exp (log X ^ ((47 : ℝ) / 48))
    let Q := exp (log X / log (log X))
    let H := log X ^ ((1 : ℝ) / 48)
    let q : ℕ → ℝ → ℂ := fun v t => ∑ p ∈ (Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧
      exp (v / H) ≤ p ∧ (p : ℝ) < exp ((v + 1) / H)), f p * (p : ℂ) ^ (-(1 + t * Complex.I))
    ∀ v : ℕ, ⌊H * log P⌋₊ ≤ v → v ≤ ⌊H * log Q⌋₊ → ∀ T : ℝ, 1 ≤ T → T ≤ X →
      ∫ t in (1 : ℝ)..T, Set.indicator {t : ℝ | log X ^ (-100 : ℝ) ≤ ‖q v t‖} (fun t : ℝ =>
        ‖q v t * ∑ m ∈ Finset.Icc ⌈X * exp (-(v / H))⌉₊ ⌊4 * X * exp (-(v / H))⌋₊,
          (if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m) then f m else 0) /
            ((m.primeFactors.filter (fun r : ℕ => P ≤ r ∧ (r : ℝ) ≤ Q)).card + 1) *
              (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t ≤ ε / (H * log Q) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro hU0 hU1 hU2 hU3 hL11 f hf1 hfm hfb hNP ε hε
  obtain ⟨C0, hC0, hmvt⟩ := hU0
  obtain ⟨C1, hC1, hU1'⟩ := hU1
  obtain ⟨ε₂, hε₂def⟩ : ∃ e : ℝ, e = ε / (8 * C1 + 1) := ⟨_, rfl⟩
  have hε₂ : 0 < ε₂ := by rw [hε₂def]; positivity
  obtain ⟨La, ha⟩ := hU1' f hf1 hfm hfb (ε / 2) (by positivity)
  obtain ⟨Lb, hb⟩ := hU2 f hfb ε₂ hε₂
  obtain ⟨Lc, hc⟩ := hU3 hL11 f hf1 hfm hfb hNP ε₂ hε₂
  refine ⟨max (max La Lb) (max Lc (32 * C0 / ε + 1)), fun L hL => ?_⟩
  have hLa : La ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLb : Lb ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLc : Lc ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLd : 32 * C0 / ε + 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  filter_upwards [ha L hLa, hb L hLb, hc L hLc, eventually_ge_atTop 256] with Y ka kb kc hY
  dsimp only
  intro X hX1 hX2 T hT
  have hYr : (256 : ℝ) ≤ Y := by exact_mod_cast hY
  have hX16 : (16 : ℝ) ≤ X := by
    refine le_trans ?_ hX1
    rw [show (16 : ℝ) = Real.sqrt 256 by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hYr
  have hX1' : 1 ≤ X := by exact_mod_cast (show (1 : ℝ) ≤ X by linarith)
  by_cases hTX : T ≤ X
  · refine le_trans (ka X hX1 hX2 T hT hTX _ (E_meas _ _ _ (fun v => poly_cont _ _))) ?_
    have hlogX : 2 ≤ log (X : ℝ) := by
      have : log 16 ≤ log (X : ℝ) := Real.log_le_log (by norm_num) hX16
      have h16 : (2 : ℝ) ≤ log 16 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
        have := Real.log_two_gt_d9; push_cast; linarith
      linarith
    have hll0 : 0 < log (log (X : ℝ)) := Real.log_pos (by linarith)
    have hll : log (log (X : ℝ)) ≤ log (X : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show 0 < log (X : ℝ) by linarith); linarith
    have hlQ : log (exp (log X / log (log X))) = log X / log (log X) := Real.log_exp _
    have hH1 : 1 ≤ log (X : ℝ) ^ ((1 : ℝ) / 48) := Real.one_le_rpow (by linarith) (by norm_num)
    have hQ1 : 1 ≤ log X / log (log X) := by rw [le_div_iff₀ hll0]; linarith
    have hHl : 1 ≤ log (X : ℝ) ^ ((1 : ℝ) / 48) * log (exp (log X / log (log X))) := by
      rw [hlQ]; nlinarith
    refine le_trans (arith2 C1 ε ε₂ _ _ _ _ hC1 hHl ?_ hε₂def hε ?_) ?_
    · rw [Nat.card_Icc]
      have h0 : 0 ≤ log (X : ℝ) ^ ((1 : ℝ) / 48) * log (exp (log X / log (log X))) := by linarith
      have := Nat.floor_le h0
      have : ((⌊log (X : ℝ) ^ ((1 : ℝ) / 48) * log (exp (log X / log (log X)))⌋₊ + 1 -
          ⌊log (X : ℝ) ^ ((1 : ℝ) / 48) * log (exp (log (X : ℝ) ^ ((47 : ℝ) / 48)))⌋₊ : ℕ) : ℝ) ≤
          (⌊log (X : ℝ) ^ ((1 : ℝ) / 48) * log (exp (log X / log (log X)))⌋₊ : ℝ) + 1 := by
        have := Nat.sub_le (⌊log (X : ℝ) ^ ((1 : ℝ) / 48) * log (exp (log X / log (log X)))⌋₊ + 1)
          ⌊log (X : ℝ) ^ ((1 : ℝ) / 48) * log (exp (log (X : ℝ) ^ ((47 : ℝ) / 48)))⌋₊
        exact_mod_cast this
      linarith
    · intro v hv
      have hv1 := (Finset.mem_Icc.mp hv).1
      have hv2 := (Finset.mem_Icc.mp hv).2
      refine split3 _ (fun t => sq_nonneg _)
        ((((poly_cont _ _).mul (poly_cont _ _)).norm.pow 2)) _ _ _
        (E_meas _ _ _ (fun v => poly_cont _ _)) (poly_cont _ _).norm 1 T _ hT
        (kb X hX1 hX2 v hv1 hv2 _ ?_ T hT hTX) (kc X hX1 hX2 v hv1 hv2 T hT hTX)
      intro m
      apply bnd
      beta_reduce
      split_ifs
      · exact hfb m
      · simp
    · have hX0 : (0 : ℝ) ≤ X := by linarith
      have : (0 : ℝ) ≤ T * exp (L ^ 2) / X := by
        have : (0 : ℝ) ≤ T := by linarith
        positivity
      nlinarith
  · push Not at hTX
    refine le_trans (ind_le_int _ _ (E_meas _ _ _ (fun v => poly_cont _ _)) (fun t => sq_nonneg _)
      ((poly_cont _ _).norm.pow 2) 1 T hT) (le_trans (mvt_bound C0 hC0 hmvt _ ?_ X hX1' T hT) ?_)
    · intro m
      beta_reduce
      split_ifs
      · exact hfb m
      · simp
    · have hX0 : (0 : ℝ) < X := by linarith
      have hTX' : 1 ≤ T / X := by rw [le_div_iff₀ hX0]; linarith
      have hL1 : 1 ≤ L := by
        have : 0 ≤ 32 * C0 / ε := by positivity
        linarith
      have he : 32 * C0 / ε ≤ exp (L ^ 2) := by
        have h1 := Real.add_one_le_exp (L ^ 2)
        nlinarith
      have h2 : 32 * C0 ≤ ε * exp (L ^ 2) := by
        rw [div_le_iff₀ hε] at he; linarith
      have h3 : T * exp (L ^ 2) / X = T / X * exp (L ^ 2) := by ring
      rw [h3]
      nlinarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
