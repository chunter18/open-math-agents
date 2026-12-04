import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point.R2.H2.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point.R2.H2
-- Credit: @chunter18

/-!
# Short progression means of λ from averaged two-point Chowla, by Cauchy–Schwarz

The step asks: for fixed `a` and `q ≥ 1` and every `ε > 0` there is a block length `K ≥ 1` with
`∑_{i<N} |T_i| ≤ ε N` for all large `N`, where `T_i = (1/K) ∑_{j<K} λ(i + 1 + a + j q)`.

* `H1` is the catalogue's averaged two-point Chowla theorem in iterated form
  (`chowla_liouville_conjecture.variants.averaged_two_point`, Matomäki–Radziwiłł–Tao 2015):
  `(1/H) ∑_{h ≤ H} |(1/N) ∑_{n ≤ N} λ(n) λ(n + h)| < ε` for all large `H`, then all large `N`.
* `H2` is an elementary inequality, valid for every sequence `x` with `|x n| ≤ 1`:
  `(∑_{i<N} |T_i|)² ≤ N (N/K + (2/K) ∑_{h ∈ [1, Kq]} |C(h)| + 4(a + Kq))`,
  where `C(h) = ∑_{n ≤ N} x(n) x(n + h)`. It is Cauchy–Schwarz,
  `(∑ |T_i|)² ≤ N ∑ T_i²`, followed by expanding `(∑_j y_j)² = ∑_j y_j² + 2 ∑_j ∑_{j'<j} y_j y_{j'}`:
  the diagonal contributes at most `K N`; the pair `j' < j` is the correlation at shift
  `(j - j') q` started at `a + j' q`, which differs from `C((j - j') q)` by at most `2(a + Kq)`
  boundary terms; and `j' ↦ (j - j') q` is injective into `[1, Kq]`.

`main` takes `H = K q` in `H1` with `ε' = ε²/(8q)` and `K > 4/ε²` (and `K q` beyond the threshold
of `H1`); then, for `N ≥ 16(a + Kq)/ε²`, each of the three terms of `H2` is at most `ε² N² / 4`,
so `(∑ |T_i|)² ≤ ε² N²`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1

open Filter Topology Finset ArithmeticFunction

/-- Averaged two-point Chowla, iterated form (Matomäki, Radziwiłł and Tao, An averaged form of
Chowla's conjecture, Algebra Number Theory 9 (2015)); the catalogue statement
`chowla_liouville_conjecture.variants.averaged_two_point`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ H : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
      (∑ h ∈ Finset.Icc 1 H,
        |∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + h) : ℝ)| /
            (N : ℝ)) / (H : ℝ) < ε

/-- Cauchy–Schwarz bound for short progression means of a sequence bounded by 1 in terms of its
two-point correlations at shifts `h ≤ K q` (elementary). -/
def H2 : Prop :=
  ∀ x : ℕ → ℝ, (∀ n, |x n| ≤ 1) → ∀ a q K N : ℕ, 0 < q → 0 < K →
    (∑ i ∈ range N, |(∑ j ∈ range K, x (i + 1 + (a + j * q))) / K|) ^ 2 ≤
      N * (N / K + 2 / K * ∑ h ∈ Icc 1 (K * q), |∑ n ∈ Icc 1 N, x n * x (n + h)| +
        4 * (a + K * q))

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2.H2 := by
  intro h1 h2 a q hq ε hε
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set δ : ℝ := ε ^ 2 / (8 * q) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp (h1 δ hδ0)
  set K : ℕ := max (max H₀ 1) (⌈4 / ε ^ 2⌉₊ + 1) with hK
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKpos : 0 < K := hK1
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hKε : 4 / ε ^ 2 < K := by
    have : ⌈4 / ε ^ 2⌉₊ + 1 ≤ K := le_max_right _ _
    calc 4 / ε ^ 2 ≤ ⌈4 / ε ^ 2⌉₊ := Nat.le_ceil _
      _ < ⌈4 / ε ^ 2⌉₊ + 1 := by linarith
      _ ≤ K := by exact_mod_cast this
  have hHK : H₀ ≤ K * q :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_mul_of_pos_right K hq)
  refine ⟨K, hKpos, ?_⟩
  set B : ℝ := (a : ℝ) + K * q with hB
  filter_upwards [hH₀ (K * q) hHK, eventually_gt_atTop 0,
    eventually_ge_atTop ⌈16 * B / ε ^ 2⌉₊] with N hN hN0 hNB
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNB' : 16 * B / ε ^ 2 ≤ N := (Nat.ceil_le.mp hNB)
  set A : ℝ := ∑ h ∈ Icc 1 (K * q),
    |∑ n ∈ Icc 1 N, (liouville n : ℝ) * (liouville (n + h) : ℝ)| with hA
  have hbound := h2 (fun n => (liouville n : ℝ))
    (fun n => by
      by_cases hn : n = 0
      · simp [hn]
      · simp [liouville_apply hn, abs_pow]) a q K N hq hKpos
  -- the averaged two-point input at H = K q
  have hAq : A < δ * (K * q) * N := by
    have hKq : (0 : ℝ) < ((K * q : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hKq, ← sum_div, div_lt_iff₀ hNr] at hN
    have : (A : ℝ) = ∑ h ∈ Icc 1 (K * q),
        |∑ n ∈ Icc 1 N, ((liouville n * liouville (n + h) : ℤ) : ℝ)| := by
      simp only [hA, Int.cast_mul]
    rw [this]
    push_cast at hN ⊢
    linarith
  set S : ℝ := ∑ i ∈ range N,
    |(∑ j ∈ range K, (liouville (i + 1 + (a + j * q)) : ℝ)) / K| with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  -- three terms, each at most ε² N² / 4
  have t1 : (N : ℝ) / K ≤ ε ^ 2 / 4 * N := by
    rw [div_le_iff₀ hKr]
    have : 4 < K * ε ^ 2 := by rwa [div_lt_iff₀ (by positivity)] at hKε
    nlinarith
  have t2 : 2 / K * A ≤ ε ^ 2 / 4 * N := by
    have : 2 / K * A ≤ 2 / K * (δ * (K * q) * N) :=
      mul_le_mul_of_nonneg_left hAq.le (by positivity)
    have e : 2 / K * (δ * (K * q) * N) = ε ^ 2 / 4 * N := by
      rw [hδ]; field_simp; ring
    linarith
  have t3 : 4 * B ≤ ε ^ 2 / 4 * N := by
    rw [div_le_iff₀ (by positivity)] at hNB'
    nlinarith
  have hsq : S ^ 2 ≤ (ε * N) ^ 2 := by
    calc S ^ 2 ≤ N * (N / K + 2 / K * A + 4 * B) := hbound
      _ ≤ N * (ε ^ 2 / 4 * N + ε ^ 2 / 4 * N + ε ^ 2 / 4 * N) := by gcongr
      _ ≤ (ε * N) ^ 2 := by nlinarith
  exact (pow_le_pow_iff_left₀ hS0 (by positivity) two_ne_zero).mp hsq

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1
