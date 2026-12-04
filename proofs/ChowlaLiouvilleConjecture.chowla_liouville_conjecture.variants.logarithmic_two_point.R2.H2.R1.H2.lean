import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1
import Mathlib

-- Credit: @chunter18

/-!
# Cauchy–Schwarz bound for short progression means of a bounded sequence

For `|x n| ≤ 1`, `T_i = (1/K) ∑_{j<K} x(i + 1 + a + j q)` and `C(h) = ∑_{n ≤ N} x(n) x(n + h)`:
`(∑_{i<N} |T_i|)² ≤ N (N/K + (2/K) ∑_{h ∈ [1, Kq]} |C(h)| + 4(a + Kq))`.

Cauchy–Schwarz gives `(∑ |T_i|)² ≤ N ∑ T_i²`. Expanding `(∑_j y_j)² = ∑_j (y_j² + 2 y_j ∑_{j'<j} y_{j'})`,
the diagonal is at most `N` for each `j`; for `j' < j` the sum over `i` is the correlation at shift
`(j - j') q` started at `a + j' q`, within `2(a + Kq)` of `C((j - j') q)` (shifting the start by one
changes the sum by two terms of size at most 1); and `j' ↦ (j - j') q` is injective from `[0, j)`
into `[1, Kq]`.
-/

namespace OMA.ChowlaProgressionCS

open Finset

lemma sq_sum_range_eq (y : ℕ → ℝ) (K : ℕ) :
    (∑ j ∈ range K, y j) ^ 2 =
      ∑ j ∈ range K, (y j ^ 2 + 2 * y j * ∑ j' ∈ range j, y j') := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ, sum_range_succ, ← ih]; ring

lemma shift_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (N s : ℕ) :
    |∑ i ∈ range N, f (i + 1 + s) - ∑ n ∈ Icc 1 N, f n| ≤ 2 * s := by
  induction s with
  | zero =>
    have : (∑ i ∈ range N, f (i + 1)) = ∑ n ∈ Icc 1 N, f n := by
      rw [range_eq_Ico, sum_Ico_add' f 0 N (c := 1)]
      simp [Ico_add_one_right_eq_Icc]
    simp [this]
  | succ s ih =>
    have key : (∑ i ∈ range N, f (i + 1 + (s + 1))) =
        (∑ i ∈ range N, f (i + 1 + s)) + f (N + 1 + s) - f (0 + 1 + s) := by
      have h1 := sum_range_succ (fun i => f (i + 1 + s)) N
      have h2 := sum_range_succ' (fun i => f (i + 1 + s)) N
      have h3 : (∑ i ∈ range N, f (i + 1 + (s + 1))) = ∑ i ∈ range N, f (i + 1 + 1 + s) :=
        sum_congr rfl fun i _ => by congr 1; omega
      rw [h3]
      linarith
    rw [key]
    have a1 := hf (N + 1 + s)
    have a2 := hf (0 + 1 + s)
    rw [abs_le] at a1 a2 ih ⊢
    push_cast
    constructor <;> linarith [ih.1, ih.2, a1.1, a1.2, a2.1, a2.2]

lemma shifts_le (C : ℕ → ℝ) (q K j : ℕ) (hq : 0 < q) (hj : j ≤ K) :
    ∑ j' ∈ range j, |C ((j - j') * q)| ≤ ∑ h ∈ Icc 1 (K * q), |C h| := by
  have hinj : Set.InjOn (fun j' => (j - j') * q) (range j : Set ℕ) := by
    intro j₁ h₁ j₂ h₂ he
    simp only [coe_range, Set.mem_Iio] at h₁ h₂
    have := Nat.eq_of_mul_eq_mul_right hq he
    omega
  rw [← sum_image (f := fun h => |C h|) hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro h hh
    simp only [mem_image, mem_range] at hh
    obtain ⟨j', hj', rfl⟩ := hh
    simp only [mem_Icc]
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · exact Nat.mul_le_mul_right _ (by omega)
  · intro _ _ _; exact abs_nonneg _

theorem h2_holds :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1.H2 := by
  intro x hx a q K N hq hK
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set y : ℕ → ℕ → ℝ := fun i j => x (i + 1 + (a + j * q)) with hy
  set C : ℕ → ℝ := fun h => ∑ n ∈ Icc 1 N, x n * x (n + h) with hC
  set A : ℝ := ∑ h ∈ Icc 1 (K * q), |C h| with hA
  set B : ℝ := (a : ℝ) + K * q with hB
  have hB0 : 0 ≤ B := by positivity
  -- Cauchy–Schwarz
  have cs := sq_sum_le_card_mul_sum_sq (s := range N)
    (f := fun i => |(∑ j ∈ range K, y i j) / K|)
  simp only [card_range, sq_abs] at cs
  -- the off-diagonal correlations
  have off : ∀ j ∈ range K, ∀ j' ∈ range j,
      ∑ i ∈ range N, y i j * y i j' ≤ |C ((j - j') * q)| + 2 * B := by
    intro j hj j' hj'
    rw [mem_range] at hj hj'
    have hjq : j * q = j' * q + (j - j') * q := by rw [← add_mul]; congr 1; omega
    have hrw : (∑ i ∈ range N, y i j * y i j') =
        ∑ i ∈ range N, (fun n => x n * x (n + (j - j') * q)) (i + 1 + (a + j' * q)) := by
      apply sum_congr rfl
      intro i _
      simp only [hy]
      rw [mul_comm, hjq]
      congr 2
      ring
    rw [hrw]
    have hs := shift_le (fun n => x n * x (n + (j - j') * q))
      (fun n => by
        rw [abs_mul]
        exact mul_le_one₀ (hx _) (abs_nonneg _) (hx _)) N (a + j' * q)
    have hsB : (2 * ((a + j' * q : ℕ) : ℝ)) ≤ 2 * B := by
      have : j' * q ≤ K * q := Nat.mul_le_mul_right _ (by omega)
      have : ((j' * q : ℕ) : ℝ) ≤ ((K * q : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢
      rw [hB]; linarith
    have := (abs_le.mp hs).2
    have hCabs := le_abs_self (C ((j - j') * q))
    simp only [hC] at hCabs ⊢
    linarith
  -- the diagonal
  have diag : ∀ j ∈ range K, ∑ i ∈ range N, y i j ^ 2 ≤ N := by
    intro j _
    calc ∑ i ∈ range N, y i j ^ 2 ≤ ∑ _i ∈ range N, (1 : ℝ) := by
          apply sum_le_sum; intro i _
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hx _)
      _ = N := by simp
  -- the sum of squares
  have sqs : ∑ i ∈ range N, (∑ j ∈ range K, y i j) ^ 2 ≤ K * (N + 2 * A + 4 * K * B) := by
    simp_rw [sq_sum_range_eq]
    rw [sum_comm]
    calc ∑ j ∈ range K, ∑ i ∈ range N, (y i j ^ 2 + 2 * y i j * ∑ j' ∈ range j, y i j')
        = ∑ j ∈ range K, (∑ i ∈ range N, y i j ^ 2 +
            2 * ∑ j' ∈ range j, ∑ i ∈ range N, y i j * y i j') := by
          apply sum_congr rfl; intro j _
          rw [sum_add_distrib]
          congr 1
          simp_rw [mul_sum]
          rw [sum_comm]
          apply sum_congr rfl; intro j' _
          apply sum_congr rfl; intro i _
          ring
      _ ≤ ∑ j ∈ range K, ((N : ℝ) + 2 * (A + K * (2 * B))) := by
          apply sum_le_sum; intro j hj
          have h1 := diag j hj
          have h2 : ∑ j' ∈ range j, ∑ i ∈ range N, y i j * y i j' ≤
              ∑ j' ∈ range j, (|C ((j - j') * q)| + 2 * B) :=
            sum_le_sum (off j hj)
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h2
          have h3 := shifts_le C q K j hq (by rw [mem_range] at hj; omega)
          have h4 : (j : ℝ) * (2 * B) ≤ K * (2 * B) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [mem_range] at hj; exact_mod_cast hj.le
          linarith
      _ = K * (N + 2 * A + 4 * K * B) := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
  have hT : ∑ i ∈ range N, ((∑ j ∈ range K, y i j) / K) ^ 2 ≤
      N / K + 2 / K * A + 4 * B := by
    simp_rw [div_pow]
    rw [← sum_div, div_le_iff₀ (by positivity)]
    calc _ ≤ K * (N + 2 * A + 4 * K * B) := sqs
      _ = (N / K + 2 / K * A + 4 * B) * K ^ 2 := by field_simp
  calc _ ≤ (N : ℝ) * ∑ i ∈ range N, ((∑ j ∈ range K, y i j) / K) ^ 2 := cs
    _ ≤ N * (N / K + 2 / K * A + 4 * B) := by gcongr
    _ = _ := by simp only [hA, hB, hC]

end OMA.ChowlaProgressionCS

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1.H2 :=
  OMA.ChowlaProgressionCS.h2_holds
