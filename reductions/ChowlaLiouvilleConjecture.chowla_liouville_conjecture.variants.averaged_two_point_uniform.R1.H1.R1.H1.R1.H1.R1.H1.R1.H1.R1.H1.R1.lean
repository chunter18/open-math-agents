import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @chunter18

/-!
# Matomäki–Radziwiłł on sieved sets from Lemma 14, Proposition 1 and the sieve

The step asks for a list `I` of prime intervals such that the short sums of `a = 1_S λχ` are
small in mean square. Here `S` is the set of integers with a prime factor in every interval of `I`.

* `H1` is Matomäki–Radziwiłł's Lemma 14, a Parseval bound comparing short and long averages of a
  bounded sequence through the Dirichlet polynomial `A(s) = ∑_{X ≤ m ≤ 4X} a_m m^{-s}`.
* `H2` is Matomäki–Radziwiłł's Proposition 1 for `λχ` on the sieved set:
  `∫_{T₀}^{T} |A(1 ± it)|² ≤ ε (T h / X + 1)` for `√Y ≤ X ≤ Y`.
* `H3`: averages of `λχ` over windows of length at least `δ X` near `X` tend to zero.
* `H4`: the fundamental lemma of the sieve (upper bound), the same statement as the parent's `H2`.

`main`:
1. Long windows (`h > δ' Y`): `H3` at scale `Y`. The unsieved part is bounded in mean square by
   `h² · #{n ≤ 2Y : n ∉ S}`, and that count by `H4`.
2. Short windows: the starts `y < Y` are split into `y < 2^{j₁}`, bounded trivially, and dyadic
   blocks `[X, 2X)` with `X ≥ max(√Y, h/δ)`. On each block, `H1` with `h₂ = ⌈δX⌉` and `H2`
   compare the short average with the long one. `H3` bounds the long average of `λχ`, and the
   unsieved part is again bounded in mean square through `H4` at `3X`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset Filter
open scoped Topology

private lemma card_not_all_le (I : List (ℕ × ℕ)) (Q : ℕ × ℕ → ℕ → Prop) [∀ pr n, Decidable (Q pr n)]
    (s : Finset ℕ) :
    ((s.filter fun n => ¬ ∀ pr ∈ I, Q pr n).card : ℝ) ≤
      (I.map fun pr => ((s.filter fun n => ¬ Q pr n).card : ℝ)).sum := by
  induction I with
  | nil => simp
  | cons pr I ih =>
    simp only [List.map_cons, List.sum_cons]
    have hsub : (s.filter fun n => ¬ ∀ pr' ∈ pr :: I, Q pr' n) ⊆
        (s.filter fun n => ¬ Q pr n) ∪ (s.filter fun n => ¬ ∀ pr' ∈ I, Q pr' n) := by
      intro n hn
      simp only [Finset.mem_filter, List.mem_cons, forall_eq_or_imp, not_and_or] at hn
      rcases hn with ⟨hs, h | h⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hs, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hs, h⟩)
    calc ((s.filter fun n => ¬ ∀ pr' ∈ pr :: I, Q pr' n).card : ℝ)
        ≤ (((s.filter fun n => ¬ Q pr n) ∪ (s.filter fun n => ¬ ∀ pr' ∈ I, Q pr' n)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((s.filter fun n => ¬ Q pr n).card : ℝ) + ((s.filter fun n => ¬ ∀ pr' ∈ I, Q pr' n).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ _ := by linarith [ih]

private lemma liouChi_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖(ArithmeticFunction.liouville n : ℂ) * χ n‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖(ArithmeticFunction.liouville n : ℂ)‖ ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    · simp [ArithmeticFunction.liouville_apply hn]
  calc _ ≤ 1 * 1 := mul_le_mul h1 (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma sq_norm_sub_le (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_sub_le u v
  have h0 : 0 ≤ ‖u - v‖ := norm_nonneg _
  nlinarith [norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]

private lemma window_norm_le (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) (x H : ℕ) :
    ‖∑ r ∈ range H, b (x + r)‖ ≤ H := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r ∈ range H, ‖b (x + r)‖ ≤ ∑ _r ∈ range H, (1 : ℝ) := sum_le_sum fun r _ => hb _
    _ = H := by simp

private lemma window_cs (g : ℕ → ℂ) (S : Finset ℕ) (H : ℕ) :
    ∑ x ∈ S, ‖∑ r ∈ range H, g (x + r)‖ ^ 2 ≤ H * ∑ r ∈ range H, ∑ x ∈ S, ‖g (x + r)‖ ^ 2 := by
  have hx : ∀ x ∈ S, ‖∑ r ∈ range H, g (x + r)‖ ^ 2 ≤ H * ∑ r ∈ range H, ‖g (x + r)‖ ^ 2 := by
    intro x _
    have h1 := norm_sum_le (range H) (fun r => g (x + r))
    have h2 := sq_sum_le_card_mul_sum_sq (s := range H) (f := fun r => ‖g (x + r)‖)
    simp only [card_range] at h2
    calc _ ≤ (∑ r ∈ range H, ‖g (x + r)‖) ^ 2 := by gcongr
      _ ≤ _ := h2
  calc _ ≤ ∑ x ∈ S, H * ∑ r ∈ range H, ‖g (x + r)‖ ^ 2 := sum_le_sum hx
    _ = _ := by rw [← mul_sum, sum_comm]

private lemma shift_count (g : ℕ → ℂ) (U : ℕ → Prop) [DecidablePred U]
    (hg : ∀ n, ‖g n‖ ≤ if U n then 1 else 0) (S W : Finset ℕ) (r : ℕ)
    (hSW : ∀ x ∈ S, x + r ∈ W) :
    ∑ x ∈ S, ‖g (x + r)‖ ^ 2 ≤ ((W.filter U).card : ℝ) := by
  have h1 : ∀ x ∈ S, ‖g (x + r)‖ ^ 2 ≤ if U (x + r) then (1 : ℝ) else 0 := by
    intro x _
    have := hg (x + r)
    split_ifs at this ⊢ with h
    · have h0 := norm_nonneg (g (x + r)); nlinarith
    · have : ‖g (x + r)‖ = 0 := le_antisymm this (norm_nonneg _)
      rw [this]; norm_num
  calc _ ≤ ∑ x ∈ S, (if U (x + r) then (1 : ℝ) else 0) := sum_le_sum h1
    _ = ((S.filter fun x => U (x + r)).card : ℝ) := by rw [sum_boole]
    _ ≤ ((W.filter U).card : ℝ) := by
        have : (S.filter fun x => U (x + r)).card ≤ (W.filter U).card := by
          apply card_le_card_of_injOn (fun x => x + r)
          · intro x hx
            simp only [coe_filter, Set.mem_setOf_eq, mem_filter] at hx ⊢
            exact ⟨hSW x hx.1, hx.2⟩
          · intro x _ y _ h; simpa using h
        exact_mod_cast this

private lemma growth (c : ℝ) (hc : 0 < c) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ N : ℕ in atTop, Real.log N * ((k * N : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ c * N := by
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).bound
    (show (0:ℝ) < c / k by positivity)
  have hb' := tendsto_natCast_atTop_atTop.eventually hb
  filter_upwards [hb', eventually_ge_atTop 1] with N hN hN1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0,
    abs_of_nonneg (by positivity)] at hN
  have h2 : ((k * N : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ k * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [show ((k * N : ℕ) : ℝ) = k * N by push_cast; ring, Real.mul_rpow (by positivity) hNr.le]
    have : (k : ℝ) ^ ((3 : ℝ) / 4) ≤ k := by
      calc (k : ℝ) ^ ((3 : ℝ) / 4) ≤ (k : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hkr (by norm_num)
        _ = k := Real.rpow_one _
    gcongr
  have hsplit : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) = N := by
    rw [← Real.rpow_add hNr]; norm_num
  calc Real.log N * ((k * N : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
      ≤ Real.log N * (k * (N : ℝ) ^ ((3 : ℝ) / 4)) := mul_le_mul_of_nonneg_left h2 hlog0
    _ ≤ (c / k * (N : ℝ) ^ ((1 : ℝ) / 4)) * (k * (N : ℝ) ^ ((3 : ℝ) / 4)) := by gcongr
    _ = c * ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4)) := by field_simp
    _ = c * N := by rw [hsplit]

private lemma dyadic_tel (F : ℕ → ℝ) (j₁ : ℕ) : ∀ m : ℕ,
    ∑ y ∈ range (2 ^ (j₁ + m)), F y = ∑ y ∈ range (2 ^ j₁), F y +
      ∑ j ∈ Ico j₁ (j₁ + m), ∑ x ∈ Ico (2 ^ j) (2 ^ (j + 1)), F x := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega), ← add_assoc, ← ih,
      sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (by omega))]

private lemma dyadic (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n) (j₁ J Y : ℕ) (hY : Y ≤ 2 ^ (J + 1)) :
    ∑ y ∈ range Y, F y ≤ ∑ y ∈ range (2 ^ j₁), F y +
      ∑ j ∈ Ico j₁ (J + 1), ∑ x ∈ Ico (2 ^ j) (2 ^ (j + 1)), F x := by
  rcases le_total (J + 1) j₁ with h | h
  · rw [Ico_eq_empty (by omega), sum_empty, add_zero]
    apply sum_le_sum_of_subset_of_nonneg
    · intro y hy
      simp only [mem_range] at hy ⊢
      exact lt_of_lt_of_le hy (hY.trans (Nat.pow_le_pow_right (by norm_num) h))
    · intros; exact hF _
  · obtain ⟨m, hm⟩ : ∃ m, J + 1 = j₁ + m := ⟨J + 1 - j₁, by omega⟩
    rw [hm, ← dyadic_tel F j₁ m]
    rw [hm] at hY
    apply sum_le_sum_of_subset_of_nonneg
    · intro y hy; simp only [mem_range] at hy ⊢; omega
    · intros; exact hF _

private lemma integrand_cont (a : ℕ → ℂ) (X : ℕ) (hX : 1 ≤ X) :
    Continuous (fun t : ℝ =>
      ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 +
      ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 - t * Complex.I))‖ ^ 2) := by
  have hc : ∀ m ∈ Finset.Icc X (4 * X), ∀ σ : ℂ → ℂ, Continuous σ →
      Continuous (fun t : ℝ => a m * (m : ℂ) ^ σ (t : ℂ)) := by
    intro m hm σ hσ
    have hm0 : (m : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (show m ≠ 0 by omega)
    exact continuous_const.mul (Continuous.const_cpow (hσ.comp Complex.continuous_ofReal) (Or.inl hm0))
  apply Continuous.add
  · apply Continuous.pow; apply Continuous.norm
    apply continuous_finsetSum; intro m hm
    exact hc m hm (fun z => -(1 + z * Complex.I)) (by fun_prop)
  · apply Continuous.pow; apply Continuous.norm
    apply continuous_finsetSum; intro m hm
    exact hc m hm (fun z => -(1 - z * Complex.I)) (by fun_prop)


private lemma sq_norm_add_le2 (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_add_le u v
  have h0 : 0 ≤ ‖u + v‖ := norm_nonneg _
  nlinarith [norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]

private lemma geom_two_le (b : ℕ) : ∑ j ∈ range b, (2 : ℝ) ^ j ≤ 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [sum_range_succ, pow_succ]; linarith

private lemma uns_count (Y₀ : ℕ)
    (hSV : ∀ Y : ℕ, Y₀ ≤ Y → ∀ P Q : ℕ, 2 ≤ P → P ≤ Q → Real.log Q ^ 2 ≤ Real.log Y →
      (((Finset.Icc 1 Y).filter (fun n => ∀ p ∈ Finset.Icc P Q, p.Prime → ¬ p ∣ n)).card : ℝ) ≤
        2 * Y * ∏ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 - 1 / (p : ℝ)) + (Y : ℝ) ^ ((3 : ℝ) / 4))
    (I : List (ℕ × ℕ)) (N : ℕ) (hN : Y₀ ≤ N)
    (hI : ∀ pr ∈ I, 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 ∧ Real.log pr.2 ^ 2 ≤ Real.log N) :
    (((Finset.Icc 1 N).filter
        (fun n => ¬ ∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n)).card : ℝ) ≤
      2 * N * (I.map (fun pr => ∏ p ∈ (Finset.Icc pr.1 pr.2).filter Nat.Prime,
        (1 - 1 / (p : ℝ)))).sum + I.length * (N : ℝ) ^ ((3 : ℝ) / 4) := by
  have hu := card_not_all_le I (fun pr n => ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n)
    (Finset.Icc 1 N)
  have hterm : ∀ pr ∈ I, (((Finset.Icc 1 N).filter fun n =>
      ¬ ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n).card : ℝ) ≤
      2 * N * (∏ p ∈ (Finset.Icc pr.1 pr.2).filter Nat.Prime, (1 - 1 / (p : ℝ))) +
        (N : ℝ) ^ ((3 : ℝ) / 4) := by
    intro pr hpr
    obtain ⟨h2, hPQ, hlog⟩ := hI pr hpr
    have := hSV N hN pr.1 pr.2 h2 hPQ hlog
    refine le_trans (le_of_eq ?_) this
    congr 2
    ext n; simp only [Finset.mem_filter, not_exists, not_and]
  refine hu.trans (le_trans (List.sum_le_sum (fun pr hpr => hterm pr hpr)) (le_of_eq ?_))
  rw [List.sum_map_add, List.sum_map_mul_left]
  simp [List.map_const', List.sum_replicate, nsmul_eq_mul]

/-- (Lemma 14 of Matomäki–Radziwiłł) Short averages are close to long averages in mean square,
controlled by the Dirichlet polynomial `∑_{X ≤ m ≤ 4X} a_m m^{-s}` on the line `Re s = 1`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ → ℂ, (∀ m, ‖a m‖ ≤ 1) → ∀ X h₁ h₂ : ℕ, 2 ≤ X → 1 ≤ h₁ → h₁ ≤ h₂ →
    h₂ ≤ X → ∀ T₀ : ℝ, 1 ≤ T₀ → T₀ ≤ (X : ℝ) / h₁ → ∀ B : ℝ,
      (∀ T : ℝ, (X : ℝ) / h₁ ≤ T → (X : ℝ) / (h₁ * T) * ∫ t in T..(2 * T),
          (‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 +
           ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 - t * Complex.I))‖ ^ 2) ≤ B) →
      (1 / (X : ℝ)) * ∑ x ∈ Finset.Ico X (2 * X),
          ‖(1 / (h₁ : ℂ)) * ∑ r ∈ range h₁, a (x + r) -
            (1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, a (x + r)‖ ^ 2 ≤
        C * (T₀ ^ 3 * h₂ / X + 1 / h₁ + (∫ t in T₀..((X : ℝ) / h₁),
          (‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 +
           ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 - t * Complex.I))‖ ^ 2)) + B)

/-- (Proposition 1 of Matomäki–Radziwiłł for `λχ`) On the sieved set of integers with a prime
factor in every interval of `I`, the mean square of the Dirichlet polynomial over `[T₀, T]` is
small. -/
def H2 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ χ : DirichletCharacter ℂ q, ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∃ h₀ : ℕ,
    ∀ᶠ Y : ℕ in atTop, ∀ h : ℕ, h₀ ≤ h → h ≤ Y → ∃ I : List (ℕ × ℕ),
      (∀ pr ∈ I, 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 ∧ 2 * Real.log pr.2 ^ 2 ≤ Real.log Y) ∧
      (I.length : ℝ) ≤ Real.log Y ∧
      (I.map (fun pr => ∏ p ∈ (Finset.Icc pr.1 pr.2).filter Nat.Prime, (1 - 1 / (p : ℝ)))).sum ≤ ε ∧
      ∀ X : ℕ, Real.sqrt Y ≤ X → X ≤ Y → ∀ T : ℝ, T₀ ≤ T →
        ∫ t in T₀..T,
          (‖∑ m ∈ Finset.Icc X (4 * X),
              (if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m) then
                (ArithmeticFunction.liouville m : ℂ) * χ (m : ZMod q) else 0) *
              (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 +
           ‖∑ m ∈ Finset.Icc X (4 * X),
              (if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m) then
                (ArithmeticFunction.liouville m : ℂ) * χ (m : ZMod q) else 0) *
              (m : ℂ) ^ (-(1 - t * Complex.I))‖ ^ 2) ≤ ε * (T * h / X + 1)

/-- Averages of `λχ` over windows of length at least `δ X` starting below `4X` tend to zero. -/
def H3 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ χ : DirichletCharacter ℂ q, ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ x : ℕ, x ≤ 4 * X → ∀ H : ℕ, δ * X ≤ H →
      ‖∑ r ∈ range H, (ArithmeticFunction.liouville (x + r) : ℂ) * χ ((x + r : ℕ) : ZMod q)‖ ≤ ε * H

/-- Fundamental lemma of the sieve (upper bound), for one interval of primes. -/
def H4 : Prop :=
  ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y → ∀ P Q : ℕ, 2 ≤ P → P ≤ Q → Real.log Q ^ 2 ≤ Real.log Y →
    (((Finset.Icc 1 Y).filter (fun n => ∀ p ∈ Finset.Icc P Q, p.Prime → ¬ p ∣ n)).card : ℝ) ≤
      2 * Y * ∏ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 - 1 / (p : ℝ)) + (Y : ℝ) ^ ((3 : ℝ) / 4)


set_option maxHeartbeats 16000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hL14 hP1 hLA hSV q hq χ ε hε
  obtain ⟨C, hC, hL⟩ := hL14
  obtain ⟨Y₀, hY₀⟩ := hSV
  set ε₁ : ℝ := min (ε / (32 * C + 67)) (1 / 2) with hε₁def
  have hε₁0 : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁h : ε₁ ≤ 1 / 2 := min_le_right _ _
  have hε₁ε : ε₁ * (32 * C + 67) ≤ ε := by
    have := min_le_left (ε / (32 * C + 67)) (1 / 2)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hε₁le : ε₁ ≤ ε := by nlinarith
  obtain ⟨T₀, hT₀, h₀, hP⟩ := hP1 q hq χ ε₁ hε₁0
  have hT03 : 1 ≤ T₀ ^ 3 := one_le_pow₀ hT₀
  set δ : ℝ := ε₁ / T₀ ^ 3 with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef, div_le_iff₀ (by positivity)]; nlinarith
  set δ' : ℝ := δ * ε₁ with hδ'def
  have hδ'0 : 0 < δ' := by positivity
  set f : ℕ → ℂ := fun n => (ArithmeticFunction.liouville n : ℂ) * χ (n : ZMod q) with hf
  have hf1 : ∀ n, ‖f n‖ ≤ 1 := fun n => liouChi_norm_le χ n
  -- eventual facts at the block scale `X`
  have hXev : ∀ᶠ X : ℕ in atTop,
      (∀ x : ℕ, x ≤ 4 * X → ∀ H : ℕ, δ * X ≤ H → ‖∑ r ∈ range H, f (x + r)‖ ≤ ε₁ * H) ∧
      Y₀ ≤ 3 * X ∧ Real.log X * ((3 * X : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ ε₁ / 2 * X ∧
      T₀ ^ 3 ≤ ε₁ * X ∧ 2 ≤ X := by
    have hla := hLA q hq χ δ ε₁ hδ0 hε₁0
    have hT : ∀ᶠ X : ℕ in atTop, T₀ ^ 3 ≤ ε₁ * X := by
      obtain ⟨K, hK⟩ := exists_nat_gt (T₀ ^ 3 / ε₁)
      filter_upwards [eventually_ge_atTop K] with X hX
      have : T₀ ^ 3 / ε₁ ≤ X := hK.le.trans (by exact_mod_cast hX)
      rw [div_le_iff₀ hε₁0] at this; linarith
    filter_upwards [hla, eventually_ge_atTop Y₀, growth (ε₁ / 2) (by positivity) 3 (by norm_num),
      hT, eventually_ge_atTop 2] with X h1 h2 h3 h4 h5
    exact ⟨h1, by omega, h3, h4, h5⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hXev
  -- eventual facts at the scale `Y`
  have hsq : ∀ᶠ Y : ℕ in atTop, 2 * Real.sqrt Y + 2 ≤ ε₁ * Y := by
    obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε₁ + 1)
    filter_upwards [eventually_ge_atTop (K ^ 2)] with Y hY
    have hKY : (K : ℝ) ≤ Real.sqrt Y :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast hY)
    have hs0 : 0 ≤ Real.sqrt (Y : ℝ) := Real.sqrt_nonneg _
    have hs1 : 1 ≤ Real.sqrt (Y : ℝ) := by linarith [show (0 : ℝ) ≤ 4 / ε₁ by positivity]
    have h4 : 4 ≤ ε₁ * Real.sqrt Y := by
      have : 4 / ε₁ ≤ Real.sqrt Y := by linarith
      rw [div_le_iff₀ hε₁0] at this; linarith
    have hss : Real.sqrt (Y : ℝ) * Real.sqrt Y = Y := Real.mul_self_sqrt (Nat.cast_nonneg _)
    nlinarith
  have hone : ∀ᶠ Y : ℕ in atTop, (1 : ℝ) ≤ ε₁ * Y := by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε₁)
    filter_upwards [eventually_ge_atTop K] with Y hY
    have : (1 / ε₁ : ℝ) ≤ Y := (le_of_lt hK).trans (by exact_mod_cast hY)
    rw [div_le_iff₀ hε₁0] at this; linarith
  refine ⟨max h₀ ⌈1 / ε₁⌉₊, ?_⟩
  filter_upwards [hP, hLA q hq χ δ' ε₁ hδ'0 hε₁0, eventually_ge_atTop (max Y₀ (X₁ ^ 2 + 1)),
    hsq, growth ε₁ hε₁0 2 (by norm_num), hone] with Y hPY hLAY hYbig hYs hYg hY1e
  intro h hh hhY
  have hYY₀ : Y₀ ≤ Y := le_trans (le_max_left _ _) hYbig
  have hYX₁ : X₁ ^ 2 ≤ Y := by have := le_trans (le_max_right _ _) hYbig; omega
  have hY1 : 1 ≤ Y := by have := le_trans (le_max_right _ _) hYbig; omega
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
  have hh₀ : h₀ ≤ h := le_trans (le_max_left _ _) hh
  have hhe : 1 / ε₁ ≤ h :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hh)
  have hhr : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hhe
  have hh1 : 1 ≤ h := by exact_mod_cast (show (1 : ℝ) ≤ h by
    have : (2 : ℝ) ≤ 1 / ε₁ := by rw [le_div_iff₀ hε₁0]; linarith
    linarith)
  have hinvh : 1 / (h : ℝ) ≤ ε₁ := by
    rw [div_le_iff₀ hhr]; rw [div_le_iff₀ hε₁0] at hhe; linarith
  obtain ⟨I, hI1, hIlen, hIsum, hIint⟩ := hPY h hh₀ hhY
  have hIsum0 : 0 ≤ (I.map (fun pr => ∏ p ∈ (Finset.Icc pr.1 pr.2).filter Nat.Prime,
      (1 - 1 / (p : ℝ)))).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hz
    apply prod_nonneg; intro p hp
    have : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  refine ⟨I, fun pr hpr => ⟨(hI1 pr hpr).1, (hI1 pr hpr).2.1,
    by nlinarith [(hI1 pr hpr).2.2, sq_nonneg (Real.log pr.2)]⟩, hIlen, hIsum.trans hε₁le, ?_⟩
  -- notation
  set a : ℕ → ℂ := fun m => if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m) then
    f m else 0 with ha
  set g : ℕ → ℂ := fun m => if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m) then
    0 else f m with hg
  have ha1 : ∀ m, ‖a m‖ ≤ 1 := by
    intro m; simp only [ha]; split_ifs
    · exact hf1 m
    · simp
  have hafg : ∀ m, a m = f m - g m := by
    intro m; simp only [ha, hg]; split_ifs <;> simp
  have hg1 : ∀ m, ‖g m‖ ≤
      if ¬ (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m) then 1 else 0 := by
    intro m; simp only [hg]; split_ifs
    · simp
    · exact hf1 m
  have hsumafg : ∀ x H : ℕ, ∑ r ∈ range H, a (x + r) =
      ∑ r ∈ range H, f (x + r) - ∑ r ∈ range H, g (x + r) := by
    intro x H; rw [← sum_sub_distrib]; exact sum_congr rfl fun r _ => hafg _
  show ∑ y ∈ range Y, ‖∑ r ∈ range h, a (y + r)‖ ^ 2 ≤ ε * (h : ℝ) ^ 2 * Y
  -- the unsieved count up to `N`
  have hunsN : ∀ N : ℕ, Y₀ ≤ N → Real.log Y ≤ 2 * Real.log N →
      (((Finset.Icc 1 N).filter
        (fun n => ¬ ∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n)).card : ℝ) ≤
        2 * N * ε₁ + Real.log Y * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    intro N hN hlogN
    have := uns_count Y₀ hY₀ I N hN (fun pr hpr => ⟨(hI1 pr hpr).1, (hI1 pr hpr).2.1,
      by nlinarith [(hI1 pr hpr).2.2]⟩)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hp0 : (0 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    calc _ ≤ _ := this
      _ ≤ 2 * N * ε₁ + Real.log Y * (N : ℝ) ^ ((3 : ℝ) / 4) := by gcongr
  by_cases hcase : δ' * Y < h
  · ------------------------------------------------------------------ long windows
    have hfS : ∀ y ∈ range Y, ‖∑ r ∈ range h, f (y + r)‖ ≤ ε₁ * h := fun y hy =>
      hLAY y (by have := mem_range.mp hy; omega) h hcase.le
    have hU : (((range (2 * Y + 1)).filter
        (fun n => ¬ ∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n)).card : ℝ) ≤
        6 * ε₁ * Y := by
      have hsub : (range (2 * Y + 1)).filter
          (fun n => ¬ ∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n) ⊆
          insert 0 ((Finset.Icc 1 (2 * Y)).filter
            (fun n => ¬ ∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n)) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hn ⊢
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · exact Or.inl h0
        · exact Or.inr ⟨⟨h0, by omega⟩, hn.2⟩
      have h1 := (card_le_card hsub).trans (card_insert_le _ _)
      have h2 := hunsN (2 * Y) (by omega) (by
        have : Real.log Y ≤ Real.log ((2 * Y : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by push_cast; linarith)
        have : 0 ≤ Real.log ((2 * Y : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
        linarith)
      have h4 : (((range (2 * Y + 1)).filter
          (fun n => ¬ ∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n)).card : ℝ) ≤
          (((Finset.Icc 1 (2 * Y)).filter
            (fun n => ¬ ∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n)).card : ℝ) + 1 := by
        exact_mod_cast h1
      have h6 : 2 * ((2 * Y : ℕ) : ℝ) * ε₁ = 4 * ε₁ * Y := by push_cast; ring
      linarith [h2, h4, hYg, hY1e, h6]
    have hgS : ∑ y ∈ range Y, ‖∑ r ∈ range h, g (y + r)‖ ^ 2 ≤ h * (h * (6 * ε₁ * Y)) := by
      refine (window_cs g (range Y) h).trans (mul_le_mul_of_nonneg_left ?_ hhr.le)
      calc ∑ r ∈ range h, ∑ y ∈ range Y, ‖g (y + r)‖ ^ 2
          ≤ ∑ _r ∈ range h, (6 * ε₁ * Y) := by
            apply sum_le_sum; intro r hr
            refine le_trans (shift_count g _ hg1 (range Y) (range (2 * Y + 1)) r ?_) hU
            intro y hy
            have := mem_range.mp hy; have := mem_range.mp hr
            rw [mem_range]; omega
        _ = h * (6 * ε₁ * Y) := by rw [sum_const, card_range, nsmul_eq_mul]
    calc ∑ y ∈ range Y, ‖∑ r ∈ range h, a (y + r)‖ ^ 2
        ≤ ∑ y ∈ range Y, (2 * (ε₁ * h) ^ 2 + 2 * ‖∑ r ∈ range h, g (y + r)‖ ^ 2) := by
          apply sum_le_sum; intro y hy
          rw [hsumafg]
          refine (sq_norm_sub_le _ _).trans ?_
          have := hfS y hy
          have := norm_nonneg (∑ r ∈ range h, f (y + r))
          gcongr
      _ = 2 * (ε₁ * h) ^ 2 * Y + 2 * ∑ y ∈ range Y, ‖∑ r ∈ range h, g (y + r)‖ ^ 2 := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]; ring
      _ ≤ 2 * (ε₁ * h) ^ 2 * Y + 2 * (h * (h * (6 * ε₁ * Y))) := by gcongr
      _ ≤ ε * (h : ℝ) ^ 2 * Y := by
          have hY0 : (0 : ℝ) ≤ Y := by positivity
          have e : 2 * (ε₁ * h) ^ 2 * Y + 2 * (h * (h * (6 * ε₁ * Y))) =
              (2 * ε₁ + 12) * ε₁ * (h : ℝ) ^ 2 * Y := by ring
          rw [e]
          have h13 : (2 * ε₁ + 12) * ε₁ ≤ ε := by nlinarith
          have : 0 ≤ (h : ℝ) ^ 2 * Y := by positivity
          nlinarith
  · ------------------------------------------------------------------ short windows
    push Not at hcase
    have hhδY : (h : ℝ) / δ ≤ ε₁ * Y := by
      rw [div_le_iff₀ hδ0]; rw [hδ'def] at hcase; nlinarith
    set Xs : ℝ := max (Real.sqrt Y) ((h : ℝ) / δ) with hXsdef
    have hsY1 : 1 ≤ Real.sqrt (Y : ℝ) := Real.le_sqrt_of_sq_le (by simpa using hYr)
    have hXs1 : 1 ≤ Xs := le_trans hsY1 (le_max_left _ _)
    have hXsle : Xs ≤ Real.sqrt Y + ε₁ * Y := by
      apply max_le
      · linarith [show (0 : ℝ) ≤ ε₁ * Y by positivity]
      · linarith [Real.sqrt_nonneg (Y : ℝ)]
    set Ns : ℕ := ⌈Xs⌉₊ with hNsdef
    have hNs0 : Ns ≠ 0 := (Nat.ceil_pos.mpr (by linarith)).ne'
    set j₁ := Nat.log 2 Ns + 1 with hj₁def
    set J := Nat.log 2 Y with hJdef
    have hj₁lo : Xs ≤ (2 : ℝ) ^ j₁ := by
      have h1 : Ns < 2 ^ j₁ := Nat.lt_pow_succ_log_self (by norm_num) Ns
      have h2 : (Ns : ℝ) < ((2 ^ j₁ : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith [Nat.le_ceil Xs]
    have hj₁hi : (2 : ℝ) ^ j₁ ≤ 2 * Xs + 2 := by
      have h1 : 2 ^ Nat.log 2 Ns ≤ Ns := Nat.pow_log_le_self 2 hNs0
      have h2 : (Ns : ℝ) < Xs + 1 := Nat.ceil_lt_add_one (by linarith)
      have h3 : ((2 ^ Nat.log 2 Ns : ℕ) : ℝ) ≤ Ns := by exact_mod_cast h1
      push_cast at h3
      rw [hj₁def, pow_succ]
      linarith
    have hYJ : Y < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) Y
    have hJY : (2 : ℝ) ^ J ≤ Y := by
      exact_mod_cast Nat.pow_log_le_self 2 (show Y ≠ 0 by omega)
    set F : ℕ → ℝ := fun y => ‖∑ r ∈ range h, a (y + r)‖ ^ 2 with hFdef
    have hdy := dyadic F (fun _ => by positivity) j₁ J Y hYJ.le
    have htriv : ∑ y ∈ range (2 ^ j₁), F y ≤ (2 : ℝ) ^ j₁ * h ^ 2 := by
      calc ∑ y ∈ range (2 ^ j₁), F y ≤ ∑ _y ∈ range (2 ^ j₁), (h : ℝ) ^ 2 := by
            apply sum_le_sum; intro y _
            simp only [hFdef]
            exact pow_le_pow_left₀ (norm_nonneg _) (window_norm_le a ha1 y h) 2
        _ = (2 : ℝ) ^ j₁ * h ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    have hX₁s : (X₁ : ℝ) ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le (by exact_mod_cast hYX₁)
    have hT₀δ : T₀ * δ ≤ 1 := by
      rw [hδdef, mul_div_assoc', div_le_one (by positivity)]
      have h2 : 1 ≤ T₀ ^ 2 := one_le_pow₀ hT₀
      have : T₀ ≤ T₀ ^ 3 := by nlinarith
      nlinarith
    have hblock : ∀ j ∈ Ico j₁ (J + 1), ∑ x ∈ Ico (2 ^ j) (2 ^ (j + 1)), F x ≤
        (16 * C + 32) * ε₁ * h ^ 2 * (2 : ℝ) ^ j := by
      intro j hj
      have hj' := mem_Ico.mp hj
      set X : ℕ := 2 ^ j with hXdef
      have hXr : (X : ℝ) = 2 ^ j := by rw [hXdef]; push_cast; ring
      have hXs : Xs ≤ X := by
        rw [hXr]; exact hj₁lo.trans (pow_le_pow_right₀ (by norm_num) hj'.1)
      have hXsqrt : Real.sqrt Y ≤ X := (le_max_left _ _).trans hXs
      have hXhδ : (h : ℝ) / δ ≤ X := (le_max_right _ _).trans hXs
      have hXY : X ≤ Y := by
        have : (X : ℝ) ≤ Y := by
          rw [hXr]; exact (pow_le_pow_right₀ (by norm_num) (by omega)).trans hJY
        exact_mod_cast this
      have hX₁X : X₁ ≤ X := by exact_mod_cast hX₁s.trans hXsqrt
      obtain ⟨hLAX, hY₀X, hgX, hTX, hX2⟩ := hX₁ X hX₁X
      have hXpos : (0 : ℝ) < X := by positivity
      have hhδX : (h : ℝ) ≤ δ * X := by rw [div_le_iff₀ hδ0] at hXhδ; linarith
      set h₂ : ℕ := ⌈δ * X⌉₊ with hh₂def
      have hδXh₂ : δ * X ≤ h₂ := Nat.le_ceil _
      have hhh₂ : h ≤ h₂ := by exact_mod_cast hhδX.trans hδXh₂
      have hh₂X : h₂ ≤ X := Nat.ceil_le.mpr (by nlinarith)
      have hh₂lt : (h₂ : ℝ) < δ * X + 1 := Nat.ceil_lt_add_one (by positivity)
      have hh₂pos : (0 : ℝ) < h₂ := lt_of_lt_of_le hhr (by exact_mod_cast hhh₂)
      have hT₀X : T₀ ≤ (X : ℝ) / h := by
        rw [le_div_iff₀ hhr]
        calc T₀ * h ≤ T₀ * (δ * X) := mul_le_mul_of_nonneg_left hhδX (by linarith)
          _ = (T₀ * δ) * X := by ring
          _ ≤ 1 * X := mul_le_mul_of_nonneg_right hT₀δ hXpos.le
          _ = X := one_mul _
      set Ft : ℝ → ℝ := fun t =>
        ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 +
        ‖∑ m ∈ Finset.Icc X (4 * X), a m * (m : ℂ) ^ (-(1 - t * Complex.I))‖ ^ 2 with hFtdef
      have hFc : Continuous Ft := integrand_cont a X (by omega)
      have hF0 : ∀ t, 0 ≤ Ft t := fun t => by simp only [hFtdef]; positivity
      have hPX : ∀ T : ℝ, T₀ ≤ T → ∫ t in T₀..T, Ft t ≤ ε₁ * (T * h / X + 1) :=
        hIint X hXsqrt hXY
      have hB : ∀ T : ℝ, (X : ℝ) / h ≤ T → (X : ℝ) / (h * T) * ∫ t in T..(2 * T), Ft t ≤ 3 * ε₁ := by
        intro T hT
        have hXh0 : (0 : ℝ) < X / h := by positivity
        have hTpos : 0 < T := lt_of_lt_of_le hXh0 hT
        have hT₀T : T₀ ≤ T := hT₀X.trans hT
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hFc.intervalIntegrable (μ := MeasureTheory.volume) T₀ T)
          (hFc.intervalIntegrable (μ := MeasureTheory.volume) T (2 * T))
        have hnn : 0 ≤ ∫ t in T₀..T, Ft t :=
          intervalIntegral.integral_nonneg hT₀T (fun t _ => hF0 t)
        have h2T := hPX (2 * T) (by linarith)
        have hint : ∫ t in T..(2 * T), Ft t ≤ ε₁ * (2 * T * h / X + 1) := by linarith
        have hXhT : (X : ℝ) / (h * T) ≤ 1 := by
          rw [div_le_one (by positivity)]; rw [div_le_iff₀ hhr] at hT; linarith
        calc (X : ℝ) / (h * T) * ∫ t in T..(2 * T), Ft t
            ≤ (X : ℝ) / (h * T) * (ε₁ * (2 * T * h / X + 1)) :=
              mul_le_mul_of_nonneg_left hint (by positivity)
          _ = ε₁ * (2 + (X : ℝ) / (h * T)) := by field_simp
          _ ≤ 3 * ε₁ := by nlinarith
      have hLX := hL a ha1 X h h₂ hX2 hh1 hhh₂ hh₂X T₀ hT₀ hT₀X (3 * ε₁) hB
      have hmid := hPX ((X : ℝ) / h) hT₀X
      have hmid' : ε₁ * ((X : ℝ) / h * h / X + 1) = 2 * ε₁ := by field_simp; ring
      have hTh₂ : T₀ ^ 3 * h₂ / X ≤ 2 * ε₁ := by
        rw [div_le_iff₀ hXpos]
        have : T₀ ^ 3 * δ = ε₁ := by rw [hδdef]; field_simp
        have : T₀ ^ 3 * h₂ ≤ T₀ ^ 3 * (δ * X + 1) :=
          mul_le_mul_of_nonneg_left hh₂lt.le (by positivity)
        nlinarith
      have hD : ∑ x ∈ Ico X (2 * X),
          ‖(1 / (h : ℂ)) * ∑ r ∈ range h, a (x + r) - (1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, a (x + r)‖ ^ 2
            ≤ 8 * C * ε₁ * X := by
        have h1 : C * (T₀ ^ 3 * h₂ / X + 1 / h + (∫ t in T₀..((X : ℝ) / h), Ft t) + 3 * ε₁) ≤
            C * (8 * ε₁) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          rw [hmid'] at hmid
          linarith
        have h2 := hLX.trans h1
        rw [one_div_mul_eq_div, div_le_iff₀ hXpos] at h2
        linarith
      -- the long average of `λχ`
      have hw : ∀ x ∈ Ico X (2 * X), ‖(1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, f (x + r)‖ ≤ ε₁ := by
        intro x hx
        have hx' := mem_Ico.mp hx
        have := hLAX x (by omega) h₂ hδXh₂
        rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div_mul_eq_div,
          div_le_iff₀ hh₂pos]
        linarith
      -- the unsieved part, in mean square
      have hlogY : Real.log Y ≤ 2 * Real.log X := by
        have h1 : Real.log (Real.sqrt Y) ≤ Real.log X :=
          Real.log_le_log (by linarith) hXsqrt
        rw [Real.log_sqrt (by positivity)] at h1
        linarith
      have hU3 : (((Finset.Icc 1 (3 * X)).filter
          (fun n => ¬ ∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n)).card : ℝ) ≤
          7 * ε₁ * X := by
        have hlog3 : Real.log Y ≤ 2 * Real.log ((3 * X : ℕ) : ℝ) := by
          have : Real.log (X : ℝ) ≤ Real.log ((3 * X : ℕ) : ℝ) :=
            Real.log_le_log hXpos (by push_cast; linarith)
          linarith
        have h1 := hunsN (3 * X) hY₀X hlog3
        have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
        have hp0 : (0 : ℝ) ≤ ((3 * X : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by positivity
        have h2 : Real.log Y * ((3 * X : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤
            2 * (Real.log X * ((3 * X : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by nlinarith
        have h3 : 2 * ((3 * X : ℕ) : ℝ) * ε₁ = 6 * ε₁ * X := by push_cast; ring
        linarith
      have hz : ∑ x ∈ Ico X (2 * X), ‖(1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, g (x + r)‖ ^ 2 ≤
          7 * ε₁ * X := by
        have h1 : ∀ x ∈ Ico X (2 * X), ‖(1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, g (x + r)‖ ^ 2 =
            (1 / (h₂ : ℝ)) ^ 2 * ‖∑ r ∈ range h₂, g (x + r)‖ ^ 2 := by
          intro x _
          rw [norm_mul, mul_pow, norm_div, norm_one, Complex.norm_natCast]
        rw [sum_congr rfl h1, ← mul_sum]
        have h2 := window_cs g (Ico X (2 * X)) h₂
        have h3 : ∑ r ∈ range h₂, ∑ x ∈ Ico X (2 * X), ‖g (x + r)‖ ^ 2 ≤ h₂ * (7 * ε₁ * X) := by
          calc ∑ r ∈ range h₂, ∑ x ∈ Ico X (2 * X), ‖g (x + r)‖ ^ 2
              ≤ ∑ _r ∈ range h₂, (7 * ε₁ * X) := by
                apply sum_le_sum; intro r hr
                refine le_trans (shift_count g _ hg1 (Ico X (2 * X)) (Finset.Icc 1 (3 * X)) r ?_) hU3
                intro x hx
                have := mem_Ico.mp hx; have := mem_range.mp hr
                rw [Finset.mem_Icc]; omega
            _ = h₂ * (7 * ε₁ * X) := by rw [sum_const, card_range, nsmul_eq_mul]
        calc (1 / (h₂ : ℝ)) ^ 2 * ∑ x ∈ Ico X (2 * X), ‖∑ r ∈ range h₂, g (x + r)‖ ^ 2
            ≤ (1 / (h₂ : ℝ)) ^ 2 * (h₂ * (h₂ * (7 * ε₁ * X))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact h2.trans (mul_le_mul_of_nonneg_left h3 hh₂pos.le)
          _ = 7 * ε₁ * X := by field_simp
      -- pointwise combination
      have hpt : ∀ x ∈ Ico X (2 * X), F x ≤ (h : ℝ) ^ 2 * (2 *
          ‖(1 / (h : ℂ)) * ∑ r ∈ range h, a (x + r) - (1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, a (x + r)‖ ^ 2 +
          4 * ε₁ ^ 2 + 4 * ‖(1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, g (x + r)‖ ^ 2) := by
        intro x hx
        set u := (1 / (h : ℂ)) * ∑ r ∈ range h, a (x + r)
        set v := (1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, a (x + r)
        set w := (1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, f (x + r)
        set z := (1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, g (x + r)
        have hFx : F x = (h : ℝ) ^ 2 * ‖u‖ ^ 2 := by
          simp only [hFdef]
          have hu : ∑ r ∈ range h, a (x + r) = (h : ℂ) * u := by
            have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
            simp only [u]; rw [← mul_assoc, mul_one_div_cancel hh0, one_mul]
          rw [hu, norm_mul, Complex.norm_natCast, mul_pow]
        have hvwz : v = w - z := by
          simp only [v, w, z]; rw [hsumafg]; ring
        have h1 : ‖u‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
          have := sq_norm_add_le2 (u - v) v; simpa using this
        have h2 : ‖v‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖z‖ ^ 2 := by rw [hvwz]; exact sq_norm_sub_le w z
        have h3 : ‖w‖ ^ 2 ≤ ε₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw x hx) 2
        rw [hFx]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      have hX2X : 2 ^ (j + 1) = 2 * X := by rw [hXdef, pow_succ]; ring
      rw [hX2X]
      calc ∑ x ∈ Ico X (2 * X), F x
          ≤ ∑ x ∈ Ico X (2 * X), (h : ℝ) ^ 2 * (2 *
              ‖(1 / (h : ℂ)) * ∑ r ∈ range h, a (x + r) -
                (1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, a (x + r)‖ ^ 2 +
              4 * ε₁ ^ 2 + 4 * ‖(1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, g (x + r)‖ ^ 2) := sum_le_sum hpt
        _ = (h : ℝ) ^ 2 * (2 * ∑ x ∈ Ico X (2 * X),
              ‖(1 / (h : ℂ)) * ∑ r ∈ range h, a (x + r) -
                (1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, a (x + r)‖ ^ 2 +
              4 * ε₁ ^ 2 * X + 4 * ∑ x ∈ Ico X (2 * X),
                ‖(1 / (h₂ : ℂ)) * ∑ r ∈ range h₂, g (x + r)‖ ^ 2) := by
            rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul,
              ← mul_sum, ← mul_sum]
            congr 1
            have : 2 * X - X = X := by omega
            rw [this]; ring
        _ ≤ (h : ℝ) ^ 2 * (2 * (8 * C * ε₁ * X) + 4 * ε₁ ^ 2 * X + 4 * (7 * ε₁ * X)) := by
            gcongr
        _ ≤ (16 * C + 32) * ε₁ * h ^ 2 * (2 : ℝ) ^ j := by
            rw [← hXr]
            have : 4 * ε₁ ^ 2 ≤ 2 * ε₁ := by nlinarith
            have h0 : 0 ≤ (h : ℝ) ^ 2 * X := by positivity
            nlinarith
    have hgeo : ∑ j ∈ Ico j₁ (J + 1), (2 : ℝ) ^ j ≤ 2 * Y := by
      calc ∑ j ∈ Ico j₁ (J + 1), (2 : ℝ) ^ j ≤ ∑ j ∈ range (J + 1), (2 : ℝ) ^ j := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro j hj; simp only [mem_Ico, mem_range] at hj ⊢; omega
            · intros; positivity
        _ ≤ 2 ^ (J + 1) := geom_two_le _
        _ = 2 * 2 ^ J := by ring
        _ ≤ 2 * Y := by linarith
    calc ∑ y ∈ range Y, ‖∑ r ∈ range h, a (y + r)‖ ^ 2 = ∑ y ∈ range Y, F y := rfl
      _ ≤ ∑ y ∈ range (2 ^ j₁), F y + ∑ j ∈ Ico j₁ (J + 1), ∑ x ∈ Ico (2 ^ j) (2 ^ (j + 1)), F x := hdy
      _ ≤ (2 : ℝ) ^ j₁ * h ^ 2 + ∑ j ∈ Ico j₁ (J + 1), (16 * C + 32) * ε₁ * h ^ 2 * (2 : ℝ) ^ j :=
          add_le_add htriv (sum_le_sum hblock)
      _ = (2 : ℝ) ^ j₁ * h ^ 2 + (16 * C + 32) * ε₁ * h ^ 2 * ∑ j ∈ Ico j₁ (J + 1), (2 : ℝ) ^ j := by
          rw [mul_sum]
      _ ≤ (3 * ε₁ * Y) * h ^ 2 + (16 * C + 32) * ε₁ * h ^ 2 * (2 * Y) := by
          have h1 : (2 : ℝ) ^ j₁ ≤ 3 * ε₁ * Y := by
            have : 2 * Xs + 2 ≤ 3 * ε₁ * Y := by linarith
            linarith
          have h2 : 0 ≤ (16 * C + 32) * ε₁ * h ^ 2 := by positivity
          gcongr
      _ = ε₁ * (32 * C + 67) * (h : ℝ) ^ 2 * Y := by ring
      _ ≤ ε * (h : ℝ) ^ 2 * Y := by
          have : 0 ≤ (h : ℝ) ^ 2 * Y := by positivity
          nlinarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
