import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @chunter18

/-!
Matomäki–Radziwiłł for `λχ`, split off the sieve, as in §2 and §9 of Matomäki–Radziwiłł
(arXiv:1501.04585).

* `H1` (MR on sieved sets): for every `h₀ ≤ h ≤ Y` there is a finite list `I` of prime intervals
  `[P_j, Q_j]` with the following properties:
  - each has `(log Q_j)² ≤ log Y`;
  - there are at most `log Y` of them;
  - `∑_j ∏_{P_j ≤ p ≤ Q_j} (1 - 1/p) ≤ ε`;
  - the short sums of `λχ` restricted to `n` having a prime factor in every interval are small in
    mean square.
  This is Matomäki–Radziwiłł's Theorem 3 combined with PNT for `λχ`. The non-pretentious complex
  case follows Matomäki–Radziwiłł–Tao.
* `H2` is the fundamental lemma of the sieve (upper bound) for one interval of primes. It holds,
  for example, by Brun's pure sieve with truncation `2k ≈ √(log Y)/4`.
* `main`:
  - split each window sum into its sieved and unsieved parts;
  - bound the unsieved part by its count; summing over windows gives at most
    `h²·#{n ≤ 2Y : not sieved}`;
  - a union bound over the intervals, then `H2` at `2Y`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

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

private lemma sq_norm_add_le (u v : ℂ) (k : ℝ) (hv : ‖v‖ ^ 2 ≤ k) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * k := by
  have := norm_add_le u v
  have h0 : 0 ≤ ‖u + v‖ := norm_nonneg _
  nlinarith [norm_nonneg u, norm_nonneg v, sq_nonneg (‖u‖ - ‖v‖)]


/-- MR on sieved sets: integers having a prime factor in each interval of `I`. -/
def H1 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ χ : DirichletCharacter ℂ q, ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℕ, ∀ᶠ Y : ℕ in atTop,
    ∀ h : ℕ, h₀ ≤ h → h ≤ Y → ∃ I : List (ℕ × ℕ),
      (∀ pr ∈ I, 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 ∧ Real.log pr.2 ^ 2 ≤ Real.log Y) ∧
      (I.length : ℝ) ≤ Real.log Y ∧
      (I.map (fun pr => ∏ p ∈ (Finset.Icc pr.1 pr.2).filter Nat.Prime, (1 - 1 / (p : ℝ)))).sum ≤ ε ∧
      ∑ y ∈ range Y, ‖∑ r ∈ range h,
        (if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ (y + r))
          then (ArithmeticFunction.liouville (y + r) : ℂ) * χ ((y + r : ℕ) : ZMod q) else 0)‖ ^ 2 ≤
        ε * (h : ℝ) ^ 2 * Y

/-- Fundamental lemma of the sieve (upper bound), for one interval of primes. -/
def H2 : Prop :=
  ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y → ∀ P Q : ℕ, 2 ≤ P → P ≤ Q → Real.log Q ^ 2 ≤ Real.log Y →
    (((Finset.Icc 1 Y).filter (fun n => ∀ p ∈ Finset.Icc P Q, p.Prime → ¬ p ∣ n)).card : ℝ) ≤
      2 * Y * ∏ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 - 1 / (p : ℝ)) + (Y : ℝ) ^ ((3 : ℝ) / 4)


set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hS hSV q hq χ ε hε
  obtain ⟨h₀, hh⟩ := hS q hq χ (ε / 16) (by positivity)
  obtain ⟨Y₀, hY₀⟩ := hSV
  -- eventually `log Y · (2Y)^{3/4} ≤ (ε/8) Y`
  have hgrow : ∀ᶠ Y : ℕ in atTop, Real.log Y * ((2 * Y : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ ε / 16 * Y := by
    have hb := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).bound
      (show (0:ℝ) < ε / 32 by positivity)
    have hb' := tendsto_natCast_atTop_atTop.eventually hb
    filter_upwards [hb', eventually_ge_atTop 1] with Y hY hY1
    have hYr : (0 : ℝ) < Y := by exact_mod_cast hY1
    have hlog0 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0,
      abs_of_nonneg (by positivity)] at hY
    have h2 : ((2 * Y : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 * (Y : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [show ((2 * Y : ℕ) : ℝ) = 2 * Y by push_cast; ring, Real.mul_rpow (by norm_num) hYr.le]
      have : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
        calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      gcongr
    have hsplit : (Y : ℝ) ^ ((1 : ℝ) / 4) * (Y : ℝ) ^ ((3 : ℝ) / 4) = Y := by
      rw [← Real.rpow_add hYr]; norm_num
    have hpow0 : (0 : ℝ) ≤ (Y : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    calc Real.log Y * ((2 * Y : ℕ) : ℝ) ^ ((3 : ℝ) / 4)
        ≤ Real.log Y * (2 * (Y : ℝ) ^ ((3 : ℝ) / 4)) := mul_le_mul_of_nonneg_left h2 hlog0
      _ ≤ (ε / 32 * (Y : ℝ) ^ ((1 : ℝ) / 4)) * (2 * (Y : ℝ) ^ ((3 : ℝ) / 4)) := by gcongr
      _ = ε / 16 * ((Y : ℝ) ^ ((1 : ℝ) / 4) * (Y : ℝ) ^ ((3 : ℝ) / 4)) := by ring
      _ = ε / 16 * Y := by rw [hsplit]
  have hone : ∀ᶠ Y : ℕ in atTop, (1 : ℝ) ≤ ε / 16 * Y := by
    obtain ⟨K, hK⟩ := exists_nat_gt (16 / ε)
    filter_upwards [eventually_ge_atTop K] with Y hY
    have : (16 / ε : ℝ) ≤ Y := (le_of_lt hK).trans (by exact_mod_cast hY)
    rw [div_le_iff₀ hε] at this; linarith
  refine ⟨h₀, ?_⟩
  filter_upwards [hh, eventually_ge_atTop (max Y₀ 1), hgrow, hone] with Y hY hYbig hY2 hY3
  intro h hh0 hhY
  obtain ⟨I, hI1, hIlen, hIsum, hIest⟩ := hY h hh0 hhY
  have hY1 : 1 ≤ Y := le_trans (le_max_right _ _) hYbig
  -- notation
  set A : ℕ → ℂ := fun n => (ArithmeticFunction.liouville n : ℂ) * χ n with hA
  set Sv : ℕ → Prop := fun n => ∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n with hSv
  -- count of unsieved n up to 2Y
  set C₁ : ℕ := ((Finset.Icc 1 (2 * Y)).filter fun n => ¬ Sv n).card with hC₁
  set C : ℕ := ((Finset.range (2 * Y + 1)).filter fun n => ¬ Sv n).card with hC
  have hCC : C ≤ C₁ + 1 := by
    have hsub : (Finset.range (2 * Y + 1)).filter (fun n => ¬ Sv n) ⊆
        insert 0 ((Finset.Icc 1 (2 * Y)).filter fun n => ¬ Sv n) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hn ⊢
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ⟨⟨h0, by omega⟩, hn.2⟩
    calc C ≤ (insert 0 ((Finset.Icc 1 (2 * Y)).filter fun n => ¬ Sv n)).card := Finset.card_le_card hsub
      _ ≤ C₁ + 1 := Finset.card_insert_le _ _
  have hC1bound : (C₁ : ℝ) ≤ ε / 4 * Y + Real.log Y * ((2 * Y : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
    have hu := card_not_all_le I (fun pr n => ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n)
      (Finset.Icc 1 (2 * Y))
    have hterm : ∀ pr ∈ I, (((Finset.Icc 1 (2 * Y)).filter fun n =>
        ¬ ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n).card : ℝ) ≤
        2 * ((2 * Y : ℕ) : ℝ) * (∏ p ∈ (Finset.Icc pr.1 pr.2).filter Nat.Prime, (1 - 1 / (p : ℝ))) +
          ((2 * Y : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
      intro pr hpr
      obtain ⟨h2, hPQ, hlog⟩ := hI1 pr hpr
      have hlog2 : Real.log pr.2 ^ 2 ≤ Real.log ((2 * Y : ℕ) : ℝ) := by
        refine hlog.trans (Real.log_le_log (by exact_mod_cast hY1) ?_)
        push_cast; linarith [(by exact_mod_cast hY1 : (1:ℝ) ≤ Y)]
      have := hY₀ (2 * Y) (by have := le_trans (le_max_left _ _) hYbig; omega) pr.1 pr.2 h2 hPQ hlog2
      refine le_trans (le_of_eq ?_) this
      congr 2
      ext n; simp only [Finset.mem_filter, not_exists, not_and]
    have hsum' : (I.map fun pr => (((Finset.Icc 1 (2 * Y)).filter fun n =>
        ¬ ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ n).card : ℝ)).sum ≤
        2 * ((2 * Y : ℕ) : ℝ) * (I.map (fun pr => ∏ p ∈ (Finset.Icc pr.1 pr.2).filter Nat.Prime,
          (1 - 1 / (p : ℝ)))).sum + I.length * ((2 * Y : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
      refine le_trans (List.sum_le_sum (fun pr hpr => hterm pr hpr)) (le_of_eq ?_)
      rw [List.sum_map_add, List.sum_map_mul_left]
      simp [List.map_const', List.sum_replicate, nsmul_eq_mul]
    have hpow0 : (0 : ℝ) ≤ ((2 * Y : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    have h2Y : ((2 * Y : ℕ) : ℝ) = 2 * Y := by push_cast; ring
    calc (C₁ : ℝ) ≤ _ := hu
      _ ≤ _ := hsum'
      _ ≤ 2 * (2 * Y) * (ε / 16) + Real.log Y * ((2 * Y : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [h2Y]
          have hY0 : (0 : ℝ) ≤ Y := by positivity
          gcongr
      _ = ε / 4 * Y + Real.log Y * ((2 * Y : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by ring
  have hCbound : (C : ℝ) ≤ ε / 4 * Y + Real.log Y * ((2 * Y : ℕ) : ℝ) ^ ((3 : ℝ) / 4) + 1 := by
    have : (C : ℝ) ≤ C₁ + 1 := by exact_mod_cast hCC
    linarith [hC1bound]
  -- per-window count of unsieved integers
  set c : ℕ → ℕ := fun y => ((range h).filter fun r => ¬ Sv (y + r)).card with hc
  have hcount : (∑ y ∈ range Y, (c y : ℝ)) ≤ h * C := by
    have : (∑ y ∈ range Y, c y) ≤ h * C := by
      simp only [hc, Finset.card_filter]
      rw [Finset.sum_comm]
      calc (∑ r ∈ range h, ∑ y ∈ range Y, if ¬ Sv (y + r) then 1 else 0)
          ≤ ∑ r ∈ range h, C := by
            refine Finset.sum_le_sum (fun r hr => ?_)
            rw [← Finset.card_filter]
            refine le_trans (Finset.card_le_card_of_injOn (fun y => y + r) ?_ ?_) le_rfl
            · intro y hy
              simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range,
                Set.mem_setOf_eq] at hy ⊢
              have hr' := Finset.mem_range.1 hr
              have hyY : y < Y := hy.1
              refine ⟨by omega, hy.2⟩
            · intro y₁ _ y₂ _ he; simpa using he
        _ = h * C := by simp [mul_comm]
    exact_mod_cast this
  -- pointwise bound
  have hpt : ∀ y ∈ range Y, ‖∑ r ∈ range h, A (y + r)‖ ^ 2 ≤
      2 * ‖∑ r ∈ range h, (if Sv (y + r) then A (y + r) else 0)‖ ^ 2 + 2 * (h * (c y : ℝ)) := by
    intro y _
    have hsplit : ∑ r ∈ range h, A (y + r) =
        ∑ r ∈ range h, (if Sv (y + r) then A (y + r) else 0) +
          ∑ r ∈ range h, (if Sv (y + r) then 0 else A (y + r)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun r _ => ?_); split_ifs <;> simp
    have hB : ‖∑ r ∈ range h, (if Sv (y + r) then 0 else A (y + r))‖ ≤ c y := by
      calc _ ≤ ∑ r ∈ range h, ‖(if Sv (y + r) then 0 else A (y + r))‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ range h, (if Sv (y + r) then 0 else (1 : ℝ)) := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            split_ifs
            · simp
            · exact liouChi_norm_le χ _
        _ = c y := by
            simp only [hc, Finset.card_filter]; push_cast
            refine Finset.sum_congr rfl (fun r _ => ?_); split_ifs <;> simp
    have hcy : (c y : ℝ) ≤ h := by
      have : c y ≤ h := by simpa [hc] using Finset.card_filter_le (range h) _
      exact_mod_cast this
    rw [hsplit]
    have h2 : ‖∑ r ∈ range h, (if Sv (y + r) then 0 else A (y + r))‖ ^ 2 ≤ h * (c y : ℝ) := by
      have hv0 := norm_nonneg (∑ r ∈ range h, (if Sv (y + r) then 0 else A (y + r)))
      have hc0 : (0 : ℝ) ≤ c y := by positivity
      nlinarith [hB, hcy]
    exact sq_norm_add_le _ _ _ h2
  -- assemble
  have hmainS : ∑ y ∈ range Y, ‖∑ r ∈ range h, (if Sv (y + r) then A (y + r) else 0)‖ ^ 2 ≤
      ε / 16 * (h : ℝ) ^ 2 * Y := by simpa [hA, hSv, Nat.cast_add, Nat.cast_one] using hIest
  have hhr : (0 : ℝ) ≤ h := by positivity
  calc ∑ y ∈ range Y, ‖∑ r ∈ range h, (ArithmeticFunction.liouville (y + r) : ℂ) * χ ((y + r : ℕ) : ZMod q)‖ ^ 2
      = ∑ y ∈ range Y, ‖∑ r ∈ range h, A (y + r)‖ ^ 2 := by simp [hA]
    _ ≤ ∑ y ∈ range Y, (2 * ‖∑ r ∈ range h, (if Sv (y + r) then A (y + r) else 0)‖ ^ 2 +
          2 * (h * (c y : ℝ))) := Finset.sum_le_sum hpt
    _ = 2 * (∑ y ∈ range Y, ‖∑ r ∈ range h, (if Sv (y + r) then A (y + r) else 0)‖ ^ 2) +
          2 * h * (∑ y ∈ range Y, (c y : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ 2 * (ε / 16 * (h : ℝ) ^ 2 * Y) + 2 * h * (h * (ε / 4 * Y +
          Real.log Y * ((2 * Y : ℕ) : ℝ) ^ ((3 : ℝ) / 4) + 1)) := by
        gcongr
        exact hcount.trans (mul_le_mul_of_nonneg_left hCbound hhr)
    _ ≤ 2 * (ε / 16 * (h : ℝ) ^ 2 * Y) + 2 * h * (h * (ε / 4 * Y + ε / 16 * Y + ε / 16 * Y)) := by
        gcongr
    _ ≤ ε * (h : ℝ) ^ 2 * Y := by
        have hY0 : (0 : ℝ) ≤ Y := by positivity
        nlinarith [hε, hY0, sq_nonneg (h : ℝ)]

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
