import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @chunter18

/-!
# The fundamental lemma of the sieve (upper bound), by Brun's pure sieve

For `2 ≤ P ≤ Q` with `(log Q)² ≤ log Y` and `Y` large, the number of `n ≤ Y` with no prime factor
in `[P, Q]` is at most `2 Y ∏_{P ≤ p ≤ Q} (1 - 1/p) + Y^{3/4}`.

* Bonferroni: `1_{ω(n) = 0} ≤ ∑_{j ≤ 2k} (-1)^j C(ω(n), j)`, where `ω(n)` counts the primes of
  `[P, Q]` dividing `n`. Summing over `n ≤ Y`, with `⌊Y/d⌋ = Y/d + O(1)`, gives
  `count ≤ Y ∑_{T, |T| ≤ 2k} (-1)^{|T|}/∏T + (|𝒫|+1)^{2k}`.
* Algebraic Bonferroni, by induction on the set of primes: the truncated alternating sum is at
  most `∏(1 - 1/p) + e_{2k+1}`, and `e_{2k+1} ≤ L^{2k+1}/(2k+1)!` with `L = ∑ 1/p`.
* A crude Mertens bound from `primorial n ≤ 4^n`: `∑_{2^m < p ≤ 2^{m+1}} 1/p ≤ 4/m`, so that
  `L ≤ 1 + 4 H_M` with `Q < 2^{M+1}`.
* `∏(1 - 1/p) ≥ e^{-2L}`, and `L^n/n! ≤ (eL/n)^n ≤ e^{-2L}` once `L ≤ n/e³`.
* Take `2k ≈ √(log Y)/2`. Then `(|𝒫|+1)^{2k} ≤ Y^{3/4}`, and `L = O(log √(log Y))` is far below
  `(2k+1)/e³`.
-/

namespace OMA.BrunSieve


open Finset

/-- truncated alternating sum `∑_{T ⊆ S, |T| ≤ r} (-1)^{|T|} ∏_{T} x` -/
noncomputable def Fr (x : ℕ → ℝ) (r : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ T ∈ S.powerset, if T.card ≤ r then (-1 : ℝ) ^ T.card * ∏ p ∈ T, x p else 0

/-- elementary symmetric sum `∑_{T ⊆ S, |T| = r} ∏_{T} x` -/
noncomputable def Er (x : ℕ → ℝ) (r : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ T ∈ S.powerset, if T.card = r then ∏ p ∈ T, x p else 0

lemma Fr_zero (x : ℕ → ℝ) (S : Finset ℕ) : Fr x 0 S = 1 := by
  unfold Fr
  rw [sum_eq_single (∅ : Finset ℕ)]
  · simp
  · intro T _ hT
    rw [if_neg]; intro h; exact hT (card_eq_zero.mp (by omega))
  · intro h; exact absurd (empty_mem_powerset S) h

lemma Er_zero (x : ℕ → ℝ) (S : Finset ℕ) : Er x 0 S = 1 := by
  unfold Er
  rw [sum_eq_single (∅ : Finset ℕ)]
  · simp
  · intro T _ hT
    rw [if_neg]; intro h; exact hT (card_eq_zero.mp h)
  · intro h; exact absurd (empty_mem_powerset S) h

lemma Fr_empty (x : ℕ → ℝ) (r : ℕ) : Fr x r ∅ = 1 := by
  unfold Fr; simp

lemma Er_empty_succ (x : ℕ → ℝ) (r : ℕ) : Er x (r + 1) ∅ = 0 := by
  unfold Er; simp

lemma Fr_succ_insert (x : ℕ → ℝ) (r : ℕ) (S : Finset ℕ) (p : ℕ) (hp : p ∉ S) :
    Fr x (r + 1) (insert p S) = Fr x (r + 1) S - x p * Fr x r S := by
  unfold Fr
  rw [sum_powerset_insert hp, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl; intro T hT
  have hpT : p ∉ T := fun h => hp (mem_powerset.mp hT h)
  rw [card_insert_of_notMem hpT, prod_insert hpT]
  split_ifs with h1 h2 h2
  · ring
  · omega
  · omega
  · ring

lemma Er_succ_insert (x : ℕ → ℝ) (r : ℕ) (S : Finset ℕ) (p : ℕ) (hp : p ∉ S) :
    Er x (r + 1) (insert p S) = Er x (r + 1) S + x p * Er x r S := by
  unfold Er
  rw [sum_powerset_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl; intro T hT
  have hpT : p ∉ T := fun h => hp (mem_powerset.mp hT h)
  rw [card_insert_of_notMem hpT, prod_insert hpT]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · ring

lemma Er_nonneg (x : ℕ → ℝ) (r : ℕ) (S : Finset ℕ) (hx : ∀ p ∈ S, 0 ≤ x p) : 0 ≤ Er x r S := by
  unfold Er
  apply sum_nonneg; intro T hT
  split_ifs
  · exact prod_nonneg fun p hpT => hx p (mem_powerset.mp hT hpT)
  · rfl

lemma prod_one_sub_mem (x : ℕ → ℝ) (S : Finset ℕ) (hx : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ 1) :
    0 ≤ ∏ p ∈ S, (1 - x p) ∧ ∏ p ∈ S, (1 - x p) ≤ 1 := by
  constructor
  · exact prod_nonneg fun p hp => by linarith [(hx p hp).2]
  · exact prod_le_one (fun p hp => by linarith [(hx p hp).2]) (fun p hp => by linarith [(hx p hp).1])

/-- **Bonferroni inequalities** for the product `∏ (1 - x_p)`. -/
lemma bonferroni (x : ℕ → ℝ) (S : Finset ℕ) (hx : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ 1) :
    ∀ r : ℕ, 0 ≤ (-1 : ℝ) ^ r * (Fr x r S - ∏ p ∈ S, (1 - x p)) ∧
      (-1 : ℝ) ^ r * (Fr x r S - ∏ p ∈ S, (1 - x p)) ≤ Er x (r + 1) S := by
  induction S using Finset.induction_on with
  | empty => intro r; simp [Fr_empty, Er_empty_succ]
  | insert p S hp ih =>
    have hxS : ∀ q ∈ S, 0 ≤ x q ∧ x q ≤ 1 := fun q hq => hx q (mem_insert_of_mem hq)
    have hxp := hx p (mem_insert_self p S)
    have ih' := ih hxS
    obtain ⟨hP0, hP1⟩ := prod_one_sub_mem x S hxS
    intro r
    rw [prod_insert hp]
    cases r with
    | zero =>
      have h0 := ih' 0
      simp only [pow_zero, one_mul, Fr_zero, zero_add] at h0 ⊢
      rw [Er_succ_insert x 0 S p hp, Er_zero]
      constructor <;> nlinarith [h0.1, h0.2]
    | succ r =>
      have h1 := ih' (r + 1)
      have h2 := ih' r
      rw [Fr_succ_insert x r S p hp, Er_succ_insert x (r + 1) S p hp]
      have e : (-1 : ℝ) ^ (r + 1) * (Fr x (r + 1) S - x p * Fr x r S - (1 - x p) * ∏ p ∈ S, (1 - x p)) =
          (-1 : ℝ) ^ (r + 1) * (Fr x (r + 1) S - ∏ p ∈ S, (1 - x p)) +
            x p * ((-1 : ℝ) ^ r * (Fr x r S - ∏ p ∈ S, (1 - x p))) := by
        rw [pow_succ]; ring
      rw [e]
      constructor
      · nlinarith [h1.1, h2.1, hxp.1]
      · nlinarith [h1.2, h2.2, hxp.1]

lemma pow_add_ge (L y : ℝ) (hL : 0 ≤ L) (hy : 0 ≤ y) (n : ℕ) :
    L ^ (n + 1) + (n + 1) * y * L ^ n ≤ (L + y) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ L ^ n := pow_nonneg hL n
    have h2 : 0 ≤ (n + 1 : ℝ) * y := by positivity
    calc L ^ (n + 1 + 1) + (↑(n + 1) + 1) * y * L ^ (n + 1)
        ≤ (L ^ (n + 1) + (n + 1) * y * L ^ n) * (L + y) := by
          push_cast
          have : 0 ≤ (n + 1 : ℝ) * y * L ^ n * y := by positivity
          have e1 : L ^ (n + 1 + 1) = L ^ n * L * L := by ring
          have e2 : L ^ (n + 1) = L ^ n * L := by ring
          rw [e1, e2]
          nlinarith
      _ ≤ (L + y) ^ (n + 1) * (L + y) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (L + y) ^ (n + 1 + 1) := by ring

/-- `e_r ≤ L^r / r!` -/
lemma Er_le (x : ℕ → ℝ) (S : Finset ℕ) (hx : ∀ p ∈ S, 0 ≤ x p) :
    ∀ r : ℕ, Er x r S ≤ (∑ p ∈ S, x p) ^ r / r.factorial := by
  induction S using Finset.induction_on with
  | empty =>
    intro r
    cases r with
    | zero => simp [Er_zero]
    | succ r => rw [Er_empty_succ]; simp
  | insert p S hp ih =>
    have hxS : ∀ q ∈ S, 0 ≤ x q := fun q hq => hx q (mem_insert_of_mem hq)
    have hxp := hx p (mem_insert_self p S)
    have ih' := ih hxS
    intro r
    cases r with
    | zero => simp [Er_zero]
    | succ r =>
      rw [Er_succ_insert x r S p hp, sum_insert hp]
      set L := ∑ q ∈ S, x q
      have hL : 0 ≤ L := sum_nonneg hxS
      have h1 := ih' (r + 1)
      have h2 := ih' r
      have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
      have key := pow_add_ge L (x p) hL hxp r
      calc Er x (r + 1) S + x p * Er x r S
          ≤ L ^ (r + 1) / (r + 1).factorial + x p * (L ^ r / r.factorial) := by
            gcongr
      _ = (L ^ (r + 1) + (r + 1) * x p * L ^ r) / (r + 1).factorial := by
            rw [Nat.factorial_succ]; push_cast; field_simp
      _ ≤ (L + x p) ^ (r + 1) / (r + 1).factorial := by gcongr
      _ = (x p + L) ^ (r + 1) / (r + 1).factorial := by ring


/-! ## Counting -/

lemma real_bonf (u r : ℕ) :
    (if u = 0 then (1 : ℝ) else 0) ≤
      ∑ j ∈ range (u + 1), (u.choose j : ℝ) * (if j ≤ 2 * r then (-1 : ℝ) ^ j else 0) := by
  rcases Nat.eq_zero_or_pos u with h | h
  · subst h; simp
  · obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    rw [if_neg (by omega)]
    by_cases hv : v + 1 ≤ 2 * r
    · have e : ∑ j ∈ range (v + 1 + 1), ((v + 1).choose j : ℝ) * (if j ≤ 2 * r then (-1 : ℝ) ^ j else 0) =
          ((∑ j ∈ range (v + 1 + 1), ((-1) ^ j * (v + 1).choose j : ℤ) : ℤ) : ℝ) := by
        push_cast
        apply sum_congr rfl; intro j hj
        rw [if_pos (by simp at hj; omega)]; ring
      rw [e, Int.alternating_sum_range_choose_of_ne (by omega)]; simp
    · have e : ∑ j ∈ range (v + 1 + 1), ((v + 1).choose j : ℝ) * (if j ≤ 2 * r then (-1 : ℝ) ^ j else 0) =
          ((∑ j ∈ range (2 * r + 1), ((-1) ^ j * (v + 1).choose j : ℤ) : ℤ) : ℝ) := by
        push_cast
        rw [← sum_subset (s₁ := range (2 * r + 1)) (s₂ := range (v + 1 + 1))]
        · apply sum_congr rfl; intro j hj
          rw [if_pos (by simp at hj; omega)]; ring
        · intro j hj; simp at hj ⊢; omega
        · intro j _ hj
          simp at hj
          rw [if_neg (by omega)]; ring
      rw [e, Int.alternating_sum_range_choose_eq_choose]
      push_cast
      rw [pow_mul]; norm_num

lemma prod_dvd_iff (PS : Finset ℕ) (hPS : ∀ p ∈ PS, p.Prime) (T : Finset ℕ) (hT : T ⊆ PS) (n : ℕ) :
    (∏ p ∈ T, p) ∣ n ↔ T ⊆ PS.filter (· ∣ n) := by
  constructor
  · intro h p hp
    exact mem_filter.mpr ⟨hT hp, dvd_trans (dvd_prod_of_mem _ hp) h⟩
  · intro h
    exact Finset.prod_primes_dvd n (fun a ha => (hPS a (hT ha)).prime)
      (fun a ha => (mem_filter.mp (h ha)).2)

lemma pointwise_bonf (PS : Finset ℕ) (hPS : ∀ p ∈ PS, p.Prime) (r n : ℕ) :
    (if ∀ p ∈ PS, ¬ p ∣ n then (1 : ℝ) else 0) ≤
      ∑ T ∈ PS.powerset, (if T.card ≤ 2 * r then (-1 : ℝ) ^ T.card else 0) *
        (if (∏ p ∈ T, p) ∣ n then 1 else 0) := by
  set U := PS.filter (· ∣ n)
  have e1 : ∑ T ∈ PS.powerset, (if T.card ≤ 2 * r then (-1 : ℝ) ^ T.card else 0) *
        (if (∏ p ∈ T, p) ∣ n then 1 else 0) =
      ∑ T ∈ U.powerset, (if T.card ≤ 2 * r then (-1 : ℝ) ^ T.card else 0) := by
    rw [← sum_subset (s₁ := U.powerset) (s₂ := PS.powerset)]
    · apply sum_congr rfl; intro T hT
      have hTU := mem_powerset.mp hT
      have hTP : T ⊆ PS := hTU.trans (filter_subset _ _)
      rw [if_pos ((prod_dvd_iff PS hPS T hTP n).mpr hTU), mul_one]
    · intro T hT; exact mem_powerset.mpr ((mem_powerset.mp hT).trans (filter_subset _ _))
    · intro T hT hTU
      rw [if_neg (fun h => hTU (mem_powerset.mpr
        ((prod_dvd_iff PS hPS T (mem_powerset.mp hT) n).mp h))), mul_zero]
  rw [e1, sum_powerset_apply_card (fun j => if j ≤ 2 * r then (-1 : ℝ) ^ j else 0)]
  have e2 : (∀ p ∈ PS, ¬ p ∣ n) ↔ U.card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
  have := real_bonf U.card r
  simp only [nsmul_eq_mul] at this ⊢
  by_cases h : ∀ p ∈ PS, ¬ p ∣ n
  · rw [if_pos h]; rw [if_pos (e2.mp h)] at this; exact this
  · rw [if_neg h]; rw [if_neg (fun h' => h (e2.mpr h'))] at this; exact this

lemma nat_div_ge' (X d : ℕ) (hd : 0 < d) : (X : ℝ) / d - 1 ≤ ((X / d : ℕ) : ℝ) := by
  have h := Nat.div_add_mod X d
  have h2 := Nat.mod_lt X hd
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_sub_one hdr.ne', div_le_iff₀ hdr]
  have h3 : (X : ℝ) = d * (X / d : ℕ) + (X % d : ℕ) := by exact_mod_cast h.symm
  have h4 : ((X % d : ℕ) : ℝ) < d := by exact_mod_cast h2
  nlinarith

lemma count_le (PS : Finset ℕ) (hPS : ∀ p ∈ PS, p.Prime) (r Y : ℕ) :
    (((Finset.Icc 1 Y).filter (fun n => ∀ p ∈ PS, ¬ p ∣ n)).card : ℝ) ≤
      Y * Fr (fun p => 1 / (p : ℝ)) (2 * r) PS +
        ((PS.powerset.filter (fun T => T.card ≤ 2 * r)).card : ℝ) := by
  rw [card_filter]; push_cast
  calc ∑ n ∈ Finset.Icc 1 Y, (if ∀ p ∈ PS, ¬ p ∣ n then (1 : ℝ) else 0)
      ≤ ∑ n ∈ Finset.Icc 1 Y, ∑ T ∈ PS.powerset, (if T.card ≤ 2 * r then (-1 : ℝ) ^ T.card else 0) *
        (if (∏ p ∈ T, p) ∣ n then 1 else 0) := sum_le_sum fun n _ => pointwise_bonf PS hPS r n
    _ = ∑ T ∈ PS.powerset, (if T.card ≤ 2 * r then (-1 : ℝ) ^ T.card else 0) *
        ((Y / ∏ p ∈ T, p : ℕ) : ℝ) := by
        rw [sum_comm]
        apply sum_congr rfl; intro T _
        rw [← mul_sum, sum_boole]
        congr 2
        have hI : Finset.Icc 1 Y = Ioc 0 Y := by ext; simp only [Finset.mem_Icc, mem_Ioc]; omega
        rw [hI, Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ T ∈ PS.powerset, ((Y : ℝ) * (if T.card ≤ 2 * r then (-1 : ℝ) ^ T.card *
          ∏ p ∈ T, (1 / (p : ℝ)) else 0) + (if T.card ≤ 2 * r then 1 else 0)) := by
        apply sum_le_sum; intro T hT
        have hd : 0 < ∏ p ∈ T, p :=
          prod_pos fun p hp => (hPS p (mem_powerset.mp hT hp)).pos
        have hprod : ∏ p ∈ T, (1 / (p : ℝ)) = 1 / ((∏ p ∈ T, p : ℕ) : ℝ) := by
          push_cast; rw [prod_div_distrib, prod_const_one]
        split_ifs with h
        · rw [hprod]
          have h1 := Nat.cast_div_le (α := ℝ) (m := Y) (n := ∏ p ∈ T, p)
          have h2 := nat_div_ge' Y (∏ p ∈ T, p) hd
          have e : (Y : ℝ) * (1 / ((∏ p ∈ T, p : ℕ) : ℝ)) = (Y : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
            ring
          rcases neg_one_pow_eq_or ℝ T.card with h3 | h3
          · rw [h3]; simp only [one_mul]; linarith
          · rw [h3]; simp only [neg_one_mul, mul_neg]; linarith
        · simp
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_boole]
        unfold Fr
        simp

lemma powerset_count (PS : Finset ℕ) (r : ℕ) :
    ((PS.powerset.filter (fun T => T.card ≤ 2 * r)).card : ℝ) ≤ ((PS.card : ℝ) + 1) ^ (2 * r) := by
  have hsub : PS.powerset.filter (fun T => T.card ≤ 2 * r) ⊆
      (range (2 * r + 1)).biUnion (fun m => PS.powersetCard m) := by
    intro T hT
    simp only [mem_filter, mem_powerset] at hT
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨T.card, by omega, hT.1, rfl⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  simp only [card_powersetCard] at h1
  have h2 : ∑ m ∈ range (2 * r + 1), PS.card.choose m ≤
      ∑ m ∈ range (2 * r + 1), PS.card ^ m * 1 ^ (2 * r - m) * (2 * r).choose m := by
    apply sum_le_sum; intro m hm
    rw [one_pow, mul_one]
    have := Nat.choose_le_pow PS.card m
    have h3 : 1 ≤ (2 * r).choose m := Nat.choose_pos (by simp at hm; omega)
    nlinarith
  have h3 := add_pow PS.card 1 (2 * r)
  simp only [Nat.cast_id] at h3
  rw [← h3] at h2
  exact_mod_cast h1.trans h2

/-! ## A crude Mertens bound -/

lemma block_bound (m : ℕ) (hm : 1 ≤ m) :
    ∑ p ∈ (Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime, (1 / (p : ℝ)) ≤ 4 / m := by
  set B := (Ioc (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
  have hprod : ∏ p ∈ B, p ≤ 4 ^ (2 ^ (m + 1)) := by
    refine le_trans ?_ (primorial_le_four_pow (2 ^ (m + 1)))
    unfold primorial
    apply prod_le_prod_of_subset_of_one_le'
    · intro p hp
      simp only [B, mem_filter, mem_Ioc] at hp
      simp only [mem_filter, mem_range]
      exact ⟨by omega, hp.2⟩
    · intro p hp _
      exact (mem_filter.mp hp).2.one_lt.le
  have hlow : (2 ^ m) ^ B.card ≤ ∏ p ∈ B, p :=
    pow_card_le_prod B _ _ fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  have hcard : m * B.card ≤ 2 ^ (m + 2) := by
    have h := hlow.trans hprod
    rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at h
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h
    rw [show 2 ^ (m + 2) = 2 * 2 ^ (m + 1) by ring]
    linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  calc ∑ p ∈ B, (1 / (p : ℝ)) ≤ ∑ _p ∈ B, (1 / (2 : ℝ) ^ m) := by
        apply sum_le_sum; intro p hp
        have : (2 : ℝ) ^ m < p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
        exact one_div_le_one_div_of_le h2m this.le
    _ = B.card / 2 ^ m := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 / m := by
        rw [div_le_div_iff₀ h2m hmr]
        have : ((m * B.card : ℕ) : ℝ) ≤ ((2 ^ (m + 2) : ℕ) : ℝ) := by exact_mod_cast hcard
        push_cast at this
        nlinarith [pow_succ (2 : ℝ) m, pow_succ (2 : ℝ) (m + 1)]

lemma mertens_crude (M : ℕ) :
    ∑ p ∈ (Finset.Icc 1 (2 ^ (M + 1))).filter Nat.Prime, (1 / (p : ℝ)) ≤ 1 + 4 * harmonic M := by
  induction M with
  | zero =>
    have : (Finset.Icc 1 (2 ^ (0 + 1))).filter Nat.Prime = {2} := by decide
    rw [this]; simp; norm_num
  | succ M ih =>
    have hsplit : (Finset.Icc 1 (2 ^ (M + 1 + 1))).filter Nat.Prime =
        (Finset.Icc 1 (2 ^ (M + 1))).filter Nat.Prime ∪
          (Ioc (2 ^ (M + 1)) (2 ^ (M + 1 + 1))).filter Nat.Prime := by
      rw [← filter_union]
      congr 1
      ext n; simp only [mem_union, Finset.mem_Icc, mem_Ioc]
      have : 2 ^ (M + 1) ≤ 2 ^ (M + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ 2 ^ (M + 1) := Nat.one_le_two_pow
      omega
    have hdisj : Disjoint ((Finset.Icc 1 (2 ^ (M + 1))).filter Nat.Prime)
        ((Ioc (2 ^ (M + 1)) (2 ^ (M + 1 + 1))).filter Nat.Prime) := by
      apply disjoint_filter_filter
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_Icc, mem_Ioc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]
    have hb := block_bound (M + 1) (by omega)
    rw [harmonic_succ]
    push_cast at hb ⊢
    have : (4 : ℝ) / (M + 1) = 4 * (M + 1 : ℝ)⁻¹ := by ring
    linarith


/-! ## Analytic inequalities -/

lemma exp_neg_two_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-2 * x) ≤ 1 - x := by
  have h2 := Real.add_one_le_exp (2 * x)
  have h3 : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ h3]
  nlinarith

lemma prod_ge_exp (PS : Finset ℕ) (hP : ∀ p ∈ PS, 2 ≤ p) :
    Real.exp (-2 * ∑ p ∈ PS, (1 / (p : ℝ))) ≤ ∏ p ∈ PS, (1 - 1 / (p : ℝ)) := by
  rw [mul_sum, Real.exp_sum]
  apply prod_le_prod (fun p _ => (Real.exp_pos _).le)
  intro p hp
  have : (2 : ℝ) ≤ p := by exact_mod_cast hP p hp
  apply exp_neg_two_le
  · positivity
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma tail_le (L : ℝ) (n : ℕ) (hn : 1 ≤ n) (hL0 : 0 ≤ L) (hL : L ≤ n / Real.exp 3) :
    L ^ n / n.factorial ≤ Real.exp (-2 * L) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have he3 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  have hLn : L / n ≤ Real.exp (-3) := by
    rw [div_le_iff₀ hnr, Real.exp_neg]
    rw [le_div_iff₀ (Real.exp_pos 3)] at hL
    rw [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 3)]; linarith
  have h1 : (L / n) ^ n ≤ Real.exp (-3 * n) := by
    calc (L / n) ^ n ≤ Real.exp (-3) ^ n := pow_le_pow_left₀ (by positivity) hLn n
      _ = Real.exp (-3 * n) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (n : ℝ) ^ n / n.factorial ≤ Real.exp n := Real.pow_div_factorial_le_exp (n : ℝ) hnr.le n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have e : L ^ n / n.factorial = (L / n) ^ n * ((n : ℝ) ^ n / n.factorial) := by
    rw [div_pow]; field_simp
  have hLle : L ≤ n := by
    calc L ≤ n / Real.exp 3 := hL
      _ ≤ n := div_le_self hnr.le he3
  calc L ^ n / n.factorial = (L / n) ^ n * ((n : ℝ) ^ n / n.factorial) := e
    _ ≤ Real.exp (-3 * n) * Real.exp n :=
        mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (-2 * n) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-2 * L) := Real.exp_le_exp.mpr (by linarith)

/-! ## The fundamental lemma -/

set_option maxHeartbeats 4000000 in
theorem brun_bound :
    ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y → ∀ P Q : ℕ, 2 ≤ P → P ≤ Q → Real.log Q ^ 2 ≤ Real.log Y →
      (((Finset.Icc 1 Y).filter (fun n => ∀ p ∈ Finset.Icc P Q, p.Prime → ¬ p ∣ n)).card : ℝ) ≤
        2 * Y * ∏ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 - 1 / (p : ℝ)) +
          (Y : ℝ) ^ ((3 : ℝ) / 4) := by
  refine ⟨⌈Real.exp (10 ^ 16)⌉₊, ?_⟩
  intro Y hY P Q hP hPQ hlog
  have hYr : Real.exp (10 ^ 16) ≤ Y := (Nat.ceil_le.mp hY)
  have hY0 : (0 : ℝ) < Y := lt_of_lt_of_le (Real.exp_pos _) hYr
  set ℓ := Real.log Y with hℓdef
  have hℓ : (10 : ℝ) ^ 16 ≤ ℓ := by
    rw [hℓdef, ← Real.log_exp (10 ^ 16)]
    exact Real.log_le_log (Real.exp_pos _) hYr
  set s := Real.sqrt ℓ with hsdef
  have hs : (10 : ℝ) ^ 8 ≤ s := by
    rw [hsdef]; apply Real.le_sqrt_of_sq_le; nlinarith
  have hss : s ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hlogQ : Real.log Q ≤ s := by
    rw [hsdef]; exact Real.le_sqrt_of_sq_le hlog
  -- the truncation level
  set k := ⌊s / 4⌋₊ with hkdef
  have hk1 : (k : ℝ) ≤ s / 4 := Nat.floor_le (by positivity)
  have hk2 : s / 4 - 1 < k := by
    have := Nat.lt_floor_add_one (s / 4); rw [← hkdef] at this; linarith
  -- the primes
  set PS := (Finset.Icc P Q).filter Nat.Prime with hPSdef
  have hPSp : ∀ p ∈ PS, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hPS2 : ∀ p ∈ PS, 2 ≤ p := fun p hp => (hPSp p hp).two_le
  set x : ℕ → ℝ := fun p => 1 / (p : ℝ) with hxdef
  have hx01 : ∀ p ∈ PS, 0 ≤ x p ∧ x p ≤ 1 := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast hPS2 p hp
    constructor
    · simp only [hxdef]; positivity
    · simp only [hxdef]; rw [div_le_one (by linarith)]; linarith
  set L := ∑ p ∈ PS, x p with hLdef
  have hL0 : 0 ≤ L := sum_nonneg fun p hp => (hx01 p hp).1
  set PiP := ∏ p ∈ PS, (1 - x p) with hPidef
  -- the sifted set
  have hfil : (Finset.Icc 1 Y).filter (fun n => ∀ p ∈ Finset.Icc P Q, p.Prime → ¬ p ∣ n) =
      (Finset.Icc 1 Y).filter (fun n => ∀ p ∈ PS, ¬ p ∣ n) := by
    apply filter_congr; intro n _
    simp only [hPSdef, mem_filter]
    constructor
    · intro h p hp; exact h p hp.1 hp.2
    · intro h p hp hpp; exact h p ⟨hp, hpp⟩
  rw [hfil]
  have hcount := count_le PS hPSp k Y
  have hpc := powerset_count PS k
  -- Bonferroni
  have hbon := (bonferroni x PS hx01 (2 * k))
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at hbon
  have hEr := Er_le x PS (fun p hp => (hx01 p hp).1) (2 * k + 1)
  -- the crude Mertens bound
  set M := Nat.log 2 Q with hMdef
  have hLM : L ≤ 1 + 4 * harmonic M := by
    refine le_trans ?_ (mertens_crude M)
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hp' := mem_filter.mp hp
      have h1 := Finset.mem_Icc.mp hp'.1
      have h2 : Q < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by norm_num) Q
      exact mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp'.2⟩
    · intro p _ _; simp only [hxdef]; positivity
  have hH := harmonic_le_one_add_log M
  have hM2s : (M : ℝ) ≤ 2 * s := by
    have h1 : 2 ^ M ≤ Q := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 : ℕ) : ℝ) ^ M ≤ (Q : ℝ) := by exact_mod_cast h1
    have h3 : (M : ℝ) * Real.log 2 ≤ Real.log Q := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
    have h4 := Real.log_two_gt_d9
    nlinarith
  have hlogM : Real.log M ≤ Real.log (2 * s) := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h]; simp; exact Real.log_nonneg (by linarith)
    · exact Real.log_le_log (by exact_mod_cast h) hM2s
  have hlog2s : Real.log (2 * s) ≤ 2 * Real.sqrt (2 * s) := by
    have := Real.log_le_rpow_div (x := 2 * s) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this; linarith
  have hsqrt : Real.sqrt (2 * s) ≤ s / 1000 := by
    rw [show s / 1000 = Real.sqrt ((s / 1000) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt; nlinarith
  have hLs : L ≤ 5 + s / 125 := by
    nlinarith
  have he3 : Real.exp 3 < 21 := by
    have := Real.exp_one_lt_d9
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    have h0 := Real.exp_pos 1
    nlinarith
  have hLn : L ≤ ((2 * k + 1 : ℕ) : ℝ) / Real.exp 3 := by
    rw [le_div_iff₀ (Real.exp_pos 3)]
    push_cast
    nlinarith
  have htail := tail_le L (2 * k + 1) (by omega) hL0 hLn
  have hPi := prod_ge_exp PS hPS2
  -- the error term
  have hcardPS : (PS.card : ℝ) ≤ Q := by
    have h1 : PS.card ≤ (Finset.Icc P Q).card := card_filter_le _ _
    rw [Nat.card_Icc] at h1
    exact_mod_cast (show PS.card ≤ Q by omega)
  have herr : ((PS.card : ℝ) + 1) ^ (2 * k) ≤ (Y : ℝ) ^ ((3 : ℝ) / 4) := by
    have hc0 : (0 : ℝ) < (PS.card : ℝ) + 1 := by positivity
    have hlogc : Real.log ((PS.card : ℝ) + 1) ≤ 1 + s := by
      have h1 : Real.log ((PS.card : ℝ) + 1) ≤ Real.log (2 * Q) :=
        Real.log_le_log hc0 (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have := Real.log_two_lt_d9
      linarith
    have hlogc0 : 0 ≤ Real.log ((PS.card : ℝ) + 1) := Real.log_nonneg (by linarith)
    rw [← Real.exp_log (pow_pos hc0 _), Real.log_pow, Real.rpow_def_of_pos hY0]
    apply Real.exp_le_exp.mpr
    push_cast
    have h2k : (2 * (k : ℝ)) ≤ s / 2 := by linarith
    calc 2 * (k : ℝ) * Real.log ((PS.card : ℝ) + 1) ≤ s / 2 * (1 + s) :=
          mul_le_mul h2k hlogc hlogc0 (by positivity)
      _ ≤ ℓ * (3 / 4) := by nlinarith
  -- assemble
  have hFr : Fr x (2 * k) PS ≤ PiP + PiP := by
    have h1 := hbon.2
    have h2 : Er x (2 * k + 1) PS ≤ PiP := by
      refine hEr.trans (le_trans htail ?_)
      exact hPi
    linarith
  calc (((Finset.Icc 1 Y).filter (fun n => ∀ p ∈ PS, ¬ p ∣ n)).card : ℝ)
      ≤ Y * Fr x (2 * k) PS + ((PS.powerset.filter (fun T => T.card ≤ 2 * k)).card : ℝ) := hcount
    _ ≤ Y * (PiP + PiP) + (Y : ℝ) ^ ((3 : ℝ) / 4) := by
        gcongr
        exact hpc.trans herr
    _ = 2 * Y * PiP + (Y : ℝ) ^ ((3 : ℝ) / 4) := by ring

end OMA.BrunSieve

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  OMA.BrunSieve.brun_bound
