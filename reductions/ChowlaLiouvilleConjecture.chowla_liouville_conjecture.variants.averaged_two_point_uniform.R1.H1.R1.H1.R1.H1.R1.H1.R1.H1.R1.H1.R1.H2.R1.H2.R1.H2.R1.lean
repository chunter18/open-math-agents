import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @chunter18

/-!
# The `𝒯`-part of Proposition 1, level by level (Matomäki–Radziwiłł §8.1–8.2)

With `c_k(t)` the condition (21) of the paper at level `k` (all subdivided prime polynomials
`Q_{v,H_k}` over `[P_k, Q_k]` satisfy `|Q_{v,H_k}(1+it)| ≤ e^{-α_k v/H_k}`, where
`H_k = k² e^{L/24}` and `α_k = 1/4 - (1 + 1/(2k))/20`):

* `H1`: the mean square of the sieved Dirichlet polynomial over `{c_1}` (§8.1: Lemma 12 and the
  mean value theorem).
* `H2`: the mean square over `{c_j ∧ ¬c_{j-1}}` for `2 ≤ j ≤ J` is `≤ ε (T/X + 1)/j²` (§8.2:
  Lemma 12 and Lemma 13; the Lemma 12 errors `1/H_j + 1/P_j` have the same shape).

`main`: off the exceptional set `E` the condition `c_J` holds (`E` uses the same `H_J` and
polynomials with the threshold `e^{-v/(5H_J)}`, and `α_J ≤ 1/5`); the minimal `j` with `c_j`
puts `t` into one of the sets above. The sets are closed, and summing `1/j²` finishes.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset Filter Real MeasureTheory
open scoped Topology ComplexConjugate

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

private lemma C_meas (B : ℕ → Prop) (r : ℕ → ℝ) (φ : ℕ → ℝ → ℂ) (hφ : ∀ v, Continuous (φ v)) :
    MeasurableSet {t : ℝ | ∀ v : ℕ, B v → ‖φ v t‖ ≤ r v} := by
  have : {t : ℝ | ∀ v : ℕ, B v → ‖φ v t‖ ≤ r v} =
      ⋂ v : ℕ, ({_t : ℝ | ¬ B v} ∪ {t : ℝ | ‖φ v t‖ ≤ r v}) := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union]
    exact forall_congr' fun v => imp_iff_not_or
  rw [this]
  exact MeasurableSet.iInter fun v => (MeasurableSet.const _).union
    (measurableSet_le (hφ v).norm.measurable measurable_const)

private lemma ind_ii (g : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S) (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (S.indicator g) volume a b :=
  ⟨(hg.intervalIntegrable a b).1.indicator hS, (hg.intervalIntegrable a b).2.indicator hS⟩

private lemma inv_sq_sum (n : ℕ) : ∑ j ∈ Finset.Icc 2 n, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 := by
  have key : ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.Icc 2 n, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 - 1 / n := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; norm_num
      · rw [Finset.sum_Icc_succ_top (by omega)]
        have := ih hk
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / k - 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have := key n hn
    have : (0 : ℝ) ≤ 1 / n := by positivity
    linarith

private lemma minimal_level (c : ℕ → Prop) (J : ℕ) (hJ : 1 ≤ J) (hcJ : c J) :
    c 1 ∨ ∃ j ∈ Finset.Icc 2 J, c j ∧ ¬ c (j - 1) := by
  classical
  have hex : ∃ k, 1 ≤ k ∧ c k := ⟨J, hJ, hcJ⟩
  set k := Nat.find hex with hk
  have hk1 : 1 ≤ k ∧ c k := Nat.find_spec hex
  have hkJ : k ≤ J := Nat.find_min' hex ⟨hJ, hcJ⟩
  by_cases h1 : k = 1
  · left; rw [← h1]; exact hk1.2
  · right
    refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, hkJ⟩, hk1.2, fun hc => ?_⟩
    have := Nat.find_min hex (show k - 1 < k by omega)
    exact this ⟨by omega, hc⟩

private lemma level_split (g : ℝ → ℝ) (hg0 : ∀ t, 0 ≤ g t) (hgc : Continuous g) (E : Set ℝ)
    (c : ℕ → ℝ → Prop) (hE : MeasurableSet E) (hc : ∀ k, MeasurableSet {t | c k t})
    (J : ℕ) (hJ : 1 ≤ J) (hcov : ∀ t, t ∉ E → c J t) (a b B1 B2 : ℝ) (hab : a ≤ b)
    (h1 : ∫ t in a..b, Set.indicator {t | c 1 t} g t ≤ B1)
    (h2 : ∀ j : ℕ, 2 ≤ j → j ≤ J →
      ∫ t in a..b, Set.indicator {t | c j t ∧ ¬ c (j - 1) t} g t ≤ B2 / (j : ℝ) ^ 2)
    (hB2 : 0 ≤ B2) : ∫ t in a..b, Eᶜ.indicator g t ≤ B1 + B2 := by
  set S1 : Set ℝ := {t | c 1 t} with hS1d
  set S : ℕ → Set ℝ := fun j => {t | c j t ∧ ¬ c (j - 1) t} with hSd
  have hS1 : MeasurableSet S1 := hc 1
  have hS : ∀ j, MeasurableSet (S j) := fun j => (hc j).inter (hc (j - 1)).compl
  have hpt : ∀ t, Eᶜ.indicator g t ≤ S1.indicator g t + ∑ j ∈ Finset.Icc 2 J, (S j).indicator g t := by
    intro t
    have hnn : ∀ j ∈ Finset.Icc 2 J, 0 ≤ (S j).indicator g t :=
      fun j _ => Set.indicator_nonneg (fun t _ => hg0 t) t
    have hs0 : 0 ≤ ∑ j ∈ Finset.Icc 2 J, (S j).indicator g t := Finset.sum_nonneg hnn
    have h10 : 0 ≤ S1.indicator g t := Set.indicator_nonneg (fun t _ => hg0 t) t
    by_cases ht : t ∈ E
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht)]; linarith
    · rw [Set.indicator_of_mem (Set.mem_compl ht)]
      rcases minimal_level (fun k => c k t) J hJ (hcov t ht) with h | ⟨j, hj, hjS⟩
      · rw [Set.indicator_of_mem (show t ∈ S1 from h)]; linarith
      · have := Finset.single_le_sum hnn hj
        rw [Set.indicator_of_mem (show t ∈ S j from hjS)] at this; linarith
  have hiE := ind_ii g Eᶜ hE.compl hgc a b
  have hi1 := ind_ii g S1 hS1 hgc a b
  have hiS : ∀ j ∈ Finset.Icc 2 J, IntervalIntegrable ((S j).indicator g) volume a b :=
    fun j _ => ind_ii g (S j) (hS j) hgc a b
  have hsumI : IntervalIntegrable (fun t => ∑ j ∈ Finset.Icc 2 J, (S j).indicator g t) volume a b := by
    have := IntervalIntegrable.sum (Finset.Icc 2 J) hiS
    have e : (fun t => ∑ j ∈ Finset.Icc 2 J, (S j).indicator g t) = ∑ j ∈ Finset.Icc 2 J, (S j).indicator g := by
      funext t; simp [Finset.sum_apply]
    rw [e]; exact this
  calc ∫ t in a..b, Eᶜ.indicator g t
      ≤ ∫ t in a..b, (S1.indicator g t + ∑ j ∈ Finset.Icc 2 J, (S j).indicator g t) :=
        intervalIntegral.integral_mono_on hab hiE (hi1.add hsumI) (fun t _ => hpt t)
    _ = (∫ t in a..b, S1.indicator g t) + ∑ j ∈ Finset.Icc 2 J, ∫ t in a..b, (S j).indicator g t := by
        rw [intervalIntegral.integral_add hi1 hsumI, intervalIntegral.integral_finset_sum hiS]
    _ ≤ B1 + ∑ j ∈ Finset.Icc 2 J, B2 * (1 / (j : ℝ) ^ 2) := by
        apply add_le_add h1
        apply Finset.sum_le_sum; intro j hj
        have := h2 j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
        rw [mul_one_div]; exact this
    _ ≤ B1 + B2 := by
        rw [← Finset.mul_sum]
        have := inv_sq_sum J
        nlinarith

private lemma alpha_le (J : ℕ) (hJ : 1 ≤ J) (L v : ℝ) (hv : 0 ≤ v) :
    -(v / (5 * ((J : ℝ) ^ 2 * exp (L / 24)))) ≤
      -((1 / 4 - (1 + 1 / (2 * (J : ℝ))) / 20) * v / ((J : ℝ) ^ 2 * exp (L / 24))) := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hH : 0 < (J : ℝ) ^ 2 * exp (L / 24) := by positivity
  have ha : 1 / 4 - (1 + 1 / (2 * (J : ℝ))) / 20 ≤ 1 / 5 := by
    have : 0 ≤ 1 / (2 * (J : ℝ)) := by positivity
    linarith
  rw [neg_le_neg_iff, div_le_div_iff₀ hH (by positivity)]
  have := mul_le_mul_of_nonneg_right ha hv
  nlinarith

/-- Level 1 (Matomäki–Radziwiłł §8.1): the mean square over the set where (21) holds at level 1. -/
def H1 : Prop :=
  ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n, Nat.Coprime m n → f (m * n) = f m * f n) → (∀ n, ‖f n‖ ≤ 1) →
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ᶠ Y : ℕ in atTop,
    let I : List (ℕ × ℕ) := ((List.range' 1 Y).map fun j : ℕ =>
      (⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊, ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊)).filter
        (fun pr => 2 * log pr.2 ^ 2 ≤ log Y)
    let c : ℕ → ℝ → Prop := fun k t => ∀ v : ℕ, (v : ℝ) ≤ k ^ 2 * exp (L / 24) *
        log ⌊exp ((k : ℝ) ^ (4 * k + 2) * L ^ (2 * k))⌋₊ →
      ‖∑ p ∈ (Finset.Icc ⌊exp ((k : ℝ) ^ (4 * k) * L ^ (2 * k - 1))⌋₊
          ⌊exp ((k : ℝ) ^ (4 * k + 2) * L ^ (2 * k))⌋₊).filter (fun p : ℕ => p.Prime ∧
            exp (v / (k ^ 2 * exp (L / 24))) ≤ p ∧ (p : ℝ) < exp ((v + 1) / (k ^ 2 * exp (L / 24)))),
        f p * (p : ℂ) ^ (-(1 + t * Complex.I))‖ ≤
        exp (-((1 / 4 - (1 + 1 / (2 * k)) / 20) * v / (k ^ 2 * exp (L / 24))))
    ∀ X : ℕ, sqrt Y ≤ X → X ≤ Y → ∀ T : ℝ, 1 ≤ T →
      ∫ t in (1 : ℝ)..T, Set.indicator {t : ℝ | c 1 t} (fun t : ℝ =>
        ‖∑ m ∈ Finset.Icc X (4 * X), (if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m)
          then f m else 0) * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t ≤ ε * (T * exp (L ^ 2) / X + 1)

/-- Level `j ≥ 2` (Matomäki–Radziwiłł §8.2): the mean square over the set where (21) holds at
level `j` but not at level `j - 1`. -/
def H2 : Prop :=
  ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n, Nat.Coprime m n → f (m * n) = f m * f n) → (∀ n, ‖f n‖ ≤ 1) →
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ᶠ Y : ℕ in atTop,
    let I : List (ℕ × ℕ) := ((List.range' 1 Y).map fun j : ℕ =>
      (⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊, ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊)).filter
        (fun pr => 2 * log pr.2 ^ 2 ≤ log Y)
    let c : ℕ → ℝ → Prop := fun k t => ∀ v : ℕ, (v : ℝ) ≤ k ^ 2 * exp (L / 24) *
        log ⌊exp ((k : ℝ) ^ (4 * k + 2) * L ^ (2 * k))⌋₊ →
      ‖∑ p ∈ (Finset.Icc ⌊exp ((k : ℝ) ^ (4 * k) * L ^ (2 * k - 1))⌋₊
          ⌊exp ((k : ℝ) ^ (4 * k + 2) * L ^ (2 * k))⌋₊).filter (fun p : ℕ => p.Prime ∧
            exp (v / (k ^ 2 * exp (L / 24))) ≤ p ∧ (p : ℝ) < exp ((v + 1) / (k ^ 2 * exp (L / 24)))),
        f p * (p : ℂ) ^ (-(1 + t * Complex.I))‖ ≤
        exp (-((1 / 4 - (1 + 1 / (2 * k)) / 20) * v / (k ^ 2 * exp (L / 24))))
    ∀ X : ℕ, sqrt Y ≤ X → X ≤ Y → ∀ T : ℝ, 1 ≤ T → ∀ j : ℕ, 2 ≤ j → j ≤ I.length →
      ∫ t in (1 : ℝ)..T, Set.indicator {t : ℝ | c j t ∧ ¬ c (j - 1) t} (fun t : ℝ =>
        ‖∑ m ∈ Finset.Icc X (4 * X), (if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m)
          then f m else 0) * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t ≤ ε * (T / X + 1) / j ^ 2

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hT1 hT2 f hf1 hfm hfb ε hε
  obtain ⟨L1, h1⟩ := hT1 f hf1 hfm hfb (ε / 2) (by positivity)
  obtain ⟨L2, h2⟩ := hT2 f hf1 hfm hfb (ε / 2) (by positivity)
  refine ⟨max L1 L2, fun L hL => ?_⟩
  have hlogY : Tendsto (fun Y : ℕ => log (Y : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1 L (le_trans (le_max_left _ _) hL), h2 L (le_trans (le_max_right _ _) hL),
    hlogY.eventually_ge_atTop (2 * log ⌊exp ((1 : ℝ) ^ (4 * 1 + 2) * L ^ (2 * 1))⌋₊ ^ 2),
    eventually_ge_atTop 1] with Y k1 k2 hY1 hYge
  dsimp only
  intro X hX1 hX2 T hT
  have q1 := k1 X hX1 hX2 T hT
  have q2 := k2 X hX1 hX2 T hT
  -- J ≥ 1
  have hJ1 : 1 ≤ (List.filter (fun pr : ℕ × ℕ => decide (2 * log (pr.2 : ℝ) ^ 2 ≤ log (Y : ℝ)))
      (List.map (fun j : ℕ => (⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊,
        ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊)) (List.range' 1 Y))).length := by
    apply List.length_pos_of_mem (a := (⌊exp (((1 : ℕ) : ℝ) ^ (4 * 1) * L ^ (2 * 1 - 1))⌋₊,
        ⌊exp (((1 : ℕ) : ℝ) ^ (4 * 1 + 2) * L ^ (2 * 1))⌋₊))
    rw [List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨1, List.mem_range'_1.mpr ⟨le_rfl, by omega⟩, rfl⟩, ?_⟩
    simpa using hY1
  have hB2 : 0 ≤ ε / 2 * (T / X + 1) := by
    have : (0 : ℝ) ≤ T := by linarith
    positivity
  refine le_trans (level_split _ ?_ ((poly_cont _ _).norm.pow 2) _ _
    ?_ ?_ _ hJ1 ?_ 1 T _ _ hT q1 q2 hB2) ?_
  · exact fun t => sq_nonneg _
  · exact E_meas _ _ _ (fun v => poly_cont _ _)
  · intro k
    beta_reduce
    exact C_meas _ _ _ (fun v => poly_cont _ _)
  · intro t ht
    beta_reduce
    intro v hv
    by_contra hne
    push Not at hne
    apply ht
    refine ⟨v, hv, lt_of_le_of_lt ?_ hne⟩
    apply Real.exp_le_exp.mpr
    exact alpha_le _ hJ1 L _ (Nat.cast_nonneg _)
  · have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
    have hT0 : (0 : ℝ) ≤ T := by linarith
    have he : 1 ≤ exp (L ^ 2) := Real.one_le_exp (sq_nonneg L)
    have : T / X ≤ T * exp (L ^ 2) / X :=
      div_le_div_of_nonneg_right (by nlinarith) hX0
    nlinarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
