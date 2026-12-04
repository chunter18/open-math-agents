import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @chunter18

/-!
# Proposition 1 for non-pretentious `f`: the sets `𝒯_j` and the exceptional set `𝒰`

The parameters are fixed explicitly so that the two halves of Matomäki–Radziwiłł §8 share them:
`η = 1/20`, one real parameter `L` with `log P₁ = L`, `log Q₁ = L²`, intervals
`[P_j, Q_j] = [⌊exp(j^{4j} L^{2j-1})⌋, ⌊exp(j^{4j+2} L^{2j})⌋]` for the `j ≤ Y` with
`2 (log Q_j)² ≤ log Y`, and the exceptional set `E` defined at the last level `J`.

* `H1`: sieve density of the intervals (Mertens).
* `H2`: the mean square over `[1, T] \ E` (Matomäki–Radziwiłł §8.1–8.2).
* `H3`: the mean square over `E` (Matomäki–Radziwiłł §8.3), given Lemma 11 and the prime-sum
  condition.

`main`: take `L` above all thresholds (for `f` and for `conj ∘ f`, which handles the `1 - it`
term since `|A_f(1 - it)| = |A_{conj ∘ f}(1 + it)|`), `T₀ = 1`, `h₀ = ⌈e^{L²}⌉`; check the interval
constraints (`log Q_j ≥ j` bounds the number of intervals), and split `[1, T]` along the
measurable set `E`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Finset Filter Real MeasureTheory
open scoped Topology ComplexConjugate

private lemma cpow_conj_nat (p : ℕ) (z : ℂ) : (p : ℂ) ^ (conj z) = conj ((p : ℂ) ^ z) := by
  rw [Complex.cpow_conj _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)]
  simp

private lemma conj_poly (S : Finset ℕ) (c : ℕ → ℂ) (s : ℂ) :
    ∑ p ∈ S, conj (c p) * (p : ℂ) ^ (conj s) = conj (∑ p ∈ S, c p * (p : ℂ) ^ s) := by
  rw [map_sum]; apply Finset.sum_congr rfl; intro p _
  rw [map_mul, cpow_conj_nat]

private lemma exp_conj (u : ℝ) : (-(1 + (u : ℂ) * Complex.I)) = conj (-(1 - (u : ℂ) * Complex.I)) := by
  simp [map_sub, Complex.conj_ofReal]; ring

private lemma exp_conj' (u : ℝ) : (-(1 + (u : ℂ) * Complex.I)) = conj (-(1 + ((-u : ℝ) : ℂ) * Complex.I)) := by
  simp [map_neg, Complex.conj_ofReal]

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

private lemma combine (g : ℝ → ℝ) (E : Set ℝ) (hE : MeasurableSet E) (hg : Continuous g)
    (a b B : ℝ) (h1 : ∫ t in a..b, Set.indicator Eᶜ g t ≤ B) (h2 : ∫ t in a..b, Set.indicator E g t ≤ B) :
    ∫ t in a..b, g t ≤ 2 * B := by
  have hi := hg.intervalIntegrable (μ := volume) a b
  have i1 : IntervalIntegrable (Set.indicator Eᶜ g) volume a b := ⟨hi.1.indicator hE.compl, hi.2.indicator hE.compl⟩
  have i2 : IntervalIntegrable (Set.indicator E g) volume a b := ⟨hi.1.indicator hE, hi.2.indicator hE⟩
  have e : ∫ t in a..b, g t = (∫ t in a..b, Set.indicator Eᶜ g t) + ∫ t in a..b, Set.indicator E g t := by
    rw [← intervalIntegral.integral_add i1 i2]
    congr 1; funext t
    by_cases ht : t ∈ E
    · simp [Set.indicator_of_mem ht, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht)]
    · simp [Set.indicator_of_notMem ht, Set.indicator_of_mem (Set.mem_compl ht)]
  rw [e]; linarith

private lemma E_meas (C : ℝ) (d : ℕ → ℝ) (φ : ℕ → ℝ → ℂ) (hφ : ∀ v, Continuous (φ v)) :
    MeasurableSet {t : ℝ | ∃ v : ℕ, (v : ℝ) ≤ C ∧ d v < ‖φ v t‖} := by
  have : {t : ℝ | ∃ v : ℕ, (v : ℝ) ≤ C ∧ d v < ‖φ v t‖} =
      ⋃ v : ℕ, ({_t : ℝ | (v : ℝ) ≤ C} ∩ {t : ℝ | d v < ‖φ v t‖}) := by
    ext t; simp
  rw [this]
  exact MeasurableSet.iUnion fun v => (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (hφ v).norm.measurable)

private lemma sum_filter_le {α : Type*} (l : List α) (q : α → Bool) (g : α → ℝ)
    (hg : ∀ a ∈ l, 0 ≤ g a) : ((l.filter q).map g).sum ≤ (l.map g).sum := by
  apply List.Sublist.sum_le_sum ((List.filter_sublist).map g)
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact hg a ha

private lemma conj_swap (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℂ) (t : ℝ) :
    ‖∑ m ∈ S, (if P m then f m else 0) * (m : ℂ) ^ (-(1 - t * Complex.I))‖ =
      ‖∑ m ∈ S, (if P m then conj (f m) else 0) * (m : ℂ) ^ (-(1 + t * Complex.I))‖ := by
  have e : ∀ m, (if P m then conj (f m) else 0) = conj (if P m then f m else 0) := by
    intro m; split_ifs <;> simp
  rw [exp_conj t]
  simp_rw [e]
  rw [conj_poly S (fun m => if P m then f m else 0), Complex.norm_conj]

private lemma int_add_cont (g1 g2 : ℝ → ℝ) (h1 : Continuous g1) (h2 : Continuous g2) (a b : ℝ) :
    ∫ t in a..b, (g1 t + g2 t) = (∫ t in a..b, g1 t) + ∫ t in a..b, g2 t :=
  intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)

private lemma floor_exp_ge (a : ℝ) (ha : 1 ≤ a) : Real.exp (a - 1) ≤ (⌊Real.exp a⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one (Real.exp a)
  have h2 : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h3 : 1 ≤ Real.exp (a - 1) := Real.one_le_exp (by linarith)
  have h4 := Real.exp_one_gt_d9
  nlinarith

/-- Sieve density: for the intervals `[P_j, Q_j] = [exp(j^{4j} L^{2j-1}), exp(j^{4j+2} L^{2j})]`
(Matomäki–Radziwiłł's choice (4) with `log P₁ = L`, `log Q₁ = L²`),
`∑_j ∏_{P_j ≤ p ≤ Q_j} (1 - 1/p) → 0` as `L → ∞`, uniformly in the number of intervals.
By Mertens' theorem the `j`-th product is `≍ log P_j / log Q_j = 1/(j² L)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ n : ℕ,
    ((List.range' 1 n).map fun j : ℕ => ∏ p ∈ (Finset.Icc ⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊
      ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))).sum ≤ ε

/-- The `𝒯`-part (Matomäki–Radziwiłł §8.1–8.2, from Lemmas 6, 12, 13 and Shiu's bound).
With the intervals of `H1` (those with `2 (log Q_j)² ≤ log Y`, `J` of them), `H = J² e^{L/24}`
and `E` the set of `t` where some `|∑_{P_J ≤ p ≤ Q_J, e^{v/H} ≤ p < e^{(v+1)/H}} f(p) p^{-1-it}|`
exceeds `e^{-v/(5H)}`, the mean square over `[1, T] \ E` of the Dirichlet polynomial of `f`
restricted to the sieved set is small. Off `E`, condition (21) of the paper holds at level `J`
(`α_J = 1/4 - (1/20)(1 + 1/(2J)) < 1/5`), so `t` lies in some `𝒯_j`; for `T > X` use the mean
value theorem. No non-pretentiousness is needed. -/
def H2 : Prop :=
  ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n, Nat.Coprime m n → f (m * n) = f m * f n) → (∀ n, ‖f n‖ ≤ 1) →
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ᶠ Y : ℕ in atTop,
    let I : List (ℕ × ℕ) := ((List.range' 1 Y).map fun j : ℕ =>
      (⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊, ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊)).filter
        (fun pr => 2 * log pr.2 ^ 2 ≤ log Y)
    let J : ℕ := I.length
    let H : ℝ := J ^ 2 * exp (L / 24)
    ∀ X : ℕ, sqrt Y ≤ X → X ≤ Y → ∀ T : ℝ, 1 ≤ T →
      ∫ t in (1 : ℝ)..T, Set.indicator {t : ℝ | ∃ v : ℕ, (v : ℝ) ≤ H * log ⌊exp ((J : ℝ) ^ (4 * J + 2) * L ^ (2 * J))⌋₊ ∧
          exp (-(v / (5 * H))) < ‖∑ p ∈ (Finset.Icc ⌊exp ((J : ℝ) ^ (4 * J) * L ^ (2 * J - 1))⌋₊
            ⌊exp ((J : ℝ) ^ (4 * J + 2) * L ^ (2 * J))⌋₊).filter
              (fun p : ℕ => p.Prime ∧ exp (v / H) ≤ p ∧ (p : ℝ) < exp ((v + 1) / H)),
            f p * (p : ℂ) ^ (-(1 + t * Complex.I))‖}ᶜ (fun t : ℝ =>
        ‖∑ m ∈ Finset.Icc X (4 * X), (if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m)
          then f m else 0) * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t ≤ ε * (T * exp (L ^ 2) / X + 1)

/-- The `𝒰`-part (Matomäki–Radziwiłł §8.3), given Lemma 11 (first premise, as in the parent)
and the prime-sum condition on `f`: the mean square over `E` (a superset of the paper's `𝒰`)
is small. Lemma 8 at level `J` bounds well-spaced subsets of `E` by `T^{2/5 + o(1)} X^{o(1)}`;
Lemma 9 handles the small values of the prime polynomial, Lemma 11 the large ones. The pointwise
Halász bound for `R_{v,H}` comes from Lemmas 3 and 5: by the parent's argument, the prime-sum
condition gives `D(f g_𝒥, p^{iu}; X)² ≥ (1/10) log log X` for `|u| ≤ X²`. -/
def H3 : Prop :=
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
    let J : ℕ := I.length
    let H : ℝ := J ^ 2 * exp (L / 24)
    ∀ X : ℕ, sqrt Y ≤ X → X ≤ Y → ∀ T : ℝ, 1 ≤ T →
      ∫ t in (1 : ℝ)..T, Set.indicator {t : ℝ | ∃ v : ℕ, (v : ℝ) ≤ H * log ⌊exp ((J : ℝ) ^ (4 * J + 2) * L ^ (2 * J))⌋₊ ∧
          exp (-(v / (5 * H))) < ‖∑ p ∈ (Finset.Icc ⌊exp ((J : ℝ) ^ (4 * J) * L ^ (2 * J - 1))⌋₊
            ⌊exp ((J : ℝ) ^ (4 * J + 2) * L ^ (2 * J))⌋₊).filter
              (fun p : ℕ => p.Prime ∧ exp (v / H) ≤ p ∧ (p : ℝ) < exp ((v + 1) / H)),
            f p * (p : ℂ) ^ (-(1 + t * Complex.I))‖} (fun t : ℝ =>
        ‖∑ m ∈ Finset.Icc X (4 * X), (if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m)
          then f m else 0) * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2) t ≤ ε * (T * exp (L ^ 2) / X + 1)

theorem main : H1 → H2 → H3 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hS hT hU hL11 f hf1 hfm hfb hNP ε hε
  have hfc1 : (fun n => conj (f n)) 1 = 1 := by simp [hf1]
  have hfcm : ∀ m n, Nat.Coprime m n →
      (fun n => conj (f n)) (m * n) = (fun n => conj (f n)) m * (fun n => conj (f n)) n := by
    intro m n h; simp [hfm m n h]
  have hfcb : ∀ n, ‖(fun n => conj (f n)) n‖ ≤ 1 := by intro n; simpa using hfb n
  have hfcNP : ∃ K : ℝ, ∀ u y z : ℝ, exp (log (|u| + 3) ^ ((17 : ℝ) / 20)) ≤ y → y ≤ z →
      (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime,
        (fun n => conj (f n)) p * (p : ℂ) ^ (-(1 + u * Complex.I))).re ≤ K := by
    obtain ⟨K, hK⟩ := hNP
    refine ⟨K, fun u y z hy hyz => ?_⟩
    have h := hK (-u) y z (by rwa [abs_neg]) hyz
    rw [exp_conj' u, conj_poly, Complex.conj_re]
    exact h
  obtain ⟨L1, hL1⟩ := hS ε hε
  obtain ⟨L2, hL2⟩ := hT f hf1 hfm hfb (ε / 4) (by positivity)
  obtain ⟨L3, hL3⟩ := hT (fun n => conj (f n)) hfc1 hfcm hfcb (ε / 4) (by positivity)
  obtain ⟨L4, hL4⟩ := hU hL11 f hf1 hfm hfb hNP (ε / 4) (by positivity)
  obtain ⟨L5, hL5⟩ := hU hL11 (fun n => conj (f n)) hfc1 hfcm hfcb hfcNP (ε / 4) (by positivity)
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = max (max (max L1 L2) (max L3 L4)) (max L5 2) := ⟨_, rfl⟩
  have hLa : L1 ≤ L ∧ L2 ≤ L ∧ L3 ≤ L ∧ L4 ≤ L ∧ L5 ≤ L ∧ 2 ≤ L := by
    subst hLdef; simp only [le_max_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨hLa1, hLa2, hLa3, hLa4, hLa5, hL2'⟩ := hLa
  refine ⟨1, le_rfl, ⌈exp (L ^ 2)⌉₊, ?_⟩
  filter_upwards [hL2 L hLa2, hL3 L hLa3, hL4 L hLa4, hL5 L hLa5, eventually_ge_atTop 2]
    with Y k2 k3 k4 k5 hY2
  intro h hh0 hhY
  have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hY2
  have hlogY : 0 ≤ log (Y : ℝ) := Real.log_nonneg (by linarith)
  -- facts about the exponents
  have ha1 : ∀ j : ℕ, 1 ≤ j → 1 ≤ (j : ℝ) ^ (4 * j) * L ^ (2 * j - 1) := by
    intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj') (one_le_pow₀ (by linarith))
  have ha12 : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ^ (4 * j) * L ^ (2 * j - 1) ≤ (j : ℝ) ^ (4 * j + 2) * L ^ (2 * j) := by
    intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact mul_le_mul (pow_le_pow_right₀ hj' (by omega)) (pow_le_pow_right₀ (by linarith) (by omega))
      (by positivity) (by positivity)
  have ha2 : ∀ j : ℕ, 1 ≤ j → (j : ℝ) + 1 ≤ (j : ℝ) ^ (4 * j + 2) * L ^ (2 * j) := by
    intro j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have b1 : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ (4 * j + 2) := pow_le_pow_right₀ hj' (by omega)
    have b2 : (2 : ℝ) ≤ L ^ (2 * j) := by
      calc (2 : ℝ) ≤ L := hL2'
        _ = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ (2 * j) := pow_le_pow_right₀ (by linarith) (by omega)
    have b3 : (j : ℝ) ^ 2 * 2 ≤ (j : ℝ) ^ (4 * j + 2) * L ^ (2 * j) :=
      mul_le_mul b1 b2 (by norm_num) (by positivity)
    nlinarith
  have hlogQ : ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ log (⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊ : ℝ) := by
    intro j hj
    have h1 := floor_exp_ge ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j)) (by linarith [ha2 j hj, (show (1 : ℝ) ≤ j by exact_mod_cast hj)])
    have h2 : (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) * L ^ (2 * j) - 1 := by linarith [ha2 j hj]
    have hpos : (0 : ℝ) < (⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊ : ℝ) :=
      lt_of_lt_of_le (Real.exp_pos _) h1
    rw [Real.le_log_iff_exp_le hpos]
    exact (Real.exp_le_exp.mpr h2).trans h1
  refine ⟨((List.range' 1 Y).map fun j : ℕ =>
      (⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊, ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊)).filter
        (fun pr => 2 * log pr.2 ^ 2 ≤ log Y), ?_, ?_, ?_, ?_⟩
  · intro pr hpr
    rw [List.mem_filter] at hpr
    obtain ⟨hmem, hcond⟩ := hpr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
    have hj1 : 1 ≤ j := (List.mem_range'_1.mp hj).1
    refine ⟨?_, ?_, of_decide_eq_true hcond⟩
    · apply Nat.le_floor
      have := Real.add_one_le_exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))
      have := ha1 j hj1
      push_cast; linarith
    · exact Nat.floor_le_floor (Real.exp_le_exp.mpr (ha12 j hj1))
  · rw [List.filter_map, List.length_map]
    set l' := (List.range' 1 Y).filter ((fun pr : ℕ × ℕ => decide (2 * log (pr.2 : ℝ) ^ 2 ≤ log Y)) ∘
      fun j : ℕ => (⌊exp ((j : ℝ) ^ (4 * j) * L ^ (2 * j - 1))⌋₊,
        ⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊)) with hl'
    have hnd : l'.Nodup := List.Nodup.filter _ List.nodup_range'
    have hsub : l'.toFinset ⊆ Finset.Icc 1 ⌊log (Y : ℝ)⌋₊ := by
      intro j hj
      rw [List.mem_toFinset, hl', List.mem_filter] at hj
      obtain ⟨hj, hc⟩ := hj
      have hj1 : 1 ≤ j := (List.mem_range'_1.mp hj).1
      have hc' := of_decide_eq_true hc
      simp only at hc'
      have hq := hlogQ j hj1
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hjj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith [(show (1 : ℝ) ≤ j by exact_mod_cast hj1)]
      have hq2 : (j : ℝ) ^ 2 ≤ log (⌊exp ((j : ℝ) ^ (4 * j + 2) * L ^ (2 * j))⌋₊ : ℝ) ^ 2 :=
        pow_le_pow_left₀ hj0 hq 2
      rw [Finset.mem_Icc]
      exact ⟨hj1, Nat.le_floor (by linarith)⟩
    calc (l'.length : ℝ) = (l'.toFinset.card : ℝ) := by rw [List.toFinset_card_of_nodup hnd]
      _ ≤ ((Finset.Icc 1 ⌊log (Y : ℝ)⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (⌊log (Y : ℝ)⌋₊ : ℝ) := by rw [Nat.card_Icc]; simp
      _ ≤ log Y := Nat.floor_le hlogY
  · refine le_trans (sum_filter_le _ _ _ ?_) ?_
    · intro pr _
      apply Finset.prod_nonneg; intro p hp
      have hp2 := (Finset.mem_filter.mp hp).2.two_le
      have : (1 : ℝ) / p ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ p by omega)
      linarith
    · rw [List.map_map]
      exact hL1 L hLa1 Y
  · intro X hX1 hX2 T hT
    have hX0 : (0 : ℝ) < X := lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) hX1
    have q2 := k2 X hX1 hX2 T hT
    have q3 := k3 X hX1 hX2 T hT
    have q4 := k4 X hX1 hX2 T hT
    have q5 := k5 X hX1 hX2 T hT
    have b1 := combine _ _ (by exact E_meas _ _ _ (fun v => poly_cont _ _))
      (by exact (poly_cont _ _).norm.pow 2) 1 T _ q2 q4
    have b2 := combine _ _ (by exact E_meas _ _ _ (fun v => poly_cont _ _))
      (by exact (poly_cont _ _).norm.pow 2) 1 T _ q3 q5
    rw [int_add_cont _ _ ?c1 ?c2]
    rotate_left
    · exact (poly_cont _ _).norm.pow 2
    · exact (poly_cont' _ _).norm.pow 2
    simp_rw [conj_swap]
    have hB : T * exp (L ^ 2) / X + 1 ≤ T * h / X + 1 := by
      have : exp (L ^ 2) ≤ (h : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hh0)
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ T))
        hX0.le
      linarith
    nlinarith [b1, b2, hB, hε]

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
