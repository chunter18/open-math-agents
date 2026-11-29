import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R3 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3
-- Credit: @chunter18

/-!
# Odd-order Chowla from the dilation relation and scale invariance

Write `A_c(N) = (1/N) ∑_{n ≤ N} λ(n) ∏_{i<k} λ(n + c g_i)` for the Cesàro correlation of `k + 1`
values of the Liouville function with the shifts dilated by `c`. The step asks `A_1(N) → 0`
for every `k ≥ 2` and every strictly increasing tuple of positive shifts `g`.

For logarithmic averages the odd-order case (`k` even) is a theorem of Tao and Teräväinen
(J. Théor. Nombres Bordeaux 30 (2018)). Logarithmic averages are automatically invariant under
rescaling the scale, and that is what lets the dilation relation `λ(pm) = -λ(m)` close the
argument. This reduction isolates exactly that: for an odd number of points the step follows
from two statements at every scale and one known theorem.

* `H2` (dilation input): for every prime `p`, the correlation with shifts `p g` restricted to
  multiples of `p` carries a `1/p` share of the total. Tao–Teräväinen (Algebra & Number Theory 13
  (2019)) obtain an averaged-over-`p` analogue at almost all scales by entropy decrement.
* `H3` (scale invariance): `A_c(hN) - A_c(N) → 0` for every fixed `c, h ≥ 1`. This is the
  property that logarithmic averages have for free. It is what separates Cesàro from logarithmic
  averages here.
* `H4` (known): if the dilated correlations converge along a subsequence, `A_a(N_j) → f(a)` for
  every `a ≥ 1`, then `f` is orthogonal to `λ`: `(1/R) ∑_{a ≤ R} λ(a) f(a) → 0`. By the
  Furstenberg correspondence (the shift on `{-1,0,1}^ℤ` with a weak-* limit of the empirical
  measures along `[1, N_j]`), `f(a) = ∫ F ∏ T^{a g_i} F dμ` is a multiple correlation sequence
  with linear iterates. Writing `F` as a difference of indicators, it is a finite sum of sequences
  `μ(T^{p_1(a)} A_1 ∩ … ∩ T^{p_r(a)} A_r)`. By A. Leibman, *Nilsequences, null-sequences, and
  multiple correlation sequences*, ETDS 35 (2015), Theorem 0.1 (arbitrary invertible systems, no
  ergodicity), each is a nilsequence (a uniform limit of basic nilsequences) plus a sequence
  tending to zero in uniform density. B. Green and T. Tao, *The Möbius function is strongly
  orthogonal to nilsequences*, Annals of Math. 175 (2012), Theorem 1.1 and Section 6 (for `λ`),
  give orthogonality of `λ` to basic nilsequences (after the standard reduction to connected
  groups and polynomial orbits, and orthogonality to periodic sequences), hence to their uniform
  limits. The null part is negligible by Cauchy–Schwarz.

`H1` is the even-order case, which this route does not touch.

`main` proves:
1. the exact identity `∑_{n ≤ pM, p ∣ n} λ(n) ∏ λ(n + p c g_i) = -∑_{m ≤ M} λ(m) ∏ λ(m + c g_i)`
   for `k` even; with `H2` and `H3` it gives `A_{pc}(M) + A_c(M) → 0` at the same scale;
2. if `A_1(N) ↛ 0`, a subsequence `N_j` with `|A_1(N_j)| ≥ ε` and, by compactness of
   `[-1,1]^ℕ`, a further subsequence along which `A_a(N_j) → f(a)` for every `a`;
3. `f(pc) = -f(c)` for every prime `p`, hence `f(a) = λ(a) f(1)` by induction on the prime
   factorization;
4. by `H4`, `f(1) = (1/R) ∑_{a ≤ R} λ(a)² f(1) → 0`, contradicting `|f(1)| ≥ ε`.

So, given the dilation relation at every scale, odd-order Cesàro Chowla is equivalent to the
asymptotic scale invariance `H3` of the Cesàro correlations. The model `f_d(a) = λ(a) φ(d a)`,
which satisfies the dilation relation exactly, is excluded once `φ` is scale invariant.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R3

open Filter Topology

/-- Chowla's conjecture for an even number `k + 1 ≥ 4` of points (not addressed here). -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ))
      atTop (𝓝 0)

/-- Dilation input at every scale: for an odd number of points and every prime `p`, the
correlation with shifts `p g` restricted to `n ≡ 0 (mod p)` carries a `1/p` share. -/
def H2 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ p : ℕ, p.Prime →
    Tendsto
      (fun M : ℕ ↦
        (∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) / ((p * M : ℕ) : ℝ) -
        (∑ n ∈ Finset.Icc 1 (p * M),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) /
          ((p : ℝ) * ((p * M : ℕ) : ℝ)))
      atTop (𝓝 0)


/-- Asymptotic scale invariance of the dilated Cesàro correlations, for an odd number of points. -/
def H3 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ c h : ℕ, 1 ≤ c → 1 ≤ h →
    Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 (h * N),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / ((h * N : ℕ) : ℝ) -
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / (N : ℝ))
      atTop (𝓝 0)

/-- Subsequential limits of the dilated Cesàro correlations are orthogonal to `λ` (Furstenberg
correspondence, Leibman 2015, Green–Tao 2012). -/
def H4 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ f : ℕ → ℝ,
    (∀ a : ℕ, 1 ≤ a → Tendsto
      (fun j : ℕ ↦
        (∑ n ∈ Finset.Icc 1 (φ j),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + a * g i) : ℝ)) / ((φ j : ℕ) : ℝ))
      atTop (𝓝 (f a))) →
    Tendsto
      (fun R : ℕ ↦ (∑ a ∈ Finset.Icc 1 R, (ArithmeticFunction.liouville a : ℝ) * f a) / (R : ℝ))
      atTop (𝓝 0)

/-- `λ(p m) = -λ(m)` for a prime `p`. -/
lemma liouville_prime_mul {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (ArithmeticFunction.liouville (p * m) : ℝ) = -(ArithmeticFunction.liouville m : ℝ) := by
  rw [ArithmeticFunction.liouville_apply_mul,
    ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp]
  push_cast
  ring

/-- `|λ(n)| ≤ 1`. -/
lemma abs_liouville_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ArithmeticFunction.liouville_apply hn.ne']
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]

/-- Each term of a correlation sum has absolute value at most `1`. -/
lemma abs_term_le_one {k : ℕ} (s : Fin k → ℕ) (n : ℕ) :
    |(ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + s i) : ℝ)| ≤ 1 := by
  rw [abs_mul, Finset.abs_prod]
  have h1 := abs_liouville_le_one n
  have h2 : ∏ i : Fin k, |(ArithmeticFunction.liouville (n + s i) : ℝ)| ≤ 1 :=
    Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => abs_liouville_le_one _)
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one
    _ = 1 := one_mul 1

/-- Partial sums of a sequence bounded by `1` grow by at most `1` per step. -/
lemma abs_sum_Icc_sub_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (N d : ℕ) :
    |∑ n ∈ Finset.Icc 1 (N + d), f n - ∑ n ∈ Finset.Icc 1 N, f n| ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega)]
    calc |∑ n ∈ Finset.Icc 1 (N + d), f n + f (N + d + 1) - ∑ n ∈ Finset.Icc 1 N, f n|
        = |(∑ n ∈ Finset.Icc 1 (N + d), f n - ∑ n ∈ Finset.Icc 1 N, f n) + f (N + d + 1)| := by
          ring_nf
      _ ≤ |∑ n ∈ Finset.Icc 1 (N + d), f n - ∑ n ∈ Finset.Icc 1 N, f n| + |f (N + d + 1)| :=
          abs_add_le _ _
      _ ≤ d + 1 := add_le_add ih (hf _)
      _ = ((d + 1 : ℕ) : ℝ) := by push_cast; ring


/-- The exact dilation identity for an odd number of points. -/
lemma dilation_identity {k : ℕ} (hk : Even k) (s : Fin k → ℕ) {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n),
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * s i) : ℝ) =
      -∑ m ∈ Finset.Icc 1 M,
        (ArithmeticFunction.liouville m : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (m + s i) : ℝ) := by
  have hset : (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n) =
      (Finset.Icc 1 M).map ⟨(p * ·), mul_right_injective₀ hp.ne_zero⟩ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at h1
        · exact hm
      · exact Nat.le_of_mul_le_mul_left h2 hp.pos
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero (by omega)),
        Nat.mul_le_mul_left p h2⟩, dvd_mul_right p m⟩
  rw [hset, Finset.sum_map, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Function.Embedding.coeFn_mk]
  have hprod : ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + p * s i) : ℝ) =
      ∏ i : Fin k, (ArithmeticFunction.liouville (m + s i) : ℝ) := by
    simp_rw [← mul_add, liouville_prime_mul hp]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hk.neg_one_pow, one_mul]
  rw [hprod, liouville_prime_mul hp]
  ring


/-- `λ(n) ^ 2 = 1` for `n ≠ 0`. -/
lemma liouville_sq {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.liouville n : ℝ) * (ArithmeticFunction.liouville n : ℝ) = 1 := by
  rw [ArithmeticFunction.liouville_apply hn]
  push_cast
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num


theorem main : H1 → H2 → H3 → H4 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1.H3 := by
  intro heven hdil hscale horth k hk g hg hpos
  rcases Nat.even_or_odd k with hke | hko
  swap
  · have hk3 : 3 ≤ k := by
      obtain ⟨m, rfl⟩ := hko
      omega
    exact heven k hk3 hko g hg hpos
  -- an odd number `k + 1` of points
  set A : ℕ → ℕ → ℝ := fun c N => (∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / (N : ℝ) with hA
  have hsm : ∀ c : ℕ, 0 < c → StrictMono (fun i => c * g i) :=
    fun c hc i j hij => Nat.mul_lt_mul_of_pos_left (hg hij) hc
  have hps : ∀ c : ℕ, 0 < c → ∀ i, 0 < c * g i := fun c hc i => Nat.mul_pos hc (hpos i)
  -- `|A_c(N)| ≤ 1`
  have hAbd : ∀ c N, |A c N| ≤ 1 := by
    intro c N
    have hS := abs_sum_Icc_sub_le (fun n => (ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ))
      (fun n => abs_term_le_one _ n) 0 N
    simp only [zero_add, Finset.Icc_self, Finset.sum_singleton] at hS
    simp only [hA]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      rw [abs_div, abs_of_pos hNr, div_le_one hNr]
      have h0 : (ArithmeticFunction.liouville 0 : ℝ) = 0 := by simp
      simpa [Finset.Icc_self, h0] using hS
  -- step 1: `A_{pc}(pM) + A_c(M) → 0`
  have L2 : ∀ c : ℕ, 0 < c → ∀ p : ℕ, p.Prime →
      Tendsto (fun M : ℕ => A (p * c) (p * M) + A c M) atTop (𝓝 0) := by
    intro c hc p hp
    have h := hdil k hke (fun i => c * g i) (hsm c hc) (hps c hc) p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hval : ∀ M : ℕ, A (p * c) (p * M) + A c M = -(p : ℝ) *
        ((∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * (c * g i)) : ℝ)) /
              ((p * M : ℕ) : ℝ) -
        (∑ n ∈ Finset.Icc 1 (p * M),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * (c * g i)) : ℝ)) /
          ((p : ℝ) * ((p * M : ℕ) : ℝ))) := by
      intro M
      rw [dilation_identity hke (fun i => c * g i) hp M]
      simp only [hA, mul_assoc]
      push_cast
      field_simp
      ring
    have hlim := h.const_mul (-(p : ℝ))
    rw [mul_zero] at hlim
    exact hlim.congr (fun M => (hval M).symm)
  -- with scale invariance: `A_{pc}(M) + A_c(M) → 0` at the same scale
  have L3 : ∀ c : ℕ, 0 < c → ∀ p : ℕ, p.Prime →
      Tendsto (fun M : ℕ => A (p * c) M + A c M) atTop (𝓝 0) := by
    intro c hc p hp
    have hs := hscale k hke g hg hpos (p * c) p (Nat.mul_pos hp.pos hc) hp.one_lt.le
    have hs' : Tendsto (fun M : ℕ => A (p * c) (p * M) - A (p * c) M) atTop (𝓝 0) := by
      refine hs.congr (fun M => ?_)
      simp only [hA]
    have := (L2 c hc p hp).sub hs'
    rw [sub_zero] at this
    refine this.congr (fun M => ?_)
    ring
  -- suppose `A_1(N) ↛ 0`
  have htarget : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ) = A 1 N := by
    intro N
    simp only [hA, one_mul]
  simp_rw [htarget]
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfr : ∃ᶠ N in atTop, ε ≤ |A 1 N| := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hd⟩ := hfreq N
    exact ⟨n, hn, by simpa [Real.dist_eq] using hd⟩
  obtain ⟨ψ, hψ, hψε⟩ := Filter.extraction_of_frequently_atTop hfr
  -- compactness of `[-1,1]^ℕ`
  set u : ℕ → (ℕ → ℝ) := fun j a => A a (ψ j) with hu
  have hK : IsCompact (Set.univ.pi (fun _ : ℕ => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hmem : ∀ j, u j ∈ Set.univ.pi (fun _ : ℕ => Set.Icc (-1 : ℝ) 1) := by
    intro j
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro a
    exact abs_le.mp (hAbd a (ψ j))
  obtain ⟨f, -, φ', hφ', hlim⟩ := hK.tendsto_subseq hmem
  have hcoord : ∀ a, Tendsto (fun j => A a (ψ (φ' j))) atTop (𝓝 (f a)) := by
    intro a
    exact (tendsto_pi_nhds.mp hlim) a
  set φ := ψ ∘ φ' with hφ
  have hφmono : StrictMono φ := hψ.comp hφ'
  have hφtop : Tendsto φ atTop atTop := hφmono.tendsto_atTop
  -- `f(pc) = -f(c)`
  have hfp : ∀ c : ℕ, 0 < c → ∀ p : ℕ, p.Prime → f (p * c) = -f c := by
    intro c hc p hp
    have h1 := (L3 c hc p hp).comp hφtop
    have h2 := (hcoord (p * c)).add (hcoord c)
    have := tendsto_nhds_unique h2 h1
    linarith
  -- `f(a) = λ(a) f(1)`
  have hfa : ∀ a : ℕ, 1 ≤ a → f a = (ArithmeticFunction.liouville a : ℝ) * f 1 := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha
      by_cases ha1 : a = 1
      · subst ha1
        simp [ArithmeticFunction.liouville_apply_one]
      have hp := Nat.minFac_prime ha1
      set p := a.minFac with hp_def
      set a' := a / p with ha'_def
      have hpa : a = p * a' := (Nat.mul_div_cancel' (Nat.minFac_dvd a)).symm
      have ha'pos : 0 < a' := by
        rcases Nat.eq_zero_or_pos a' with h0 | h0
        · rw [h0, mul_zero] at hpa; omega
        · exact h0
      have ha'lt : a' < a := by
        rw [hpa]
        exact lt_mul_left ha'pos hp.one_lt
      rw [hpa, hfp a' ha'pos p hp, ih a' ha'lt ha'pos, liouville_prime_mul hp]
      ring
  -- orthogonality forces `f(1) = 0`
  have horth' := horth k hke g hg hpos φ hφmono f (fun a _ => by
    have := hcoord a
    simpa [hA, hφ] using this)
  have hconst : ∀ R : ℕ, 1 ≤ R →
      (∑ a ∈ Finset.Icc 1 R, (ArithmeticFunction.liouville a : ℝ) * f a) / (R : ℝ) = f 1 := by
    intro R hR
    have : ∑ a ∈ Finset.Icc 1 R, (ArithmeticFunction.liouville a : ℝ) * f a =
        ∑ a ∈ Finset.Icc 1 R, f 1 := by
      apply Finset.sum_congr rfl
      intro a ha
      have ha1 := (Finset.mem_Icc.mp ha).1
      rw [hfa a ha1, ← mul_assoc, liouville_sq (by omega), one_mul]
    rw [this, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hRr : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
    rw [show R + 1 - 1 = R by omega]
    field_simp
  have hf1 : f 1 = 0 := by
    have hev : (fun R : ℕ => (∑ a ∈ Finset.Icc 1 R,
        (ArithmeticFunction.liouville a : ℝ) * f a) / (R : ℝ)) =ᶠ[atTop] fun _ => f 1 := by
      filter_upwards [eventually_ge_atTop 1] with R hR
      exact hconst R hR
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) horth'
  -- but `|A_1(ψ(φ' j))| ≥ ε` and `A_1(ψ(φ' j)) → f(1) = 0`
  have h1 := hcoord 1
  rw [hf1] at h1
  have habs := (continuous_abs.tendsto 0).comp h1
  simp only [abs_zero, Function.comp_def] at habs
  have hge : ∀ j, ε ≤ |A 1 (ψ (φ' j))| := fun j => hψε (φ' j)
  have := ge_of_tendsto' habs hge
  linarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R3
