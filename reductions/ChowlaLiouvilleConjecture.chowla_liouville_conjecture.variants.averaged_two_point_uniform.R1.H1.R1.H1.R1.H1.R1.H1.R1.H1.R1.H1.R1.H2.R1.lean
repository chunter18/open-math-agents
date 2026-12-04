import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @chunter18

/-!
# Proposition 1 of Matomäki–Radziwiłł for `λχ`: isolating the Vinogradov–Korobov input

* `H1` collects everything that needs a Vinogradov–Korobov zero-free region: Lemma 11 of
  Matomäki–Radziwiłł (Halász inequality for primes) and a lower bound for
  `Re ∑_{y<p≤z} χ(p) p^{-1-iu}` in the range `y ≥ exp((log(|u|+3))^{17/20})`.
* `H2` is the classical remainder: Proposition 1 for every multiplicative `f` with `|f| ≤ 1`
  satisfying the corresponding prime-sum condition, conditional on Lemma 11.
* `main` checks that `f = λχ` is multiplicative and bounded, with `f(p) = -χ(p)`, so `H1`(b)
  is exactly the prime-sum condition of `H2`, and feeds `H1`(a) into the premise of `H2`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset Filter
open scoped Topology

/-- The Vinogradov–Korobov input: (a) Matomäki–Radziwiłł's Lemma 11 (the Halász inequality for
primes, with the saving `exp(-log P/(log T)^{17/20})`, weaker than the stated `2/3 + ε`), and (b) for
each Dirichlet character `χ`, `Re ∑_{y<p≤z} χ(p) p^{-1-iu}` is bounded below once
`y ≥ exp((log(|u|+3))^{17/20})`. For `|u| ≥ 1` this is the prime number theorem for `L(s,χ)` with
the Vinogradov–Korobov error term (the main term is `≪ 1/(|u| log y)`); for `|u| ≤ 1` it is
classical. -/
def H1 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T → ∀ P : ℕ, 2 ≤ P → ∀ c : ℕ → ℂ, ∀ Ts : Finset ℝ,
    (∀ t ∈ Ts, |t| ≤ T) → (∀ t ∈ Ts, ∀ r ∈ Ts, t ≠ r → 1 ≤ |t - r|) →
    ∑ t ∈ Ts, ‖∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, c p * (p : ℂ) ^ (-(t * Complex.I))‖ ^ 2 ≤
      C * (P + Ts.card * P * Real.exp (-(Real.log P / Real.log T ^ ((17 : ℝ) / 20))) * Real.log T ^ 2) *
        ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, ‖c p‖ ^ 2 / Real.log P) ∧
  ∀ q : ℕ, 1 ≤ q → ∀ χ : DirichletCharacter ℂ q, ∃ K : ℝ, ∀ u y z : ℝ,
    Real.exp (Real.log (|u| + 3) ^ ((17 : ℝ) / 20)) ≤ y → y ≤ z →
    -K ≤ (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime,
      χ (p : ZMod q) * (p : ℂ) ^ (-(1 + u * Complex.I))).re

/-- Matomäki–Radziwiłł's Proposition 1 for complex multiplicative `|f| ≤ 1`, given Lemma 11 (the
first premise, the same statement as `H1`(a)), and assuming
`Re ∑_{y<p≤z} f(p) p^{-1-iu} ≤ K` for `y ≥ exp((log(|u|+3))^{17/20})`.

Why it holds: MR's argument uses realness of `f` only through Lemma 2 in the Halász step for
`R_{v,H}` (§8.3), which is applied, via Lemma 5, to `f g_𝒥` with `g_𝒥` killing the primes in a
union `U` of sieving intervals. For `|u| ≤ X²`,
`D(f g_𝒥, p^{iu}; X)² = log log X - Re ∑_{p ≤ X, p ∉ U} f(p) p^{-1-iu} + O(1)`.
The primes below `y₀ = exp((log(|u|+3))^{17/20})` contribute at most `(17/20) log log X + O(1)`
trivially, and above `y₀` the complement of `U` is at most `J + 1` intervals, each contributing
at most `K`. Since `J ≤ log log X/(2 log log Q₁)`, this gives
`D(f g_𝒥, p^{iu}; X)² ≥ (1/10) log log X` once `Q₁` is large, for every `|u| ≤ X²`, small `u`
included; so Halász gives the saving at every height and a fixed `T₀` suffices. -/
def H2 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T → ∀ P : ℕ, 2 ≤ P → ∀ c : ℕ → ℂ, ∀ Ts : Finset ℝ,
    (∀ t ∈ Ts, |t| ≤ T) → (∀ t ∈ Ts, ∀ r ∈ Ts, t ≠ r → 1 ≤ |t - r|) →
    ∑ t ∈ Ts, ‖∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, c p * (p : ℂ) ^ (-(t * Complex.I))‖ ^ 2 ≤
      C * (P + Ts.card * P * Real.exp (-(Real.log P / Real.log T ^ ((17 : ℝ) / 20))) * Real.log T ^ 2) *
        ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, ‖c p‖ ^ 2 / Real.log P) →
  ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n, Nat.Coprime m n → f (m * n) = f m * f n) → (∀ n, ‖f n‖ ≤ 1) →
  (∃ K : ℝ, ∀ u y z : ℝ, Real.exp (Real.log (|u| + 3) ^ ((17 : ℝ) / 20)) ≤ y → y ≤ z →
    (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, f p * (p : ℂ) ^ (-(1 + u * Complex.I))).re ≤ K) →
  ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∃ h₀ : ℕ, ∀ᶠ Y : ℕ in atTop, ∀ h : ℕ, h₀ ≤ h → h ≤ Y →
    ∃ I : List (ℕ × ℕ), (∀ pr ∈ I, 2 ≤ pr.1 ∧ pr.1 ≤ pr.2 ∧ 2 * Real.log pr.2 ^ 2 ≤ Real.log Y) ∧
      (I.length : ℝ) ≤ Real.log Y ∧
      (I.map (fun pr => ∏ p ∈ (Finset.Icc pr.1 pr.2).filter Nat.Prime, (1 - 1 / (p : ℝ)))).sum ≤ ε ∧
      ∀ X : ℕ, Real.sqrt Y ≤ X → X ≤ Y → ∀ T : ℝ, T₀ ≤ T →
        ∫ t in T₀..T,
          (‖∑ m ∈ Finset.Icc X (4 * X), (if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m)
              then f m else 0) * (m : ℂ) ^ (-(1 + t * Complex.I))‖ ^ 2 +
           ‖∑ m ∈ Finset.Icc X (4 * X), (if (∀ pr ∈ I, ∃ p ∈ Finset.Icc pr.1 pr.2, p.Prime ∧ p ∣ m)
              then f m else 0) * (m : ℂ) ^ (-(1 - t * Complex.I))‖ ^ 2) ≤ ε * (T * h / X + 1)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hVK hP q hq χ ε hε
  obtain ⟨hL11, hNP⟩ := hVK
  set f : ℕ → ℂ := fun m => (ArithmeticFunction.liouville m : ℂ) * χ (m : ZMod q) with hf
  have hf1 : f 1 = 1 := by
    simp [hf, ArithmeticFunction.liouville_apply_one]
  have hfmul : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n _
    simp only [hf, ArithmeticFunction.liouville_apply_mul, Nat.cast_mul, map_mul, Int.cast_mul]
    ring
  have hfnorm : ∀ n, ‖f n‖ ≤ 1 := by
    intro n
    simp only [hf]
    rw [norm_mul]
    have h1 : ‖(ArithmeticFunction.liouville n : ℂ)‖ ≤ 1 := by
      by_cases hn : n = 0
      · simp [hn]
      · simp [ArithmeticFunction.liouville_apply hn]
    calc _ ≤ 1 * 1 := mul_le_mul h1 (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hfp : ∀ p : ℕ, p.Prime → f p = -χ (p : ZMod q) := by
    intro p hp
    simp [hf, ArithmeticFunction.liouville_apply hp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hp]
  obtain ⟨K, hK⟩ := hNP q hq χ
  have hfNP : ∃ K : ℝ, ∀ u y z : ℝ, Real.exp (Real.log (|u| + 3) ^ ((17 : ℝ) / 20)) ≤ y → y ≤ z →
      (∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, f p * (p : ℂ) ^ (-(1 + u * Complex.I))).re ≤ K := by
    refine ⟨K, fun u y z hy hyz => ?_⟩
    have e : ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, f p * (p : ℂ) ^ (-(1 + u * Complex.I)) =
        -∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime,
          χ (p : ZMod q) * (p : ℂ) ^ (-(1 + u * Complex.I)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      rw [hfp p (Finset.mem_filter.mp hp).2]; ring
    rw [e, Complex.neg_re]
    linarith [hK u y z hy hyz]
  exact hP hL11 f hf1 hfmul hfnorm hfNP ε hε

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
