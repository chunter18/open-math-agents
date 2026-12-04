import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1
-- Credit: @chunter18

/-!
Matomäki–Radziwiłł along arithmetic progressions, split into its two arithmetic inputs.

* `H1` is the comparison form: short progression sums `∑_{j<J} λ(s+x+jq)` are close in mean square
  to `J` times the long average of `λ` on the residue class of `s+x` mod `q`, taken over
  `n ≤ 6N`. This is the Matomäki–Radziwiłł–Tao short-interval theorem for `λχ` (Dirichlet
  characters mod divisors of `q`), with the main term kept explicit.
* `H2` says `λ` has mean zero in every arithmetic progression. This is the prime number theorem
  in progressions for `λ`: `L(λχ,s) = L(2s,χ²)/L(s,χ)` and `L(s,χ) ≠ 0` on `Re s = 1`.
* `main`: `(u+v)² ≤ 2u² + 2v²`, with `v = J·(class average)`, which `H2` makes uniformly small
  over the `q` residue classes.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1

open Finset Filter
open scoped Topology

/-- Average of `λ` over the residue class of `c` mod `q` among `n ≤ M`, normalised per element. -/
private noncomputable def avgAP (q c M : ℕ) : ℝ :=
  (q : ℝ) / M * ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n % q = c % q),
    (ArithmeticFunction.liouville n : ℝ)

/-- Matomäki–Radziwiłł along arithmetic progressions, comparison form: short progression sums are
close to `J` times the long average of `λ` on the same residue class. -/
def H1 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ J : ℕ, J₀ ≤ J → J * J ≤ N → ∀ s : ℕ, s ≤ 4 * N →
      (∑ x ∈ range N, (∑ j ∈ range J,
        (ArithmeticFunction.liouville (s + x + j * q) : ℝ) - J * ((q : ℝ) / (6 * N : ℕ) * ∑ n ∈ (Finset.Icc 1 (6 * N)).filter (fun n => n % q = (s + x) % q), (ArithmeticFunction.liouville n : ℝ))) ^ 2) ≤
        ε * (J : ℝ) ^ 2 * N

/-- The Liouville function has mean zero in every arithmetic progression. -/
def H2 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ c : ℕ,
    Tendsto (fun M : ℕ => (1 / (M : ℝ)) * ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n % q = c % q),
      (ArithmeticFunction.liouville n : ℝ)) atTop (𝓝 0)

private lemma avgAP_mod (q c M : ℕ) : avgAP q c M = avgAP q (c % q) M := by
  unfold avgAP; simp [Nat.mod_mod]

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q hq ε hε
  obtain ⟨J₀, hJ₀⟩ := h1 q hq (ε / 4) (by positivity)
  refine ⟨J₀, ?_⟩
  -- uniform smallness of the class averages at scale 6N
  have hsmall : ∀ c ∈ range q, ∀ᶠ N : ℕ in atTop, |avgAP q c (6 * N)| ^ 2 ≤ ε / 4 := by
    intro c _
    have ht := h2 q hq c
    have ht6 : Tendsto (fun N : ℕ => (q : ℝ) * ((1 / ((6 * N : ℕ) : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 (6 * N)).filter (fun n => n % q = c % q),
          (ArithmeticFunction.liouville n : ℝ))) atTop (𝓝 0) := by
      have := (ht.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 6)))
      simpa using this.const_mul (q : ℝ)
    have hδ : (0 : ℝ) < Real.sqrt (ε / 4) := Real.sqrt_pos.2 (by positivity)
    filter_upwards [(Metric.tendsto_nhds.1 ht6) _ hδ] with N hN
    rw [Real.dist_eq, sub_zero] at hN
    have e : avgAP q c (6 * N) = (q : ℝ) * ((1 / ((6 * N : ℕ) : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 (6 * N)).filter (fun n => n % q = c % q),
          (ArithmeticFunction.liouville n : ℝ)) := by
      unfold avgAP; ring
    rw [e]
    have h0 : 0 ≤ |(q : ℝ) * ((1 / ((6 * N : ℕ) : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 (6 * N)).filter (fun n => n % q = c % q),
          (ArithmeticFunction.liouville n : ℝ))| := abs_nonneg _
    calc _ ≤ Real.sqrt (ε / 4) ^ 2 := pow_le_pow_left₀ h0 hN.le 2
      _ = ε / 4 := Real.sq_sqrt (by positivity)
  have hall := (Filter.eventually_all_finset (range q)).2 hsmall
  filter_upwards [hJ₀, hall] with N hN hA
  intro J hJ hJJ s hs
  have hpt : ∀ x ∈ range N,
      (∑ j ∈ range J, (ArithmeticFunction.liouville (s + x + j * q) : ℝ)) ^ 2 ≤
        2 * (∑ j ∈ range J, (ArithmeticFunction.liouville (s + x + j * q) : ℝ) -
          J * avgAP q (s + x) (6 * N)) ^ 2 + 2 * ((J : ℝ) ^ 2 * (ε / 4)) := by
    intro x _
    set u := ∑ j ∈ range J, (ArithmeticFunction.liouville (s + x + j * q) : ℝ) -
      J * avgAP q (s + x) (6 * N)
    set v := (J : ℝ) * avgAP q (s + x) (6 * N)
    have hv : v ^ 2 ≤ (J : ℝ) ^ 2 * (ε / 4) := by
      have hc : (s + x) % q ∈ range q := Finset.mem_range.2 (Nat.mod_lt _ (by omega))
      have := hA _ hc
      rw [← avgAP_mod] at this
      rw [mul_pow, ← sq_abs (avgAP q (s + x) (6 * N))]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have : (∑ j ∈ range J, (ArithmeticFunction.liouville (s + x + j * q) : ℝ)) = u + v := by
      simp only [u, v]; ring
    rw [this]
    nlinarith [sq_nonneg (u - v)]
  calc _ ≤ ∑ x ∈ range N, (2 * (∑ j ∈ range J, (ArithmeticFunction.liouville (s + x + j * q) : ℝ) -
          J * avgAP q (s + x) (6 * N)) ^ 2 + 2 * ((J : ℝ) ^ 2 * (ε / 4))) := Finset.sum_le_sum hpt
    _ = 2 * (∑ x ∈ range N, (∑ j ∈ range J, (ArithmeticFunction.liouville (s + x + j * q) : ℝ) -
          J * avgAP q (s + x) (6 * N)) ^ 2) + N * (2 * ((J : ℝ) ^ 2 * (ε / 4))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_range, nsmul_eq_mul]
    _ ≤ 2 * (ε / 4 * (J : ℝ) ^ 2 * N) + N * (2 * ((J : ℝ) ^ 2 * (ε / 4))) := by
        gcongr
        simpa [avgAP] using hN J hJ hJJ s hs
    _ = ε * (J : ℝ) ^ 2 * N := by ring

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1
