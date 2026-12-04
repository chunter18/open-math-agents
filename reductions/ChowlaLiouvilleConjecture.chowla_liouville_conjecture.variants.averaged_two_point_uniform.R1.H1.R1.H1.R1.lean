import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1
-- Credit: @chunter18

/-!
The major arcs reduce to Matomäki–Radziwiłł along arithmetic progressions.

* `H1` is the MR theorem along arithmetic progressions with a fixed modulus `q`, in mean square,
  uniformly for lengths `J₀ ≤ J ≤ √N` and starting points `s ≤ 4N`. It follows from the
  Matomäki–Radziwiłł method for `λχ` (Dirichlet characters mod `q`) together with the prime
  number theorem in progressions.
* `H2` is a deterministic decomposition for any sequence bounded by 1:
  - split `r < 2m` into `⌊2m/(qJ)⌋` blocks of length `qJ` plus a tail of length below `qJ`;
  - split each block into the residue classes `c mod q`;
  - inside a block, `e((a/q + β) r) = e(ac/q) e(β(kqJ + c)) e(βqj)`, and `|e(βqj) - 1| ≤ 2π|β|qJ`.
* `main` fixes `J` at least as large as the `H1` thresholds for all `q ≤ Q`. It then applies
  Cauchy–Schwarz over the at most `2m/J` pieces, uses `H1` on each piece, and absorbs the error
  `14QJ` into `m ≥ M`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1

open Finset Filter
open scoped Topology

/-- Matomäki–Radziwiłł along arithmetic progressions with fixed modulus. -/
def H1 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ᶠ N : ℕ in atTop,
    ∀ J : ℕ, J₀ ≤ J → J * J ≤ N → ∀ s : ℕ, s ≤ 4 * N →
      (∑ x ∈ range N, (∑ j ∈ range J,
        (ArithmeticFunction.liouville (s + x + j * q) : ℝ)) ^ 2) ≤ ε * (J : ℝ) ^ 2 * N

/-- Deterministic block decomposition of a twisted short sum. -/
def H2 : Prop :=
  ∀ (g : ℕ → ℝ), (∀ n, |g n| ≤ 1) → ∀ (m b q J x : ℕ) (a : ℤ) (β : ℝ), 0 < q → 0 < J →
    ‖∑ r ∈ range (2*m), (g (b+x+r+1) : ℂ) *
        Complex.exp ((2 * Real.pi * ((a : ℝ) / q + β) * r : ℝ) * Complex.I)‖ ≤
      (∑ k ∈ range (2*m / (q*J)), ∑ c ∈ range q,
          |∑ j ∈ range J, g (b+x+1+k*(q*J)+c+q*j)|) +
        4 * Real.pi * |β| * m * q * J + q * J

private lemma liou_abs (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]; norm_cast; simp

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1.H1 := by
  intro hmr hdec Q e he
  have hJ : ∀ q ∈ Finset.Icc 1 Q, ∃ J₀ : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ J : ℕ, J₀ ≤ J → J * J ≤ N → ∀ s : ℕ, s ≤ 4 * N →
        (∑ x ∈ range N, (∑ j ∈ range J,
          (ArithmeticFunction.liouville (s + x + j * q) : ℝ)) ^ 2) ≤ (e/16) * (J : ℝ) ^ 2 * N :=
    fun q hq => hmr q (Finset.mem_Icc.1 hq).1 (e/16) (by positivity)
  choose! J₀ hJ₀ using hJ
  set J : ℕ := (Finset.Icc 1 Q).sup J₀ + 1 with hJdef
  have hJpos : 0 < J := Nat.succ_pos _
  have hall := (Filter.eventually_all_finset (Finset.Icc 1 Q)).2 hJ₀
  set M : ℕ := max J (⌈784 * (Q : ℝ) ^ 2 * (J : ℝ) ^ 2 / e⌉₊ + 1) with hMdef
  refine ⟨M, ?_⟩
  filter_upwards [hall] with N hN
  intro m hm hm0 hmN b hb a q hq1 hqQ β hβ
  have hqI : q ∈ Finset.Icc 1 Q := Finset.mem_Icc.2 ⟨hq1, hqQ⟩
  have hq0 : 0 < q := hq1
  have hJm : J ≤ m := le_trans (le_max_left _ _) hm
  have hJJ : J * J ≤ N := le_trans (Nat.mul_le_mul hJm hJm) hmN
  have hJ0q : J₀ q ≤ J := le_trans (Finset.le_sup hqI) (Nat.le_succ _)
  have hmN' : m ≤ N := le_trans (Nat.le_mul_of_pos_right m hm0) hmN
  -- the index set and the pieces
  set K : ℕ := 2*m / (q*J) with hK
  set S : ℕ → ℕ → ℕ → ℝ := fun x k c =>
    ∑ j ∈ range J, (ArithmeticFunction.liouville (b+x+1+k*(q*J)+c+q*j) : ℝ) with hS
  set R : ℝ := 4 * Real.pi * |β| * m * q * J + q * J with hR
  -- the MR bound for each piece
  have hpiece : ∀ k ∈ range K, ∀ c ∈ range q,
      (∑ x ∈ range N, (S x k c) ^ 2) ≤ (e/16) * (J : ℝ) ^ 2 * N := by
    intro k hk c hc
    have hk' : k < K := Finset.mem_range.1 hk
    have hc' : c < q := Finset.mem_range.1 hc
    have hkB : k * (q * J) + c ≤ 2 * m := by
      have h1 : k * (q * J) + (q * J) ≤ 2 * m := by
        have := Nat.div_mul_le_self (2*m) (q*J)
        nlinarith [hk']
      have hcq : c ≤ q * J := le_trans hc'.le (Nat.le_mul_of_pos_right q hJpos)
      omega
    have hs : b + 1 + k*(q*J) + c ≤ 4 * N := by omega
    have h := hN q hqI J hJ0q hJJ (b + 1 + k*(q*J) + c) hs
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 2
    ring
  -- pointwise bound
  have hpt : ∀ x ∈ range N,
      ‖∑ r ∈ range (2*m), (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * ((a : ℝ) / q + β) * r : ℝ) * Complex.I)‖ ^ 2 ≤
        2 * ((K * q : ℕ) : ℝ) * (∑ k ∈ range K, ∑ c ∈ range q, (S x k c) ^ 2) + 2 * R ^ 2 := by
    intro x _
    have h := hdec (fun n => (ArithmeticFunction.liouville n : ℝ)) liou_abs m b q J x a β hq0 hJpos
    simp only [Complex.ofReal_intCast] at h
    set T := ‖∑ r ∈ range (2*m), (ArithmeticFunction.liouville (b+x+r+1) : ℂ) *
          Complex.exp ((2 * Real.pi * ((a : ℝ) / q + β) * r : ℝ) * Complex.I)‖ with hT
    set A := ∑ k ∈ range K, ∑ c ∈ range q, |S x k c| with hA
    have hTA : T ≤ A + R := by
      have : T ≤ (∑ k ∈ range (2*m / (q*J)), ∑ c ∈ range q,
          |∑ j ∈ range J, (ArithmeticFunction.liouville (b+x+1+k*(q*J)+c+q*j) : ℝ)|) +
          4 * Real.pi * |β| * m * q * J + q * J := by
        simpa [hT] using h
      simpa [hA, hS, hR, hK, add_assoc] using this
    have hT0 : 0 ≤ T := norm_nonneg _
    have hA0 : 0 ≤ A := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    have hcs : A ^ 2 ≤ ((K * q : ℕ) : ℝ) * (∑ k ∈ range K, ∑ c ∈ range q, (S x k c) ^ 2) := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := (range K) ×ˢ (range q))
        (f := fun p : ℕ × ℕ => |S x p.1 p.2|)
      rw [Finset.sum_product, Finset.sum_product, Finset.card_product, card_range, card_range] at h1
      simpa [hA, sq_abs] using h1
    nlinarith [sq_nonneg (A - R), hTA, hcs]
  -- sum over x
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, card_range] at hsum
  have hswap : (∑ x ∈ range N, ∑ k ∈ range K, ∑ c ∈ range q, (S x k c) ^ 2) =
      ∑ k ∈ range K, ∑ c ∈ range q, ∑ x ∈ range N, (S x k c) ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
  -- bound the double sum of pieces
  have hpieces : (∑ k ∈ range K, ∑ c ∈ range q, ∑ x ∈ range N, (S x k c) ^ 2) ≤
      ((K * q : ℕ) : ℝ) * ((e/16) * (J : ℝ) ^ 2 * N) := by
    calc _ ≤ ∑ k ∈ range K, ∑ c ∈ range q, (e/16) * (J : ℝ) ^ 2 * N :=
          Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun c hc => hpiece k hk c hc))
      _ = _ := by simp only [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  -- numerics
  have hKq : ((K * q : ℕ) : ℝ) * J ≤ 2 * m := by
    have : K * q * J ≤ 2 * m := by
      have := Nat.div_mul_le_self (2*m) (q*J); rw [hK]; nlinarith [this]
    exact_mod_cast this
  have hR' : R ≤ 14 * Q * J := by
    have hβ' : 4 * Real.pi * |β| * m * q * J ≤ 4 * Real.pi * Q * J := by
      have : (q : ℝ) * m * |β| ≤ Q := hβ
      have hJr : (0 : ℝ) ≤ J := by positivity
      have hpi : 0 ≤ 4 * Real.pi := by positivity
      calc 4 * Real.pi * |β| * m * q * J = (4 * Real.pi) * ((q : ℝ) * m * |β|) * J := by ring
        _ ≤ (4 * Real.pi) * Q * J := by gcongr
    have hqQr : (q : ℝ) * J ≤ Q * J := by gcongr
    have hpi : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
    have hQJ : (0 : ℝ) ≤ Q * J := by positivity
    have h3 : Real.pi * ((Q : ℝ) * J) ≤ 3.15 * ((Q : ℝ) * J) := mul_le_mul_of_nonneg_right hpi hQJ
    have e1 : 4 * Real.pi * Q * J = 4 * (Real.pi * ((Q : ℝ) * J)) := by ring
    rw [hR]; linarith [hβ', hqQr, h3, e1]
  have hR0 : 0 ≤ R := by positivity
  have hmM : (784 * (Q : ℝ) ^ 2 * (J : ℝ) ^ 2 / e) ≤ m := by
    have h1 : (⌈784 * (Q : ℝ) ^ 2 * (J : ℝ) ^ 2 / e⌉₊ : ℝ) + 1 ≤ m := by
      exact_mod_cast le_trans (le_max_right _ _) hm
    linarith [Nat.le_ceil (784 * (Q : ℝ) ^ 2 * (J : ℝ) ^ 2 / e)]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hmsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hRsq : 2 * R ^ 2 ≤ (e/2) * (m : ℝ) ^ 2 := by
    have h1 : R ^ 2 ≤ 196 * (Q : ℝ) ^ 2 * (J : ℝ) ^ 2 := by nlinarith [hR', hR0]
    have h2 : 784 * (Q : ℝ) ^ 2 * (J : ℝ) ^ 2 ≤ e * m := by
      rw [div_le_iff₀ he] at hmM; linarith
    have h6 : (e/2) * (m : ℝ) ≤ (e/2) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hmsq (by positivity)
    linarith [h1, h2, h6]
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hKq0 : (0 : ℝ) ≤ ((K * q : ℕ) : ℝ) := by positivity
  have hmain : 2 * ((K * q : ℕ) : ℝ) * (((K * q : ℕ) : ℝ) * ((e/16) * (J : ℝ) ^ 2 * N)) ≤
      (e/2) * (m : ℝ) ^ 2 * N := by
    have h0 : 0 ≤ ((K * q : ℕ) : ℝ) * J := by positivity
    have h4 : (((K * q : ℕ) : ℝ) * J) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := pow_le_pow_left₀ h0 hKq 2
    have e2 : 2 * ((K * q : ℕ) : ℝ) * (((K * q : ℕ) : ℝ) * ((e/16) * (J : ℝ) ^ 2 * N)) =
        (e/8 * N) * (((K * q : ℕ) : ℝ) * J) ^ 2 := by ring
    have e3 : (e/2) * (m : ℝ) ^ 2 * N = (e/8 * N) * (2 * (m : ℝ)) ^ 2 := by ring
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  calc _ ≤ 2 * ((K * q : ℕ) : ℝ) *
          (∑ k ∈ range K, ∑ c ∈ range q, ∑ x ∈ range N, (S x k c) ^ 2) + N * (2 * R ^ 2) := by
        rw [← hswap]; simpa [nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hsum
    _ ≤ 2 * ((K * q : ℕ) : ℝ) * (((K * q : ℕ) : ℝ) * ((e/16) * (J : ℝ) ^ 2 * N)) +
          N * ((e/2) * (m : ℝ) ^ 2) := by
        gcongr
    _ ≤ (e/2) * (m : ℝ) ^ 2 * N + N * ((e/2) * (m : ℝ) ^ 2) := by gcongr
    _ = e * (m : ℝ) ^ 2 * N := by ring

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1
