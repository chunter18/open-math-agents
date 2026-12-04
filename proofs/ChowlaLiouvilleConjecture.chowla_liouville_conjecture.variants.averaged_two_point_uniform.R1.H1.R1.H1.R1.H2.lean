import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1

-- Step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1
-- Credit: @chunter18

namespace OMA_MajH2
open Finset

/-- `e(t) = exp(2π i t)` written as in the statement. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee; exact Complex.norm_exp_ofReal_mul_I _

lemma ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ee_int (k : ℤ) : ee k = 1 := by
  unfold ee
  have : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma norm_ee_sub_one (t : ℝ) : ‖ee t - 1‖ ≤ 2 * Real.pi * |t| := by
  unfold ee
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * t)
  calc ‖Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) - 1‖
      = ‖Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) - 1‖ := by rw [mul_comm]
    _ ≤ ‖(2 * Real.pi * t : ℝ)‖ := h
    _ = 2 * Real.pi * |t| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]


lemma sum_range_mul_block {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K B : ℕ) :
    ∑ r ∈ range (K * B), f r = ∑ k ∈ range K, ∑ s ∈ range B, f (k * B + s) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

set_option maxHeartbeats 1000000 in
theorem solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1.H2 := by
  intro g hg m b q J x a β hq hJ
  set B := q * J with hB
  set K := 2 * m / B with hK
  set α : ℝ := (a : ℝ) / q + β with hα
  set F : ℕ → ℂ := fun r => (g (b+x+r+1) : ℂ) * ee (α * r) with hF
  have hFeq : ∀ r : ℕ, (g (b+x+r+1) : ℂ) *
      Complex.exp ((2 * Real.pi * α * r : ℝ) * Complex.I) = F r := by
    intro r; simp only [hF, ee]
    rw [show (2 * Real.pi * α * r : ℝ) = 2 * Real.pi * (α * r) by ring]
  simp_rw [hFeq]
  have hKB : K * B ≤ 2 * m := Nat.div_mul_le_self _ _
  have htail_len : 2 * m - K * B ≤ B := by
    have := Nat.mod_lt (2*m) (Nat.mul_pos hq hJ)
    have h2 := Nat.div_add_mod (2*m) B
    rw [← hK] at h2; rw [← hB] at this; rw [Nat.mul_comm] at h2; omega
  have hFn : ∀ r, ‖F r‖ ≤ 1 := by
    intro r; simp only [hF, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hg _
  -- split off the tail
  have hsplit : ∑ r ∈ range (2*m), F r = ∑ r ∈ range (K*B), F r + ∑ r ∈ range (2*m - K*B), F (K*B + r) := by
    rw [← Finset.sum_range_add, Nat.add_sub_cancel' hKB]
  have htail : ‖∑ r ∈ range (2*m - K*B), F (K*B + r)‖ ≤ q * J := by
    calc _ ≤ ∑ r ∈ range (2*m - K*B), ‖F (K*B + r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ range (2*m - K*B), (1 : ℝ) := Finset.sum_le_sum (fun r _ => hFn _)
      _ = ((2*m - K*B : ℕ) : ℝ) := by simp
      _ ≤ (B : ℝ) := by exact_mod_cast htail_len
      _ = q * J := by rw [hB]; push_cast; ring
  -- block decomposition of the main part
  have hblocks : ∑ r ∈ range (K*B), F r =
      ∑ k ∈ range K, ∑ c ∈ range q, ∑ j ∈ range J, F (k*B + (j*q + c)) := by
    rw [sum_range_mul_block]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hB, mul_comm q J, sum_range_mul_block, Finset.sum_comm]
  -- each (k,c) block
  have hblock : ∀ k c : ℕ, c < q →
      ‖∑ j ∈ range J, F (k*B + (j*q + c))‖ ≤
        |∑ j ∈ range J, g (b+x+1+k*(q*J)+c+q*j)| + J * (2 * Real.pi * |β| * (q * J)) := by
    intro k c hc
    set w : ℂ := ee ((a : ℝ) * c / q) * ee (β * (k*B + c)) with hw
    have hwn : ‖w‖ = 1 := by simp [hw, norm_ee]
    have hFj : ∀ j : ℕ, F (k*B + (j*q + c)) =
        w * ((g (b+x+1+k*(q*J)+c+q*j) : ℂ) * ee (β * (q * j))) := by
      intro j
      have hidx : b + x + (k*B + (j*q + c)) + 1 = b+x+1+k*(q*J)+c+q*j := by rw [hB]; ring
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hsplitα : α * ((k*B + (j*q + c) : ℕ) : ℝ) =
          ((a * (k*J + j) : ℤ) : ℝ) + ((a : ℝ) * c / q + (β * (k*B + c) + β * (q * j))) := by
        rw [hα, hB]; push_cast; field_simp; ring
      simp only [hF]
      rw [hidx, hsplitα, ee_add, ee_int, one_mul, ee_add, ee_add, hw]
      ring
    simp_rw [hFj, ← Finset.mul_sum]
    rw [norm_mul, hwn, one_mul]
    have hdecomp : ∑ j ∈ range J, (g (b+x+1+k*(q*J)+c+q*j) : ℂ) * ee (β * (q * j)) =
        ((∑ j ∈ range J, g (b+x+1+k*(q*J)+c+q*j) : ℝ) : ℂ) +
          ∑ j ∈ range J, (g (b+x+1+k*(q*J)+c+q*j) : ℂ) * (ee (β * (q * j)) - 1) := by
      push_cast; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
    rw [hdecomp]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]
    · calc _ ≤ ∑ j ∈ range J, ‖(g (b+x+1+k*(q*J)+c+q*j) : ℂ) * (ee (β * (q * j)) - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ range J, (2 * Real.pi * |β| * (q * J)) := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hjJ : (j : ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.1 hj).le
            have h1 := norm_ee_sub_one (β * (q * j))
            have h2 : 2 * Real.pi * |β * (q * j)| ≤ 2 * Real.pi * |β| * (q * J) := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ q * j), mul_assoc (2 * Real.pi)]
              gcongr
            have h3 : |g (b+x+1+k*(q*J)+c+q*j)| ≤ 1 := hg _
            calc |g (b+x+1+k*(q*J)+c+q*j)| * ‖ee (β * (q * j)) - 1‖
                ≤ 1 * (2 * Real.pi * |β| * (q * J)) :=
                  mul_le_mul h3 (h1.trans h2) (norm_nonneg _) zero_le_one
              _ = _ := one_mul _
        _ = J * (2 * Real.pi * |β| * (q * J)) := by simp
  -- assemble
  rw [hsplit]
  refine le_trans (norm_add_le _ _) ?_
  rw [hblocks]
  have hmain : ‖∑ k ∈ range K, ∑ c ∈ range q, ∑ j ∈ range J, F (k*B + (j*q + c))‖ ≤
      (∑ k ∈ range K, ∑ c ∈ range q, |∑ j ∈ range J, g (b+x+1+k*(q*J)+c+q*j)|) +
        (K * q : ℕ) * (J * (2 * Real.pi * |β| * (q * J))) := by
    calc _ ≤ ∑ k ∈ range K, ‖∑ c ∈ range q, ∑ j ∈ range J, F (k*B + (j*q + c))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range K, ∑ c ∈ range q, ‖∑ j ∈ range J, F (k*B + (j*q + c))‖ :=
          Finset.sum_le_sum (fun k _ => norm_sum_le _ _)
      _ ≤ ∑ k ∈ range K, ∑ c ∈ range q, (|∑ j ∈ range J, g (b+x+1+k*(q*J)+c+q*j)| +
            J * (2 * Real.pi * |β| * (q * J))) :=
          Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun c hc => hblock k c (Finset.mem_range.1 hc)))
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
          push_cast; ring
  have hcount : ((K * q : ℕ) : ℝ) * (J * (2 * Real.pi * |β| * (q * J))) ≤ 4 * Real.pi * |β| * m * q * J := by
    have h1 : ((K * q * J : ℕ) : ℝ) ≤ 2 * m := by
      have : K * q * J ≤ 2 * m := by rw [mul_assoc]; exact hKB
      exact_mod_cast this
    have e1 : ((K * q : ℕ) : ℝ) * (J * (2 * Real.pi * |β| * (q * J))) =
        ((K * q * J : ℕ) : ℝ) * (2 * Real.pi * |β| * q * J) := by push_cast; ring
    have e2 : 4 * Real.pi * |β| * m * q * J = (2 * m) * (2 * Real.pi * |β| * q * J) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith [hmain, hcount, htail]


end OMA_MajH2

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1.H2 := OMA_MajH2.solution
