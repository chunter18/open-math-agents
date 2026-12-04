import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @chunter18

/-!
# Matomäki–Radziwiłł along progressions from Matomäki–Radziwiłł for `λχ`

The step compares the short progression sums `S_x = ∑_{j<J} λ(s+x+jq)` with `J` times the class
average of `λ`.

* `H1` is the Matomäki–Radziwiłł–Tao short-interval theorem for `λχ`, in mean-zero form, for every
  Dirichlet character `χ` (principal ones included):
  `∑_{y<Y} |∑_{r<h} λ(y+r) χ(y+r)|² ≤ ε h² Y` for `h₀ ≤ h ≤ Y` and `Y` large.
* `H2` says `λ` has mean zero in every arithmetic progression (prime number theorem in progressions).
  It is the same statement as the `H2` of the parent reduction.

`main`:
1. With `m = s+x`, `g = (m,q)` and `e = q/g`, all terms satisfy `g ∣ m + jq`, and `λ(g n) = λ(g) λ(n)`.
   So `S_x = λ(g) ∑_{j<J} λ(m/g + j e)` with `(m/g, e) = 1`.
2. Orthogonality of characters mod `e` and Cauchy–Schwarz give
   `S_x² ≤ φ(e)⁻¹ ∑_χ |∑_{r<Je} λ(m/g+r) χ(m/g+r)|²`.
3. Group `x` by `e ∣ q`. Within a group, `x ↦ m/g` is injective into `[0, Y)` with
   `Y = (q+5)N+1`. So `H1` with `h = Je ≤ Y` bounds each group by `ε' J² q² Y`, and
   `∑_x S_x² ≤ q³ (q+6) ε' J² N`.
4. The class averages are uniformly small by `H2`, and `(u+v)² ≤ 2u² + 2v²` combines the two.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset Filter
open scoped Topology

/-- Matomäki–Radziwiłł–Tao for `λχ`: short sums of `λχ` are small in mean square, for every
Dirichlet character `χ`. -/
def H1 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ χ : DirichletCharacter ℂ q, ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℕ,
    ∀ᶠ Y : ℕ in atTop, ∀ h : ℕ, h₀ ≤ h → h ≤ Y →
      ∑ y ∈ range Y, ‖∑ r ∈ range h, (ArithmeticFunction.liouville (y + r) : ℂ) *
        χ ((y + r : ℕ) : ZMod q)‖ ^ 2 ≤ ε * (h : ℝ) ^ 2 * Y

/-- The Liouville function has mean zero in every arithmetic progression. -/
def H2 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ c : ℕ,
    Tendsto (fun M : ℕ => (1 / (M : ℝ)) * ∑ n ∈ (Finset.Icc 1 M).filter (fun n => n % q = c % q),
      (ArithmeticFunction.liouville n : ℝ)) atTop (𝓝 0)

/-- A progression with reduced residue, by characters and Cauchy–Schwarz. -/
lemma ap_char_bound (e m J : ℕ) (he : 1 ≤ e) (hcop : m.Coprime e) :
    (∑ j ∈ range J, (ArithmeticFunction.liouville (m + j * e) : ℝ)) ^ 2 ≤
      (1 / (e.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ e,
        ‖∑ r ∈ range (J * e), (ArithmeticFunction.liouville (m + r) : ℂ) *
          χ ((m + r : ℕ) : ZMod e)‖ ^ 2 := by
  have : NeZero e := ⟨by omega⟩
  set a : ZMod e := (m : ZMod e)
  have ha : IsUnit a := (ZMod.isUnit_iff_coprime m e).mpr hcop
  have hφpos : 0 < e.totient := Nat.totient_pos.mpr (by omega)
  have hφ : (0 : ℝ) < e.totient := by exact_mod_cast hφpos
  have hφC : (e.totient : ℂ) ≠ 0 := by exact_mod_cast hφpos.ne'
  set W : DirichletCharacter ℂ e → ℂ := fun χ => ∑ r ∈ range (J * e),
    (ArithmeticFunction.liouville (m + r) : ℂ) * χ ((m + r : ℕ) : ZMod e) with hW
  -- the progression sum as an interval sum with a divisibility condition
  have hap : (∑ j ∈ range J, (ArithmeticFunction.liouville (m + j * e) : ℝ)) =
      ∑ r ∈ range (J * e), if e ∣ r then (ArithmeticFunction.liouville (m + r) : ℝ) else 0 := by
    rw [← sum_filter]
    have hfil : (range (J * e)).filter (fun r => e ∣ r) = (range J).image (fun j => j * e) := by
      ext r
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hr, k, rfl⟩
        refine ⟨k, ?_, mul_comm k e⟩
        by_contra hk; push Not at hk
        have : J * e ≤ e * k := by rw [mul_comm]; exact Nat.mul_le_mul_left e hk
        omega
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Nat.mul_lt_mul_of_pos_right hj (by omega), dvd_mul_left e j⟩
    rw [hfil, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_right (by omega) h)]
  have key : (((∑ j ∈ range J, (ArithmeticFunction.liouville (m + j * e) : ℝ)) : ℝ) : ℂ) =
      (1 / (e.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ e, χ a⁻¹ * W χ := by
    rw [hap, Complex.ofReal_sum]
    simp only [hW, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro r _
    have e1 : ∑ χ : DirichletCharacter ℂ e, 1 / (e.totient : ℂ) * (χ a⁻¹ *
        ((ArithmeticFunction.liouville (m + r) : ℂ) * χ ((m + r : ℕ) : ZMod e))) =
        1 / (e.totient : ℂ) * (ArithmeticFunction.liouville (m + r) : ℂ) *
          ∑ χ : DirichletCharacter ℂ e, χ a⁻¹ * χ ((m + r : ℕ) : ZMod e) := by
      rw [mul_sum]; apply sum_congr rfl; intro χ _; ring
    rw [e1, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
    have hiff : a = ((m + r : ℕ) : ZMod e) ↔ e ∣ r := by
      simp only [a]
      push_cast
      rw [eq_comm, add_eq_left, ZMod.natCast_eq_zero_iff]
    by_cases h : e ∣ r
    · rw [if_pos h, if_pos (hiff.mpr h)]; push_cast; field_simp
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]; simp
  have hnorm : |∑ j ∈ range J, (ArithmeticFunction.liouville (m + j * e) : ℝ)| ≤
      (1 / (e.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ e, ‖W χ‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, key, norm_mul]
    have h1 : ‖(1 / (e.totient : ℂ))‖ = 1 / (e.totient : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
  have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ e)).card : ℝ) = e.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ e]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (DirichletCharacter ℂ e)))
    (f := fun χ => ‖W χ‖)
  rw [hcard] at hcs
  calc (∑ j ∈ range J, (ArithmeticFunction.liouville (m + j * e) : ℝ)) ^ 2
      = |∑ j ∈ range J, (ArithmeticFunction.liouville (m + j * e) : ℝ)| ^ 2 := (sq_abs _).symm
    _ ≤ ((1 / (e.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ e, ‖W χ‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    _ = (1 / (e.totient : ℝ)) ^ 2 * (∑ χ : DirichletCharacter ℂ e, ‖W χ‖) ^ 2 := by ring
    _ ≤ (1 / (e.totient : ℝ)) ^ 2 * (e.totient * ∑ χ : DirichletCharacter ℂ e, ‖W χ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (1 / (e.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ e, ‖W χ‖ ^ 2 := by
        field_simp

/-- Any progression mod `q`: divide out `g = (m, q)`. -/
lemma class_bound (q m J : ℕ) (hq : 1 ≤ q) :
    (∑ j ∈ range J, (ArithmeticFunction.liouville (m + j * q) : ℝ)) ^ 2 ≤
      (1 / ((q / Nat.gcd m q).totient : ℝ)) * ∑ χ : DirichletCharacter ℂ (q / Nat.gcd m q),
        ‖∑ r ∈ range (J * (q / Nat.gcd m q)),
          (ArithmeticFunction.liouville (m / Nat.gcd m q + r) : ℂ) *
            χ ((m / Nat.gcd m q + r : ℕ) : ZMod (q / Nat.gcd m q))‖ ^ 2 := by
  set g := Nat.gcd m q with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right m (by omega)
  have hgq : g ∣ q := Nat.gcd_dvd_right m q
  have hgm : g ∣ m := Nat.gcd_dvd_left m q
  have he : 1 ≤ q / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgq) hg0
  have hcop : (m / g).Coprime (q / g) := Nat.coprime_div_gcd_div_gcd hg0
  have hsplit : ∀ j, ArithmeticFunction.liouville (m + j * q) =
      ArithmeticFunction.liouville g * ArithmeticFunction.liouville (m / g + j * (q / g)) := by
    intro j
    rw [← ArithmeticFunction.liouville_apply_mul]
    congr 1
    rw [mul_add, Nat.mul_div_cancel' hgm, mul_left_comm, Nat.mul_div_cancel' hgq]
  have hlg : (ArithmeticFunction.liouville g : ℝ) ^ 2 = 1 := by
    rw [ArithmeticFunction.liouville_apply hg0.ne']; push_cast
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e1 : (∑ j ∈ range J, (ArithmeticFunction.liouville (m + j * q) : ℝ)) =
      (ArithmeticFunction.liouville g : ℝ) *
        ∑ j ∈ range J, (ArithmeticFunction.liouville (m / g + j * (q / g)) : ℝ) := by
    rw [mul_sum]; apply sum_congr rfl; intro j _; rw [hsplit j]; push_cast; ring
  rw [e1, mul_pow, hlg, one_mul]
  exact ap_char_bound (q / g) (m / g) J he hcop

theorem main : H1 → H2 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q hq ε hε
  -- constants
  set ε' : ℝ := ε / (4 * (q : ℝ) ^ 3 * (q + 6)) with hε'
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hε'0 : 0 < ε' := by positivity
  -- uniform choice of `h₀` over the divisors of `q` and their characters
  have hex : ∀ e : ℕ, ∀ χ : DirichletCharacter ℂ e, ∃ h₀ : ℕ, 1 ≤ e →
      ∀ᶠ Y : ℕ in atTop, ∀ h : ℕ, h₀ ≤ h → h ≤ Y →
        ∑ y ∈ range Y, ‖∑ r ∈ range h, (ArithmeticFunction.liouville (y + r) : ℂ) *
          χ ((y + r : ℕ) : ZMod e)‖ ^ 2 ≤ ε' * (h : ℝ) ^ 2 * Y := by
    intro e χ
    by_cases he : 1 ≤ e
    · obtain ⟨h₀, hh⟩ := h1 e he χ ε' hε'0
      exact ⟨h₀, fun _ => hh⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose h0 hh0 using hex
  set H0 : ℕ := q.divisors.sup (fun e => (Finset.univ : Finset (DirichletCharacter ℂ e)).sup (h0 e))
    with hH0
  have hH0le : ∀ e ∈ q.divisors, ∀ χ : DirichletCharacter ℂ e, h0 e χ ≤ H0 := by
    intro e he χ
    exact le_trans (Finset.le_sup (f := h0 e) (Finset.mem_univ χ))
      (Finset.le_sup (f := fun e => (Finset.univ : Finset (DirichletCharacter ℂ e)).sup (h0 e)) he)
  have hevY : ∀ᶠ Y : ℕ in atTop, ∀ e ∈ q.divisors, ∀ χ : DirichletCharacter ℂ e,
      ∀ h : ℕ, h0 e χ ≤ h → h ≤ Y →
        ∑ y ∈ range Y, ‖∑ r ∈ range h, (ArithmeticFunction.liouville (y + r) : ℂ) *
          χ ((y + r : ℕ) : ZMod e)‖ ^ 2 ≤ ε' * (h : ℝ) ^ 2 * Y := by
    rw [Filter.eventually_all_finset]
    intro e he
    rw [Filter.eventually_all]
    intro χ
    exact hh0 e χ (Nat.pos_of_mem_divisors he)
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp hevY
  -- the class averages, uniformly small
  have hsmall : ∀ c ∈ range q, ∀ᶠ N : ℕ in atTop,
      |(q : ℝ) / (6 * N : ℕ) * ∑ n ∈ (Finset.Icc 1 (6 * N)).filter (fun n => n % q = c % q),
        (ArithmeticFunction.liouville n : ℝ)| ^ 2 ≤ ε / 4 := by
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
    have e : (q : ℝ) / (6 * N : ℕ) * ∑ n ∈ (Finset.Icc 1 (6 * N)).filter (fun n => n % q = c % q),
        (ArithmeticFunction.liouville n : ℝ) = (q : ℝ) * ((1 / ((6 * N : ℕ) : ℝ)) *
        ∑ n ∈ (Finset.Icc 1 (6 * N)).filter (fun n => n % q = c % q),
          (ArithmeticFunction.liouville n : ℝ)) := by ring
    rw [e]
    calc _ ≤ Real.sqrt (ε / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hN.le 2
      _ = ε / 4 := Real.sq_sqrt (by positivity)
  have hall := (Filter.eventually_all_finset (range q)).2 hsmall
  refine ⟨H0, ?_⟩
  filter_upwards [hall, Filter.eventually_ge_atTop (max Y₀ 1)] with N hA hNY
  intro J hJ hJJ s hs
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hNY
  set Y : ℕ := (q + 5) * N + 1 with hY
  have hYY₀ : Y₀ ≤ Y := by
    have : Y₀ ≤ N := le_trans (le_max_left _ _) hNY
    have : N ≤ (q + 5) * N := Nat.le_mul_of_pos_left N (by omega)
    omega
  have hJN : J ≤ N := by
    rcases Nat.eq_zero_or_pos J with h | h
    · omega
    · exact le_trans (Nat.le_mul_of_pos_left J h) hJJ
  -- the short progression sums
  set S : ℕ → ℝ := fun x => ∑ j ∈ range J, (ArithmeticFunction.liouville (s + x + j * q) : ℝ)
    with hS
  have hSsum : ∑ x ∈ range N, S x ^ 2 ≤ ε / 4 * (J : ℝ) ^ 2 * N := by
    have hmaps : ∀ x ∈ range N, q / Nat.gcd (s + x) q ∈ q.divisors := by
      intro x _
      rw [Nat.mem_divisors]
      exact ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), by omega⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ e ∈ q.divisors, ∑ x ∈ (range N).filter (fun x => q / Nat.gcd (s + x) q = e),
        S x ^ 2 ≤ ε' * ((J : ℝ) * q) ^ 2 * Y := by
      intro e he
      have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
      have heq : e ≤ q := Nat.divisor_le he
      have : NeZero e := ⟨by omega⟩
      have hφ : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      set d := q / e with hd
      -- pointwise bound in the fiber
      have hpt : ∀ x ∈ (range N).filter (fun x => q / Nat.gcd (s + x) q = e),
          S x ^ 2 ≤ (1 / (e.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ e,
            ‖∑ r ∈ range (J * e), (ArithmeticFunction.liouville ((s + x) / d + r) : ℂ) *
              χ (((s + x) / d + r : ℕ) : ZMod e)‖ ^ 2 := by
        intro x hx
        have hx' := (mem_filter.mp hx).2
        have hdg : d = Nat.gcd (s + x) q := by
          rw [hd, ← hx', Nat.div_div_self (Nat.gcd_dvd_right _ _) (by omega)]
        rw [hdg]
        subst hx'
        exact class_bound q (s + x) J hq
      -- injectivity of the start points
      have hinj : Set.InjOn (fun x => (s + x) / d)
          ((range N).filter (fun x => q / Nat.gcd (s + x) q = e) : Set ℕ) := by
        intro x hx y hy hxy
        have hx' := (mem_filter.mp (mem_coe.mp hx)).2
        have hy' := (mem_filter.mp (mem_coe.mp hy)).2
        have hdx : d ∣ s + x := by
          rw [hd, ← hx', Nat.div_div_self (Nat.gcd_dvd_right _ _) (by omega)]
          exact Nat.gcd_dvd_left _ _
        have hdy : d ∣ s + y := by
          rw [hd, ← hy', Nat.div_div_self (Nat.gcd_dvd_right _ _) (by omega)]
          exact Nat.gcd_dvd_left _ _
        have := (Nat.div_left_inj hdx hdy).mp hxy
        omega
      have hrange : ∀ x ∈ (range N).filter (fun x => q / Nat.gcd (s + x) q = e),
          (s + x) / d ∈ range Y := by
        intro x hx
        have hx' := mem_range.mp (mem_filter.mp hx).1
        rw [mem_range]
        have : (s + x) / d ≤ s + x := Nat.div_le_self _ _
        have : N ≤ q * N := Nat.le_mul_of_pos_left N (by omega)
        rw [hY]; nlinarith
      have hhY : J * e ≤ Y := by
        have : J * e ≤ N * q := Nat.mul_le_mul hJN heq
        rw [hY]; nlinarith
      have hh0 : ∀ χ : DirichletCharacter ℂ e, h0 e χ ≤ J * e := fun χ =>
        le_trans (hH0le e he χ) (le_trans hJ (Nat.le_mul_of_pos_right J he1))
      calc ∑ x ∈ (range N).filter (fun x => q / Nat.gcd (s + x) q = e), S x ^ 2
          ≤ ∑ x ∈ (range N).filter (fun x => q / Nat.gcd (s + x) q = e),
              (1 / (e.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ e,
                ‖∑ r ∈ range (J * e), (ArithmeticFunction.liouville ((s + x) / d + r) : ℂ) *
                  χ (((s + x) / d + r : ℕ) : ZMod e)‖ ^ 2 := sum_le_sum hpt
        _ = (1 / (e.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ e,
              ∑ y ∈ ((range N).filter (fun x => q / Nat.gcd (s + x) q = e)).image
                (fun x => (s + x) / d),
                ‖∑ r ∈ range (J * e), (ArithmeticFunction.liouville (y + r) : ℂ) *
                  χ ((y + r : ℕ) : ZMod e)‖ ^ 2 := by
            rw [← mul_sum, sum_comm]
            congr 1
            apply sum_congr rfl; intro χ _
            rw [sum_image hinj]
        _ ≤ (1 / (e.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ e,
              ∑ y ∈ range Y, ‖∑ r ∈ range (J * e), (ArithmeticFunction.liouville (y + r) : ℂ) *
                  χ ((y + r : ℕ) : ZMod e)‖ ^ 2 := by
            gcongr with χ _
            intro y hy
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
            exact hrange x hx
        _ ≤ (1 / (e.totient : ℝ)) * ∑ _χ : DirichletCharacter ℂ e, ε' * ((J * e : ℕ) : ℝ) ^ 2 * Y := by
            gcongr with χ _
            exact hY₀ Y hYY₀ e he χ (J * e) (hh0 χ) hhY
        _ = ε' * ((J * e : ℕ) : ℝ) ^ 2 * Y := by
            rw [sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
              DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ e, nsmul_eq_mul]
            field_simp
        _ ≤ ε' * ((J : ℝ) * q) ^ 2 * Y := by
            have : ((J * e : ℕ) : ℝ) ≤ (J : ℝ) * q := by
              push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast heq) (by positivity)
            gcongr
    calc ∑ e ∈ q.divisors, ∑ x ∈ (range N).filter (fun x => q / Nat.gcd (s + x) q = e), S x ^ 2
        ≤ ∑ _e ∈ q.divisors, ε' * ((J : ℝ) * q) ^ 2 * Y := sum_le_sum hfib
      _ = q.divisors.card * (ε' * ((J : ℝ) * q) ^ 2 * Y) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ q * (ε' * ((J : ℝ) * q) ^ 2 * ((q + 6) * N)) := by
          have h1 : (q.divisors.card : ℝ) ≤ q := by exact_mod_cast Nat.card_divisors_le_self q
          have h2 : (Y : ℝ) ≤ (q + 6) * N := by
            rw [hY]; push_cast
            have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
            nlinarith
          gcongr
      _ = ε / 4 * (J : ℝ) ^ 2 * N := by
          rw [hε']; field_simp
  -- combine with the class averages
  have hpt : ∀ x ∈ range N,
      (S x - J * ((q : ℝ) / (6 * N : ℕ) * ∑ n ∈ (Finset.Icc 1 (6 * N)).filter
        (fun n => n % q = (s + x) % q), (ArithmeticFunction.liouville n : ℝ))) ^ 2 ≤
        2 * S x ^ 2 + 2 * ((J : ℝ) ^ 2 * (ε / 4)) := by
    intro x _
    set v := (J : ℝ) * ((q : ℝ) / (6 * N : ℕ) * ∑ n ∈ (Finset.Icc 1 (6 * N)).filter
        (fun n => n % q = (s + x) % q), (ArithmeticFunction.liouville n : ℝ))
    have hv : v ^ 2 ≤ (J : ℝ) ^ 2 * (ε / 4) := by
      have hc : (s + x) % q ∈ range q := Finset.mem_range.2 (Nat.mod_lt _ (by omega))
      have := hA _ hc
      simp only [Nat.mod_mod] at this
      simp only [v]
      rw [mul_pow, ← sq_abs ((q : ℝ) / (6 * N : ℕ) * ∑ n ∈ (Finset.Icc 1 (6 * N)).filter
        (fun n => n % q = (s + x) % q), (ArithmeticFunction.liouville n : ℝ))]
      exact mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith [sq_nonneg (S x + v)]
  calc _ = ∑ x ∈ range N, (S x - J * ((q : ℝ) / (6 * N : ℕ) * ∑ n ∈ (Finset.Icc 1 (6 * N)).filter
        (fun n => n % q = (s + x) % q), (ArithmeticFunction.liouville n : ℝ))) ^ 2 := rfl
    _ ≤ ∑ x ∈ range N, (2 * S x ^ 2 + 2 * ((J : ℝ) ^ 2 * (ε / 4))) := sum_le_sum hpt
    _ = 2 * ∑ x ∈ range N, S x ^ 2 + N * (2 * ((J : ℝ) ^ 2 * (ε / 4))) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    _ ≤ 2 * (ε / 4 * (J : ℝ) ^ 2 * N) + N * (2 * ((J : ℝ) ^ 2 * (ε / 4))) := by
        gcongr
    _ = ε * (J : ℝ) ^ 2 * N := by ring

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R1_H1_R1_H1_R1_H1_R1_H1_R1
