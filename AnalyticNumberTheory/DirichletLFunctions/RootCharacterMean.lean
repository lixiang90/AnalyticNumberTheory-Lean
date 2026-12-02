import AnalyticNumberTheory.DirichletLFunctions.RootCharacterEstimates

/-! # The sharp mean of square-root weighted character convolutions

Dirichlet's hyperbola method isolates the harmonic character sum as the
coefficient of √x. Keeping the constant term in the untwisted reciprocal-root
sum gives a bounded error throughout the sharp summation.
-/

noncomputable section

open Finset Filter Asymptotics
open AnalyticNumberTheory.DivisorProblems AnalyticNumberTheory.AnalyticTools.Summation
open scoped Topology

namespace AnalyticNumberTheory.DirichletLFunctions

private theorem rootWeight_times_main {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (χ n * reciprocalRoot n) * ((2 * Real.sqrt (x / n) : ℝ) : ℂ) =
      ((2 * Real.sqrt x : ℝ) : ℂ) * (χ n / (n : ℂ)) := by
  have h : (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (x / n) = Real.sqrt x / n := by
    rw [Real.sqrt_div hx, ← Real.mul_self_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
    simp only [Real.sqrt_mul_self (Real.sqrt_nonneg _), mul_inv_rev, div_eq_mul_inv]
    ring
  have hc := congrArg Complex.ofReal h
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast] at hc
  simp only [reciprocalRoot, Complex.ofReal_mul, Complex.ofReal_ofNat, div_eq_mul_inv] at *
  linear_combination (2 * χ n) * hc

/-- A sharp summatory formula with a uniform error for every nonprincipal
character. Its leading coefficient is twice the Dirichlet value at one. -/
theorem norm_rootWeightedZetaMul_sub_main_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {x : ℝ} (hx : 1 ≤ x) :
    ‖rootWeightedZetaMul χ x - ((2 * Real.sqrt x : ℝ) : ℂ) * χ.LFunction 1‖ ≤
      1 + (4 * Real.sqrt q * Real.log q) * (|powerSumConstant (1/2)| + 4) := by
  let U := Real.sqrt x
  let S := Icc 1 ⌊U⌋₊
  let B := 4 * Real.sqrt q * Real.log q
  let C := powerSumConstant (1/2)
  let f (n : ℕ) := χ n * reciprocalRoot n
  let p (n : ℕ) := χ n / (n : ℂ)
  let T := partialSum f
  let K : ℂ := ((2 * U : ℝ) : ℂ)
  let E (n : ℕ) := f n * (partialSum reciprocalRoot (x / n) - ((2 * Real.sqrt (x / n) + C : ℝ) : ℂ))
  let D (n : ℕ) := reciprocalRoot n * (T (x / n) - T U)
  have hx0 : 0 ≤ x := by linarith
  have hU1 : 1 ≤ U := by simpa [U] using Real.sqrt_le_sqrt hx
  have hU : 0 < U := by linarith
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hB : 0 ≤ B := mul_nonneg (by positivity) hlog
  have hn {n : ℕ} (hnS : n ∈ S) : 0 < (n : ℝ) ∧ U ≤ x / n := by
    obtain ⟨ha, hb⟩ := mem_Icc.mp hnS
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast ha
    refine ⟨hn0, (le_div_iff₀ hn0).mpr ?_⟩
    calc U * n ≤ U * U := mul_le_mul_of_nonneg_left
          ((Nat.cast_le.mpr hb).trans (Nat.floor_le hU.le)) hU.le
         _ = x := Real.mul_self_sqrt hx0
  have e1 : ‖∑ n ∈ S, E n‖ ≤ 1 := by
    calc
      _ ≤ ∑ n ∈ S, ‖E n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ S, U⁻¹ := by
        apply sum_le_sum
        intro n h
        obtain ⟨hn0, hy⟩ := hn h
        have hr := Real.sqrt_pos.2 hn0
        have hf : ‖f n‖ ≤ (Real.sqrt n)⁻¹ := by
          simp only [f, reciprocalRoot, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
          exact mul_le_of_le_one_left (inv_nonneg.mpr hr.le) (χ.norm_le_one _)
        calc
          ‖E n‖ ≤ (Real.sqrt n)⁻¹ * (Real.sqrt (x / n))⁻¹ := by
            dsimp only [E]
            rw [norm_mul]
            exact mul_le_mul hf (norm_partialSum_reciprocalRoot_sub_le (hU1.trans hy))
              (norm_nonneg _) (inv_nonneg.mpr hr.le)
          _ = U⁻¹ := by rw [Real.sqrt_div hx0]; change _ = (Real.sqrt x)⁻¹; field_simp [hr.ne', hU.ne']
      _ ≤ 1 := by
        simp only [S, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        exact (mul_inv_le_iff₀ hU).2 (by simpa using Nat.floor_le hU.le)
  let H : ℝ := ((⌊U⌋₊ + 1 : ℕ) : ℝ)
  have hH : U ≤ H := (Nat.lt_succ_floor U).le
  have hH0 : 0 < H := hU.trans_le hH
  have e2 : ‖(C : ℂ) * T U‖ ≤ |C| * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_partialSum_char_root_le hq hχ hU.le) (abs_nonneg _)
  have e3 : ‖K * ((∑ n ∈ S, p n) - χ.LFunction 1)‖ ≤ 2 * B := by
    have h := norm_LFunction_one_sub_harmonic_le hq hχ U
    rw [norm_sub_rev] at h
    calc
      _ = (2 * U) * ‖(∑ n ∈ S, p n) - χ.LFunction 1‖ := by
        dsimp only [K]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * U)]
      _ ≤ (2 * U) * (B / H) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ (2 * H) * (B / H) := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hB hH0.le)
      _ = _ := by field_simp
  have e4 : ‖∑ n ∈ S, D n‖ ≤ 2 * B := by
    calc
      _ ≤ ∑ n ∈ S, ‖D n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ S, ‖reciprocalRoot n‖ * (B / Real.sqrt H) := by
        apply sum_le_sum
        intro n hnS
        dsimp only [D]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_partialSum_char_root_sub_le hq hχ (hn hnS).2) (norm_nonneg _)
      _ = (∑ n ∈ S, ‖reciprocalRoot n‖) * (B / Real.sqrt H) := (sum_mul ..).symm
      _ ≤ (2 * Real.sqrt ⌊U⌋₊) * (B / Real.sqrt H) :=
        mul_le_mul_of_nonneg_right (sum_norm_reciprocalRoot_le U) (div_nonneg hB (Real.sqrt_nonneg _))
      _ ≤ (2 * Real.sqrt H) * (B / Real.sqrt H) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hB (Real.sqrt_nonneg _))
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by dsimp [H]; push_cast; linarith)) (by norm_num)
      _ = _ := by field_simp [(Real.sqrt_pos.mpr hH0).ne']
  have split (n : ℕ) : f n * partialSum reciprocalRoot (x / n) =
      E n + (C : ℂ) * f n + K * p n := by
    change _ = _ + _ + ((2 * Real.sqrt x : ℝ) : ℂ) * (χ n / (n : ℂ))
    rw [← rootWeight_times_main χ hx0]
    simp only [E, f, Complex.ofReal_add]
    ring
  have he : rootWeightedZetaMul χ x - K * χ.LFunction 1 =
      (∑ n ∈ S, E n) + (C : ℂ) * T U + K * ((∑ n ∈ S, p n) - χ.LFunction 1) + ∑ n ∈ S, D n := by
    rw [rootWeightedZetaMul_hyperbola]
    change (∑ n ∈ S, f n * partialSum reciprocalRoot (x / n)) + (∑ n ∈ S, D n) - _ = _
    simp_rw [split]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    change _ = _ + _ * (∑ n ∈ S, f n) + _ + _
    ring
  rw [show ((2 * Real.sqrt x : ℝ) : ℂ) = K from rfl, he]
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add e1 e2)) e3)) e4).trans_eq (by dsimp [C, B]; ring))

/-- For a fixed nonprincipal character the sharp error is O(1) as x tends to infinity. -/
theorem rootWeightedZetaMul_sub_main_isBigO {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    (fun x : ℝ => rootWeightedZetaMul χ x - ((2 * Real.sqrt x : ℝ) : ℂ) * χ.LFunction 1)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  refine isBigO_iff.mpr ⟨1 + (4 * Real.sqrt q * Real.log q) * (|powerSumConstant (1/2)| + 4), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simpa only [norm_one, mul_one] using norm_rootWeightedZetaMul_sub_main_le hq hχ hx

/-- Positivity at one for a real nonprincipal character, from the square
lower bound and the sharp convolution mean. -/
theorem re_LFunction_one_pos_of_rootWeighted {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hreal : χ ^ 2 = 1) :
    0 < (χ.LFunction 1).re := by
  let C := 1 + (4 * Real.sqrt q * Real.log q) * (|powerSumConstant (1/2)| + 4)
  by_contra! ha
  have hg := (tendsto_atTop.mp (tendsto_rootWeightedZetaMul_re hreal)) (C + 1)
  obtain ⟨x, hx, hbig⟩ := (hg.and (eventually_ge_atTop (1 : ℝ))).exists
  have h := (Complex.re_le_norm _).trans (norm_rootWeightedZetaMul_sub_main_le hq hχ hbig)
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  have hneg := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * Real.sqrt x) ha
  change _ ≤ C at h
  linarith

end AnalyticNumberTheory.DirichletLFunctions
