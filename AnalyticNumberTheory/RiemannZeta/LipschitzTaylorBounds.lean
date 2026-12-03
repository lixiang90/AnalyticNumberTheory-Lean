import AnalyticNumberTheory.RiemannZeta.LipschitzBoundaryWeight
import AnalyticNumberTheory.AnalyticTools.LipschitzTaylor
import Mathlib.Data.Nat.Choose.Basic

/-! # Bounds for the continued Taylor coefficients of the Lipschitz sum -/

noncomputable section
open Complex Real Set Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.RiemannZeta

/-- Binomial majorant for the normalized rising factorial on a bounded weight disk. -/
theorem norm_ascPochhammer_div_factorial_le_choose {s : ℂ} (M k : ℕ) (hs : ‖s‖≤M+1) :
    ‖(ascPochhammer ℂ k).eval s/(k.factorial:ℂ)‖≤((k+M).choose M:ℝ) := by
  have H (j : ℕ) : ‖(ascPochhammer ℂ j).eval s‖≤((M+1).ascFactorial j:ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ascPochhammer_succ_eval,norm_mul,Nat.ascFactorial_succ]
      push_cast
      have h := norm_add_le s (j:ℂ)
      simp only [Complex.norm_natCast] at h
      calc
        _ ≤ ((M+1).ascFactorial j:ℝ)*((M:ℝ)+1+j) :=
          mul_le_mul ih (by linarith only [h,hs]) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have h := H k
  rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.add_comm M k,Nat.choose_symm_add] at h
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)]
  push_cast at h
  simpa only [mul_comm] using h

private theorem norm_boundary_right {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) {s : ℂ} (hs : 2≤s.re)
    {R : ℝ} (hR : |s.im|≤R) :
    ‖lipschitzBoundaryWeight a s‖ ≤ ∑' n : ℤ,|(n:ℝ)|^(-(2:ℝ))*Real.exp (π*R) := by
  have hsum := (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)).mul_right (Real.exp (π*R))
  have H (n : ℤ) : ‖lipschitzRegularTerm a s 0 n‖≤|(n:ℝ)|^(-(2:ℝ))*Real.exp (π*R) := by
    by_cases hn : n=0
    · simp only [lipschitzRegularTerm,ite_eq_left hn,norm_zero]
      positivity
    have hN : 1≤|(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h := norm_lipschitzRegularTerm_le a (by linarith : 0≤s.re) (r:=0) zero_lt_one
      (z:=0) (by simp) n
    simp only [sub_zero,Real.one_rpow,one_mul] at h
    exact h.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hs]))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR Real.pi_pos.le)) (Real.exp_pos _).le (by positivity))
  have hnorm := Summable.of_nonneg_of_le (fun n => norm_nonneg _) H hsum
  rw [lipschitzBoundaryWeight_eq_regularPart ha (by linarith),lipschitzRegularPart]
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum H hsum)

/-- On every bounded weight disk, all positive integral translates of the
boundary interpolation are bounded by a single constant. -/
theorem exists_bound_lipschitzBoundaryWeight_shifts {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) (R : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ s : ℂ,‖s‖≤R → ∀ k : ℕ,‖lipschitzBoundaryWeight a (s+k)‖≤C := by
  obtain ⟨N,hN⟩ := exists_nat_gt (R+2)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) (R+N)).exists_bound_of_continuousOn
    (differentiable_lipschitzBoundaryWeight a).continuous.continuousOn
  let T := ∑' n : ℤ,|(n:ℝ)|^(-(2:ℝ))*Real.exp (π*R)
  refine ⟨max B T,(show 0≤T by dsimp [T];positivity).trans (le_max_right ..),?_⟩
  intro s hs k
  by_cases hk : k≤N
  · apply (hB _ _).trans (le_max_left ..)
    rw [Metric.mem_closedBall,dist_zero_right]
    have h := norm_add_le s (k:ℂ)
    rw [Complex.norm_natCast] at h
    exact h.trans (add_le_add hs (by exact_mod_cast hk))
  · have hlow := (abs_le.mp ((Complex.abs_re_le_norm s).trans hs)).1
    have hkre : (N:ℝ)≤k := by exact_mod_cast (le_of_not_ge hk)
    apply (norm_boundary_right ha ?_ ?_).trans (le_max_right ..)
    · simp only [Complex.add_re,Complex.natCast_re];linarith
    · simpa using (Complex.abs_im_le_norm s).trans hs

/-- Coefficient of the spatial Taylor series, continued to every complex weight. -/
def lipschitzTaylorCoefficient (a : UnitAddCircle) (k : ℕ) (s : ℂ) : ℂ :=
  (-1:ℂ)^k*((ascPochhammer ℂ k).eval s/(k.factorial:ℂ))*lipschitzBoundaryWeight a (s+k)

/-- The continued Taylor series has a common summable majorant on products of
bounded weight disks and closed spatial disks of radius less than one. -/
theorem lipschitzTaylor_uniform_majorant {a : ℝ} (ha : a∈Ioc (0:ℝ) 1) (R : ℝ)
    {r : ℝ} (hr₀ : 0≤r) (hr : r<1) :
    ∃ u : ℕ→ℝ,Summable u ∧ ∀ k (s z : ℂ),‖s‖≤R → ‖z‖≤r →
      ‖lipschitzTaylorCoefficient a k s*z^k‖≤u k := by
  obtain ⟨M,hM⟩ := exists_nat_gt R
  obtain ⟨C,hC,H⟩ := exists_bound_lipschitzBoundaryWeight_shifts ha R
  refine ⟨fun k => ((k+M).choose M*r^k)*C,
    (summable_choose_mul_geometric_of_norm_lt_one M (by simpa [Real.norm_of_nonneg hr₀] using hr : ‖r‖<1)).mul_right C,?_⟩
  intro k s z hs hz
  have hP := norm_ascPochhammer_div_factorial_le_choose M k (by linarith only [hs,hM] : ‖s‖≤M+1)
  simp only [lipschitzTaylorCoefficient,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  calc
    _ ≤ (((k+M).choose M:ℝ)*C)*r^k :=
      mul_le_mul (mul_le_mul hP (H s hs k) (norm_nonneg _) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) hz k) (pow_nonneg (norm_nonneg _) _) (by positivity)
    _ = _ := by ring

end AnalyticNumberTheory.RiemannZeta
