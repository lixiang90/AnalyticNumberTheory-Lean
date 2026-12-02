import AnalyticNumberTheory.DirichletLFunctions.PolyaTruncation
import AnalyticNumberTheory.DirichletSeries.PolynomialDerivatives
import AnalyticNumberTheory.AnalyticTools.Summation.PowerSumMajorants

/-! # Character sums and pointwise bounds in the open critical strip -/

noncomputable section

open Complex Finset Real
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The natural Pólya–Vinogradov length lies between one and the square of the conductor-height product. -/
theorem polya_length_bounds {q : ℕ} (hq : 2 ≤ q) (t : ℝ) :
    let H := Real.sqrt q*Real.log q*(|t|+2)
    1 ≤ H ∧ H ≤ ((q:ℝ)*(|t|+2))^2 := by
  intro H
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : (1:ℝ) ≤ q := by linarith
  have ht : 2 ≤ |t|+2 := by linarith [abs_nonneg t]
  have hsq : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq1
  have hlq : 1/2 ≤ Real.log q := by linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hq2,Real.log_two_gt_d9]
  have hc : 1/2 ≤ Real.sqrt q*Real.log q := by
    simpa using mul_le_mul hsq hlq (by norm_num : (0:ℝ)≤1/2) (Real.sqrt_nonneg _)
  constructor
  · dsimp [H]
    nlinarith only [mul_le_mul hc ht (by norm_num : (0:ℝ)≤2) (by linarith : 0≤Real.sqrt q*Real.log q)]
  · have he := mul_le_mul (Real.sqrt_le_self_iff.mpr (.inr hq1)) (Real.log_le_self (Nat.cast_nonneg q))
      (Real.log_nonneg hq1) (Nat.cast_nonneg q)
    apply (mul_le_mul_of_nonneg_right he (by positivity : 0≤|t|+2)).trans
    nlinarith only [mul_nonneg (sq_nonneg (q:ℝ)) (mul_nonneg (show 0≤|t|+2 by positivity) (show 0≤|t|+2-1 by linarith))]

/-- At every point strictly inside the critical strip, direct truncation gives the power
H^(1−σ), where H = √q log(q)(|t|+2), with explicit endpoint dependence. -/
theorem norm_LFunction_open_strip_polya {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : s.re ∈ Set.Ioo (0:ℝ) 1) :
    let H := Real.sqrt q*Real.log q*(|s.im|+2)
    ‖χ.LFunction s‖ ≤ (1+1/(1-s.re)+4/s.re)*H^(1-s.re) := by
  intro H
  let M := ⌊H⌋₊
  let X := ((M+1:ℕ):ℝ)
  let P := dirichletPoly (fun n : ℕ => χ n) M s
  have hH := (polya_length_bounds hq s.im).1
  change 1 ≤ H at hH
  have hH0 := zero_lt_one.trans_le hH
  have hu := sub_pos.mpr hs.2
  have hP := Real.one_le_rpow hH hu.le
  have hX : H ≤ X := by simpa [M,X] using (Nat.lt_floor_add_one H).le
  have hsum := sum_rpow_neg_le_one_add_power_integral hs.1.le hs.2.ne hH
  have hpoly : ‖P‖ ≤ (1+1/(1-s.re))*H^(1-s.re) := by
    have h := norm_iteratedDeriv_dirichletPoly_le 0 (fun n : ℕ => χ n) (fun n => χ.norm_le_one n) M s
    simp only [iteratedDeriv_zero,pow_zero,one_mul] at h
    apply (h.trans hsum).trans
    rw [sub_div,add_mul,one_mul,one_div_mul_eq_div]
    linarith [one_div_pos.mpr hu]
  have hn : ‖s‖ ≤ |s.im|+2 := by
    have Hs := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg hs.1.le] at Hs
    linarith [hs.2]
  have hqlog := Real.log_nonneg (show 1≤(q:ℝ) by exact_mod_cast (by omega : 1≤q))
  have hb := norm_LFunction_sub_polynomial_polya hq hχ hs.1 M
  change ‖χ.LFunction s-P‖ ≤ (4*Real.sqrt q*Real.log q)*(‖s‖/s.re)*X^(-s.re) at hb
  have hpow : X^(-s.re) ≤ H^(-s.re) := Real.rpow_le_rpow_of_nonpos hH0 hX (neg_nonpos.mpr hs.1.le)
  have hscale := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn hs.1.le) (show 0≤4*Real.sqrt q*Real.log q by positivity)
  have he : (4*Real.sqrt q*Real.log q)*((|s.im|+2)/s.re)*H^(-s.re)=(4/s.re)*H^(1-s.re) := by
    rw [sub_eq_add_neg,Real.rpow_add hH0,Real.rpow_one]
    dsimp [H]; ring
  have htail := hb.trans ((mul_le_mul hscale hpow (Real.rpow_nonneg (hH0.le.trans hX) _)
    (by positivity [hs.1])).trans_eq he)
  exact (norm_le_norm_sub_add (χ.LFunction s) P).trans ((add_le_add htail hpoly).trans_eq (by ring))

end AnalyticNumberTheory.DirichletLFunctions
