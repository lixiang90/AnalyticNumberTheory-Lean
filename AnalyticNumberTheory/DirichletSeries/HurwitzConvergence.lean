import AnalyticNumberTheory.DirichletSeries.Kronecker
import AnalyticNumberTheory.DirichletSeries.ShiftedLogarithmic
import Mathlib.NumberTheory.LSeries.HurwitzZeta

/-! # Pointwise convergence and boundary divergence of the Hurwitz series -/

noncomputable section
open Complex Filter Set HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.DirichletSeries.DirichletFrequency

variable {a : ℝ} {s : ℂ}

/-- For shifted logarithmic frequencies the normalized coefficient sums of
the constant sequence have a strictly positive limit on the critical line. -/
theorem tendsto_shiftedLogarithmic_count_div_exp (ha : 0 < a) :
    Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ) / Real.exp (shiftedLogarithmic a ha n))
      atTop (𝓝 a) := by
  have ht := (tendsto_atTop_add_const_right atTop a
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop (a*(1-a))
  have he (n : ℕ) : ((n+1:ℕ):ℝ) / Real.exp (shiftedLogarithmic a ha n) =
      a + a*(1-a) / ((n:ℝ)+a) := by
    change _ / Real.exp (Real.log ((n:ℝ)+a)-Real.log a) = _
    rw [Real.exp_sub,Real.exp_log (by positivity),Real.exp_log ha,Nat.cast_add_one]
    field_simp
    ring
  simp only [he]
  simpa only [add_zero] using ht.const_add a

/-- No point of real part one gives ordered convergence. This excludes
oscillatory convergence as well as divergence of the harmonic series. -/
theorem shiftedLogarithmic_not_convergesAt_boundary (ha : 0 < a) (hs : s.re = 1) :
    ¬ (shiftedLogarithmic a ha).ConvergesAt (fun _ => 1) s := by
  intro hc
  have ht := hc.tendsto_coeff_sum_div_exp (hs.symm ▸ zero_lt_one)
  have hzero : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ) / Real.exp (shiftedLogarithmic a ha n))
      atTop (𝓝 0) := by
    simpa only [hs,one_mul,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
      norm_natCast] using ht
  exact ha.ne' (tendsto_nhds_unique (tendsto_shiftedLogarithmic_count_div_exp ha) hzero)

/-- Exact domain of ordered convergence of the normalized series. -/
theorem shiftedLogarithmic_convergesAt_one_iff (ha : 0 < a) (s : ℂ) :
    (shiftedLogarithmic a ha).ConvergesAt (fun _ => 1) s ↔ 1 < s.re := by
  refine ⟨fun hc => ?_,fun hs => ((shiftedLogarithmic_absConvergesAt_iff ha s).mpr hs).convergesAt⟩
  have hl := abscissa_le_re hc
  rw [(shiftedLogarithmic_abscissae ha).1] at hl
  exact lt_of_le_of_ne (by exact_mod_cast hl)
    (fun he => shiftedLogarithmic_not_convergesAt_boundary ha he.symm hc)

/-- The ordered partial sums of the original Hurwitz series converge exactly
in the open half-plane Re s > 1, for every positive real parameter. -/
theorem hurwitz_partialSums_converge_iff (ha : 0 < a) (s : ℂ) :
    (∃ L : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, 1 / ((n:ℂ)+a)^s)
      atTop (𝓝 L)) ↔ 1 < s.re := by
  rw [← shiftedLogarithmic_convergesAt_iff ha (fun _ => 1) s,
    shiftedLogarithmic_convergesAt_one_iff]

/-- The ordered Riemann zeta series also diverges at every point of the boundary. -/
theorem riemannZeta_dirichletConvergesAt_iff (s : ℂ) :
    DirichletConvergesAt (fun _ => 1) s ↔ 1 < s.re := by
  rw [← logarithmic_convergesAt,← shiftedLogarithmic_one,shiftedLogarithmic_convergesAt_one_iff]

/-- On the fundamental interval of positive shifts, the normalized frequency
sum is the standard Hurwitz zeta function times a^s. -/
theorem shiftedLogarithmic_sum_eq_hurwitzZeta (ha : a ∈ Ioc (0:ℝ) 1) (hs : 1 < s.re) :
    (shiftedLogarithmic a ha.1).sum (fun _ => 1) s = (a:ℂ)^s * hurwitzZeta a s := by
  have h := (hasSum_hurwitzZeta_of_one_lt_re ⟨ha.1.le,ha.2⟩ hs).tendsto_sum_nat
  have ht := ((shiftedLogarithmic_convergesAt_one_iff ha.1 s).mpr hs).tendsto
  rw [funext (shiftedLogarithmic_partialSum ha.1 (fun _ => 1) s)] at ht
  exact tendsto_nhds_unique ht (h.const_mul _)

end AnalyticNumberTheory.DirichletSeries.DirichletFrequency
