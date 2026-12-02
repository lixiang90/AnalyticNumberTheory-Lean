import AnalyticNumberTheory.DirichletLFunctions.HadamardConstants

/-! # Real partial fractions over all nontrivial Dirichlet L-function zeros -/

noncomputable section

open Complex Real Set
open AnalyticNumberTheory.AnalyticTools.EntireFunctions
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The real logarithmic derivative of the symmetric completion is the absolutely
convergent sum of real simple poles, intrinsically over distinct zeros with multiplicity. -/
theorem hasSum_re_logDeriv_characterXi (hp : χ.IsPrimitive) (hq : 2 ≤ q) {s : ℂ} (hs : characterXi χ s ≠ 0) :
    HasSum (fun ρ : CriticalStripZerosL χ =>
      (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℝ)*((s-(ρ:ℂ))⁻¹).re) (logDeriv (characterXi χ) s).re := by
  obtain ⟨Z,hB,_,H⟩ := exists_characterXi_hadamard_constant hp hq
  have h2 : Summable (fun n => (‖Z.zero n‖^2)⁻¹) := by
    simpa only [Real.rpow_neg (norm_nonneg _),Real.rpow_two] using Z.summable_inv_rpow hp hq (p:=2) (by norm_num)
  have hP := summable_centeredPole Z.zero_ne_zero Z.finite_norm_le h2 s
  have he := (Complex.hasSum_re hP.hasSum).sub (Z.summable_re_inv hp hq).hasSum
  have hn (n : ℕ) : s ≠ Z.zero n := by
    intro e
    apply hs
    have hZ := (completedLFunction_eq_zero_iff_criticalStrip hp hq _).mpr (Z.mem_strip n)
    simp [characterXi,e,hZ]
  have hsum : HasSum (fun n => ((s-Z.zero n)⁻¹).re) (logDeriv (characterXi χ) s).re := by
    rw [H s hs,add_re,hB,neg_add_eq_sub]
    apply he.congr_fun
    intro n
    change _ = (centeredPole (Z.zero n) s).re-((Z.zero n)⁻¹).re
    rw [centeredPole_eq (Z.zero_ne_zero n) (hn n),add_re]
    simp only [one_div,add_sub_cancel_right]
  apply (Z.hasSum_distinct (f:=fun z => ((s-z)⁻¹).re) hsum).congr_fun
  intro ρ
  rw [nsmul_eq_mul,analyticOrderNatAt_LFunction_eq_completedLFunction χ ρ.property.1 (Or.inl (isPrimitive_ne_one hp hq))]

/-- The real logarithmic derivative of L itself separates the conductor, parity gamma
term, and an absolutely convergent sum over its nontrivial zeros. -/
theorem neg_re_logDeriv_LFunction_eq_zero_sum (hp : χ.IsPrimitive) (hq : 2 ≤ q) {s : ℂ}
    (hL : χ.LFunction s ≠ 0) (hG : χ.gammaFactor s ≠ 0) :
    -(logDeriv χ.LFunction s).re = Real.log ((q:ℝ)/Real.pi)/2 +
      (AnalyticTools.Gamma.digamma ((s+(parityExp χ:ℂ))/2)).re/2 -
      ∑' ρ : CriticalStripZerosL χ, (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℝ)*((s-(ρ:ℂ))⁻¹).re := by
  have hn := isPrimitive_ne_one hp hq
  have hF : χ.completedLFunction s ≠ 0 := by
    rw [completedLFunction_eq_mul_gammaFactor χ (Or.inr (by omega)) hG]
    exact mul_ne_zero hL hG
  have hX : characterXi χ s ≠ 0 := mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))) hF
  have H := congrArg Complex.re (logDeriv_characterXi hn hF)
  rw [logDeriv_completedLFunction_eq_add_gammaFactor χ hq (.inl hn) hL hG] at H
  rw [(hasSum_re_logDeriv_characterXi hp hq hX).tsum_eq,Real.log_div (Nat.cast_ne_zero.mpr (NeZero.ne q)) Real.pi_ne_zero]
  norm_num [Complex.add_re,Complex.mul_re,Complex.div_re] at H
  have hlog : (Complex.log (q:ℂ)).re=Real.log (q:ℝ) := by rw [Complex.log_re,Complex.norm_natCast]
  linarith only [H,hlog]

end AnalyticNumberTheory.DirichletLFunctions
