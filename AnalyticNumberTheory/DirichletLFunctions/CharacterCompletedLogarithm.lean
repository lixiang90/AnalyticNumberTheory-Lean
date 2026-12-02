import AnalyticNumberTheory.DirichletLFunctions.HorizontalCharacterLog
import AnalyticNumberTheory.DirichletLFunctions.CharacterGammaPhase

/-! # Logarithmic primitives for the completed character L-function -/

noncomputable section

open Complex Real Set Filter
open scoped Topology ComplexConjugate
open AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem nonzero_of_window_cuts (hp : χ.IsPrimitive) (hq : 2≤q) {t : ℝ} {s : ℂ}
    (hs : s∈characterLogDomain t) (hc : ∀ p ∈ characterLogWindow χ t, s-p∈slitPlane) :
    χ.LFunction s≠0 := fun hz => slitPlane_ne_zero (hc s ((characterLogWindow_zeros hp hq t).2 s hs hz)) (sub_self s)

/-- Off the finite system of cuts, the derivative of the Euler-normalized window
logarithm is the logarithmic derivative of the ordinary L-function. -/
theorem hasDerivAt_characterWindowLog (hp : χ.IsPrimitive) (hq : 2≤q) {t : ℝ} {s : ℂ}
    (hs : s∈characterLogDomain t) (hc : ∀ p ∈ characterLogWindow χ t, s-p∈slitPlane) :
    HasDerivAt (characterWindowLog hp hq t) (logDeriv χ.LFunction s) s := by
  have ho : IsOpen (characterLogDomain t) := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have H := Classical.choose_spec (exists_characterLogRemainder hp hq t)
  have he : characterPrincipalZeroLogs χ t = fun z => ∑ p ∈ characterLogWindow χ t,
      (analyticOrderNatAt χ.LFunction p:ℂ)*Complex.log (z-p) := by
    funext z
    rw [sum_characterLogWindow hp hq t (fun p => Complex.log (z-p))]
    simp only [characterPrincipalZeroLogs,sub_neg_eq_add]
  have hpr : ContinuousAt (characterPrincipalZeroLogs χ t) s := by
    rw [he]
    exact tendsto_finsetSum _ fun p hp' =>
      (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).clog (hc p hp')) : ContinuousAt
        (fun z : ℂ => (analyticOrderNatAt χ.LFunction p:ℂ)*Complex.log (z-p)) s)
  have hrem : ContinuousAt (characterLogRemainder hp hq t) s := H.1.continuousOn.continuousAt (ho.mem_nhds hs)
  have hF := DirichletCharacter.differentiable_LFunction (isPrimitive_ne_one hp hq) s
  apply hasDerivAt_logarithm_of_eventually_exp_eq (hrem.add hpr) hF.hasDerivAt
  filter_upwards [ho.mem_nhds hs,hF.continuousAt.eventually_ne (nonzero_of_window_cuts hp hq hs hc)] with w hw hw'
  exact exp_characterWindowLog hp hq hw hw'

/-- The analytic logarithm of the real gamma factor on the right half-plane. -/
def characterArchimedeanLog (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  let z := (s+(parityExp χ:ℂ))/2
  (-z)*(Real.log Real.pi:ℂ)+stirlingLogGamma z

omit [NeZero q] in
/-- Differentiation of the gamma-factor logarithm gives its logarithmic derivative. -/
theorem hasDerivAt_characterArchimedeanLog (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0<s.re) :
    HasDerivAt (characterArchimedeanLog χ) (-(1/2:ℂ)*(Real.log Real.pi:ℂ)+
      (1/2:ℂ)*AnalyticTools.Gamma.digamma ((s+(parityExp χ:ℂ))/2)) s := by
  let Z := fun w : ℂ => (w+(parityExp χ:ℂ))/2
  have hz : 0<(Z s).re := by simp [Z,Complex.div_ofNat_re]; positivity
  have hZ : HasDerivAt Z (1/2:ℂ) s := ((hasDerivAt_id s).add_const _).div_const _
  have h := (hZ.neg.mul_const (Real.log Real.pi:ℂ)).add ((hasDerivAt_stirlingLogGamma (Or.inl hz)).comp s hZ)
  change HasDerivAt (fun w : ℂ => -(Z w)*(Real.log Real.pi:ℂ)+stirlingLogGamma (Z w))
    (-(1/2:ℂ)*(Real.log Real.pi:ℂ)+(1/2:ℂ)*AnalyticTools.Gamma.digamma (Z s)) s
  rw [mul_comm (1/2:ℂ) (AnalyticTools.Gamma.digamma (Z s))]
  exact h

/-- The sum of the gamma and window logarithms integrates the completed logarithmic
derivative wherever the horizontal branch is regular. -/
theorem hasDerivAt_completedWindowLog (hp : χ.IsPrimitive) (hq : 2≤q) {t : ℝ} {s : ℂ}
    (hr : 0<s.re) (hs : s∈characterLogDomain t) (hc : ∀ p ∈ characterLogWindow χ t, s-p∈slitPlane) :
    HasDerivAt (fun z => characterArchimedeanLog χ z+characterWindowLog hp hq t z)
      (logDeriv χ.completedLFunction s) s := by
  rw [logDeriv_completedLFunction_eq_add_gammaFactor χ hq (.inl (isPrimitive_ne_one hp hq))
    (nonzero_of_window_cuts hp hq hs hc) (gammaFactor_ne_zero_of_re_pos χ hr),add_comm]
  exact (hasDerivAt_characterArchimedeanLog χ hr).add (hasDerivAt_characterWindowLog hp hq hs hc)

/-- On the absolute-convergence half-plane the gamma and Euler logarithms give a
single primitive of the completed logarithmic derivative. -/
theorem hasDerivAt_completedEulerLog (χ : DirichletCharacter ℂ q) (hq : 2≤q) {s : ℂ} (hs : 1<s.re) :
    HasDerivAt (fun z => characterArchimedeanLog χ z+characterEulerLog χ z)
      (logDeriv χ.completedLFunction s) s := by
  have hs₁ : s≠1 := fun h => by simp [h] at hs
  have hr : 0<s.re := by linarith
  rw [logDeriv_completedLFunction_eq_add_gammaFactor χ hq (.inr hs₁)
    (χ.LFunction_ne_zero_of_one_le_re (.inr hs₁) hs.le) (gammaFactor_ne_zero_of_re_pos χ hr),add_comm]
  exact (hasDerivAt_characterArchimedeanLog χ hr).add (hasDerivAt_characterEulerLog χ hs)

/-- At the two endpoints on the critical line, the difference of the gamma
arguments together with the conductor term is exactly π times the gamma phase. -/
theorem characterArchimedeanLog_critical_difference (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (characterArchimedeanLog χ ((1/2:ℂ)+(T:ℂ)*I)).im-
      (characterArchimedeanLog χ ((1/2:ℂ)+((-T:ℝ):ℂ)*I)).im+T*Real.log (q:ℝ) =
        Real.pi*characterGammaPhase χ T := by
  let a : ℝ := ((1/2:ℝ)+(parityExp χ:ℝ))/2
  let z : ℂ := (a:ℂ)+((T/2:ℝ):ℂ)*I
  have hz : 0<z.re := by simp [z,a]; positivity
  have hposArg : (((1/2:ℂ)+(T:ℂ)*I)+(parityExp χ:ℂ))/2=z := by dsimp [z,a]; push_cast; ring
  have hnegArg : (((1/2:ℂ)+((-T:ℝ):ℂ)*I)+(parityExp χ:ℂ))/2=conj z := by
    simp only [z,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    dsimp only [a]
    push_cast
    ring
  simp only [characterArchimedeanLog,hposArg,hnegArg,stirlingLogGamma_conj_of_re_pos hz,Complex.add_im,
    Complex.mul_im,Complex.neg_im,Complex.conj_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
  rw [characterGammaPhase,Real.log_div (Nat.cast_ne_zero.mpr (NeZero.ne q)) Real.pi_ne_zero]
  change -z.im*Real.log Real.pi+(stirlingLogGamma z).im-(- -z.im*Real.log Real.pi+ -(stirlingLogGamma z).im)+_ =
    Real.pi*((T/Real.pi)*(Real.log (q:ℝ)-Real.log Real.pi)+(2/Real.pi)*(stirlingLogGamma z).im)
  rw [show z.im=T/2 by simp [z]]
  field_simp [Real.pi_ne_zero]
  ring

end AnalyticNumberTheory.DirichletLFunctions
