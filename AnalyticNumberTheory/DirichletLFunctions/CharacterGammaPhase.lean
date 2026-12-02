import AnalyticNumberTheory.DirichletLFunctions.FunctionalEquation
import AnalyticNumberTheory.RiemannZeta.ZeroCounting
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LogarithmBranch

/-! # The parity constant in the symmetric character gamma phase -/

noncomputable section

open Complex Real Set
open scoped ComplexConjugate
open AnalyticNumberTheory.RiemannZeta
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The real-axis normalization of the Stirling logarithm of gamma commutes with
complex conjugation in the right half-plane. -/
theorem stirlingLogGamma_conj_of_re_pos {s : ℂ} (hs : 0<s.re) :
    stirlingLogGamma (conj s)=conj (stirlingLogGamma s) := by
  let U := {z : ℂ | 0<z.re}
  let g := fun z : ℂ => conj (stirlingLogGamma (conj z))
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hG : DifferentiableOn ℂ Complex.Gamma U := fun z hz =>
    (AnalyticTools.Gamma.differentiableAt_gamma (AnalyticTools.Gamma.mem_nonPoleSet_of_re_pos hz)).differentiableWithinAt
  have hf : ContinuousOn stirlingLogGamma U := fun z hz =>
    (hasDerivAt_stirlingLogGamma (Or.inl hz)).continuousAt.continuousWithinAt
  have hg : ContinuousOn g U := fun z hz =>
    (Complex.continuous_conj.continuousAt.comp
      ((hasDerivAt_stirlingLogGamma (w:=conj z) (Or.inl hz)).continuousAt.comp Complex.continuous_conj.continuousAt)).continuousWithinAt
  have he (z : ℂ) (hz : z∈U) : Complex.exp (g z)=Complex.Gamma z := by
    dsimp only [g]
    rw [Complex.exp_conj,exp_stirlingLogGamma (w:=conj z) (Or.inl hz),Complex.Gamma_conj,Complex.conj_conj]
  have hb : g 1=stirlingLogGamma 1 := by
    have hi := stirlingLogGamma_ofReal_im (x:=1) zero_lt_one
    push_cast at hi
    apply Complex.ext <;> simp [g,hi]
  have hh := eqOn_holomorphic_logarithms ho (convex_halfSpace_re_gt 0).isPreconnected hG hg hf he
    (fun _ hz => exp_stirlingLogGamma (Or.inl hz)) (a:=1) (by change (0:ℝ)<(1:ℂ).re; norm_num) hb hs
  simpa [g] using congrArg conj hh

/-- The contribution of the conductor and gamma factors between ±T on the critical line,
normalized by π, for the symmetric two-sided zero count. -/
def characterGammaPhase {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  let a : ℝ := ((1/2:ℝ)+(parityExp χ:ℝ))/2
  (T/Real.pi)*Real.log ((q:ℝ)/Real.pi)+(2/Real.pi)*(stirlingLogGamma ((a:ℂ)+((T/2:ℝ):ℂ)*I)).im

/-- The constant phase is −1/4 for even characters and +1/4 for odd characters.
The O(1/T) error is uniform in the modulus and the character. -/
theorem characterGammaPhase_asymptotic :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ), 2≤T →
      |characterGammaPhase χ T-
        ((T/Real.pi)*Real.log ((q:ℝ)*T/(2*Real.pi*Real.exp 1))+(2*(parityExp χ:ℝ)-1)/4)| ≤ C/T := by
  obtain ⟨A,hA,HA⟩ := stirlingLogGamma_vertical_strip_im_asymptotic (1/4) (by norm_num)
  obtain ⟨B,hB,HB⟩ := stirlingLogGamma_vertical_strip_im_asymptotic (3/4) (by norm_num)
  refine ⟨2*(A+B),by positivity,?_⟩
  intro q _ χ T hT
  let a : ℝ := ((1/2:ℝ)+(parityExp χ:ℝ))/2
  let v (x : ℝ) := (1/Real.pi)*(stirlingLogGamma ((x:ℂ)+((T/2:ℝ):ℂ)*I)).im-
    (T/(2*Real.pi))*Real.log Real.pi-(thetaMain T+(x-1/2)/2)
  have ht : 0<T := by linarith
  have hv : |v a| ≤ (A+B)/T := by
    rcases χ.even_or_odd with he|ho
    · have ha : a=1/4 := by norm_num [a,parityExp_of_even he]
      rw [ha]
      exact (HA T hT).trans (div_le_div_of_nonneg_right (by linarith) ht.le)
    · have ha : a=3/4 := by norm_num [a,parityExp_of_odd ho]
      rw [ha]
      exact (HB T hT).trans (div_le_div_of_nonneg_right (by linarith) ht.le)
  have hq₀ : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hl : Real.log ((q:ℝ)*T/(2*Real.pi*Real.exp 1))=Real.log (q:ℝ)+Real.log (T/(2*Real.pi*Real.exp 1)) := by
    rw [mul_div_assoc,Real.log_mul hq₀ (by positivity)]
  have he : characterGammaPhase χ T-
      ((T/Real.pi)*Real.log ((q:ℝ)*T/(2*Real.pi*Real.exp 1))+(2*(parityExp χ:ℝ)-1)/4)=2*v a := by
    rw [hl,characterGammaPhase,Real.log_div hq₀ Real.pi_ne_zero]
    dsimp only [v,a,thetaMain]
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end AnalyticNumberTheory.DirichletLFunctions
