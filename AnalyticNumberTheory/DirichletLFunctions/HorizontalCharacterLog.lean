import AnalyticNumberTheory.DirichletLFunctions.CharacterLogWindow

/-! # The Euler-normalized horizontal logarithm of a character L-function -/

noncomputable section

open Complex Real Finset Set
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The holomorphic zero-free factor in logarithmic coordinates for a fixed ordinate window. -/
def characterLogRemainder (hp : χ.IsPrimitive) (hq : 2≤q) (t : ℝ) : ℂ→ℂ :=
  Classical.choose (exists_characterLogRemainder hp hq t)

/-- Restoring the principal logarithms to the analytic remainder fixes the branch
on a horizontal neighborhood, including the upper lip of every individual logarithmic cut. -/
def characterWindowLog (hp : χ.IsPrimitive) (hq : 2≤q) (t : ℝ) (s : ℂ) : ℂ :=
  characterLogRemainder hp hq t s+characterPrincipalZeroLogs χ t s

/-- At a regular point in the horizontal domain the exponential equals the ordinary
L-function, even when the point is on a leftward ray from a zero. -/
theorem exp_characterWindowLog (hp : χ.IsPrimitive) (hq : 2≤q) {t : ℝ} {s : ℂ}
    (hs : s∈characterLogDomain t) (hL : χ.LFunction s≠0) :
    Complex.exp (characterWindowLog hp hq t s)=χ.LFunction s := by
  have H := Classical.choose_spec (exists_characterLogRemainder hp hq t)
  have he : (∑ p ∈ characterLogWindow χ t, (analyticOrderNatAt χ.LFunction p:ℂ)*Complex.log (s-p)) =
      characterPrincipalZeroLogs χ t s := by
    rw [sum_characterLogWindow hp hq t (fun p => Complex.log (s-p))]
    simp only [characterPrincipalZeroLogs,sub_neg_eq_add]
  have hn (p : ℂ) (h : p∈characterLogWindow χ t) : s≠p := fun e => hL (e ▸ (characterLogWindow_zeros hp hq t).1 p h)
  rw [characterWindowLog,Complex.exp_add,←he,exp_sum_log_linear_factors _ _ hn,mul_comm]
  exact (H.2.2.1 s hs).symm

/-- On the intersection with Re(s)>1 every horizontal branch agrees with the
absolute-convergence Euler logarithm. This also fixes the normalization for complex characters. -/
theorem characterWindowLog_eq_EulerLog (hp : χ.IsPrimitive) (hq : 2≤q) {t : ℝ} {s : ℂ}
    (hs : s∈characterLogDomain t) (hr : 1<s.re) : characterWindowLog hp hq t s=characterEulerLog χ s := by
  let U := characterLogDomain t
  let V : Set ℂ := {z | 1<z.re} ∩ ({z | t-1<z.im} ∩ {z | z.im<t+1})
  let a : ℂ := 3+(t:ℂ)*I
  have hv : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hc : Convex ℝ V := (convex_halfSpace_re_gt 1).inter
    ((convex_halfSpace_im_gt (t-1)).inter (convex_halfSpace_im_lt (t+1)))
  have hVU : V ⊆ U := fun z hz => ⟨by have h := hz.1; change 1<z.re at h; change -(7/4:ℝ)<z.re; linarith,hz.2⟩
  have hV₁ (z : ℂ) (hz : z∈V) : 1<z.re := hz.1
  have ha : a∈V := by change 1<a.re ∧ t-1<a.im ∧ a.im<t+1; simp [a]
  have H := Classical.choose_spec (exists_characterLogRemainder hp hq t)
  have hrem : ContinuousOn (characterLogRemainder hp hq t) V := H.1.continuousOn.mono hVU
  have hcont : ContinuousOn (characterWindowLog hp hq t) V := by
    apply hrem.add
    change ContinuousOn (fun z => Complex.log (z+(parityExp χ:ℂ))+
      ∑ ρ ∈ characterZeroWindow χ t 1, (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*Complex.log (z-(ρ:ℂ))) V
    apply ContinuousOn.add
    · apply (continuous_id.add continuous_const).continuousOn.clog
      intro z hz
      exact Or.inl (by change 0<(z+(parityExp χ:ℂ)).re; rw [add_re,natCast_re]; linarith [hV₁ z hz,Nat.cast_nonneg (α:=ℝ) (parityExp χ)])
    · apply continuousOn_finsetSum
      intro ρ _
      apply continuousOn_const.mul
      apply (continuous_id.sub continuous_const).continuousOn.clog
      intro z hz
      exact Or.inl (by change 0<(z-(ρ:ℂ)).re; rw [sub_re]; linarith [hV₁ z hz,ρ.property.2.1])
  have hEuler : ContinuousOn (characterEulerLog χ) V := fun z hz => (hasDerivAt_characterEulerLog χ (hV₁ z hz)).continuousAt.continuousWithinAt
  have hbase : characterWindowLog hp hq t a=characterEulerLog χ a := by
    change Classical.choose (exists_characterLogRemainder hp hq t) a+_=_
    rw [H.2.1,sub_add_cancel]
  apply eqOn_holomorphic_logarithms hv hc.isPreconnected
    (DirichletCharacter.differentiable_LFunction (isPrimitive_ne_one hp hq)).differentiableOn hcont hEuler
    (fun z hz => exp_characterWindowLog hp hq (hVU hz) (χ.LFunction_ne_zero_of_one_le_re (.inl (isPrimitive_ne_one hp hq)) (hV₁ z hz).le))
    (fun z hz => exp_characterEulerLog χ (hV₁ z hz)) ha hbase
  exact ⟨hr,hs.2⟩

end AnalyticNumberTheory.DirichletLFunctions
