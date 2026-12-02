import AnalyticNumberTheory.DirichletLFunctions.FirstTrivialPole
import AnalyticNumberTheory.DirichletLFunctions.TrivialZeroDerivatives

/-! # The constant term of the primitive logarithmic derivative at zero -/

noncomputable section

open Complex Filter
open scoped Topology
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Constant term of the Laurent expansion of L'/L at the origin, including the odd
parity correction and the conductor normalization of the completed Hadamard constant. -/
def characterOriginConstant (χ : DirichletCharacter ℂ q) : ℂ :=
  logDeriv (characterXi χ) 0 + ((Real.eulerMascheroniConstant : ℂ) +
    (Real.log Real.pi : ℂ) - (Real.log (q : ℝ) : ℂ))/2 + (parityExp χ : ℂ)*(Real.log 2 : ℂ)

/-- The logarithmic derivative of a primitive symmetric completion is analytic at zero. -/
theorem analyticAt_logDeriv_characterXi_zero (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    AnalyticAt ℂ (logDeriv (characterXi χ)) 0 := by
  have hd : Differentiable ℂ (characterXi χ) := by
    intro z
    have h := (((hasDerivAt_id z).add_const (parityExp χ : ℂ)).div_const (2 : ℂ)).const_cpow
      (c := (q : ℂ)) (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    exact h.differentiableAt.mul (differentiable_completedLFunction_of_ne_one (isPrimitive_ne_one hp hq) z)
  have hX : characterXi χ 0 ≠ 0 := mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))
    (completedLFunction_ne_zero_of_re_nonpos_of_isPrimitive hp hq (s := 0) (by simp))
  exact (hd.analyticAt 0).deriv.div (hd.analyticAt 0) hX

/-- At zero, L'/L is (1−κ)/s plus an analytic germ with explicitly given constant term.
For odd characters this is the actual value at zero. -/
theorem exists_analytic_logDeriv_LFunction_origin (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = characterOriginConstant χ ∧
      logDeriv χ.LFunction =ᶠ[𝓝[≠] 0] fun z => (1-(parityExp χ : ℂ))/z+g z := by
  have hn := isPrimitive_ne_one hp hq
  have hA := (differentiable_LFunction_of_ne_one hn).analyticAt (0:ℂ)
  rcases χ.even_or_odd with he|ho
  · have hk := parityExp_of_even he
    let g (s : ℂ) := logDeriv (characterXi χ) s -
      ((Real.log (q : ℝ) : ℂ)-(Real.log Real.pi : ℂ)+AnalyticTools.Gamma.digamma (s/2+1))/2
    have hG : AnalyticAt ℂ (fun s : ℂ => AnalyticTools.Gamma.digamma (s/2+1)) 0 := by
      have hd := analyticOnNhd_digamma (1 : ℂ) (mem_nonPoleSet_of_re_pos (by norm_num))
      apply AnalyticAt.comp (g := AnalyticTools.Gamma.digamma) (f := fun s : ℂ => s/2+1)
      · simpa using hd
      · fun_prop
    refine ⟨g,(analyticAt_logDeriv_characterXi_zero hp hq).sub
      (((analyticAt_const.sub analyticAt_const).add hG).div_const),?_,?_⟩
    · simp [g, characterOriginConstant, hk, AnalyticTools.Gamma.digamma_one]
      ring
    · have hm : analyticOrderAt χ.LFunction 0 = 1 := by
        simpa [hk] using analyticOrderAt_LFunction_trivial_zero hp hq 0
      have hne := hA.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h =>
        (show analyticOrderAt χ.LFunction 0 ≠ ⊤ by rw [hm]; simp) (analyticOrderAt_eq_top.mpr h)
      filter_upwards [hne] with z hz
      have H := logDeriv_characterXi_sub_regularized_LFunction hn hq hz
      simp only [hk, Nat.cast_zero, add_zero] at H
      simp only [g, hk, Nat.cast_zero, sub_zero, one_div]
      linear_combination -H
  · have hk := parityExp_of_odd ho
    have hL : χ.LFunction 0 ≠ 0 := by
      rw [LFunction_eq_completed_div_gammaFactor χ 0 (.inr (by omega))]
      apply div_ne_zero (completedLFunction_ne_zero_of_re_nonpos_of_isPrimitive hp hq (by simp))
      rw [gammaFactor_eq_Gammaℝ,hk]
      simp
    refine ⟨logDeriv χ.LFunction,hA.deriv.div hA hL,?_,?_⟩
    · have H := logDeriv_characterXi_sub_LFunction hn hq hL
      simp only [hk,Nat.cast_one,zero_add,AnalyticTools.Gamma.digamma_one_half] at H
      rw [show Complex.log 2 = (Real.log 2 : ℂ) by simp] at H
      simp only [characterOriginConstant,hk,Nat.cast_one,one_mul]
      linear_combination -H
    · simp [hk]

end AnalyticNumberTheory.DirichletLFunctions
