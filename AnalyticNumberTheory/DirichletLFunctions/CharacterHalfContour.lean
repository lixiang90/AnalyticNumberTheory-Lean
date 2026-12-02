import AnalyticNumberTheory.DirichletLFunctions.ZeroCounting

/-! # The exact right-half contour for the symmetric zero count -/

noncomputable section

open Complex Real Set MeasureTheory
open scoped ComplexConjugate

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Logarithmic differentiation respects conjugation of both the character and the point. -/
theorem logDeriv_completedLFunction_star_conj (hn : χ ≠ 1) (s : ℂ) :
    logDeriv (star χ).completedLFunction (conj s)=conj (logDeriv χ.completedLFunction s) := by
  have he : (star χ).completedLFunction = conj ∘ χ.completedLFunction ∘ conj := by
    ext z; simpa using completedLFunction_star_conj hn (conj z)
  simp only [logDeriv_apply,he,deriv_conj_conj,Function.comp_apply,Complex.conj_conj,map_div₀]

/-- Three oriented segments suffice for the full open-strip zero count. The two
horizontal edges end on the critical line and the vertical edge has real part two. -/
theorem zeroCountL_half_contour {T : ℝ} (hT : 0<T) (hp : χ.IsPrimitive) (hq : 2≤q)
    (hn : ∀ ρ ∈ CriticalStripZerosL χ, ρ.im≠T ∧ ρ.im≠-T) :
    let D := logDeriv χ.completedLFunction
    let H (t : ℝ) := ∫ x in (1/2:ℝ)..2, (D ((x:ℂ)+(t:ℂ)*I)).im
    Real.pi*(zeroCountL χ T:ℝ) = H (-T)-H T+(∫ t in (-T)..T, (D (2+(t:ℂ)*I)).re)+T*Real.log (q:ℝ) := by
  let H (ψ : DirichletCharacter ℂ q) (t : ℝ) := ∫ x in (1/2:ℝ)..2,
    (logDeriv ψ.completedLFunction ((x:ℂ)+(t:ℂ)*I)).im
  let V (ψ : DirichletCharacter ℂ q) := ∫ t in (-T)..T,
    (logDeriv ψ.completedLFunction (2+(t:ℂ)*I)).re
  have hχ := isPrimitive_ne_one hp hq
  have hstar (x t : ℝ) : logDeriv (star χ).completedLFunction ((x:ℂ)+((-t:ℝ):ℂ)*I)=
      conj (logDeriv χ.completedLFunction ((x:ℂ)+(t:ℂ)*I)) := by
    rw [show (x:ℂ)+((-t:ℝ):ℂ)*I=conj ((x:ℂ)+(t:ℂ)*I) by simp]
    exact logDeriv_completedLFunction_star_conj hχ _
  have hH (t : ℝ) : H (star χ) (-t) = -H χ t := by
    dsimp only [H]
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    exact congrArg Complex.im (hstar x t)
  have hV : V (star χ)=V χ := by
    calc V (star χ) = ∫ t in (-T)..T, (logDeriv χ.completedLFunction (2+((-t:ℝ):ℂ)*I)).re := by
           apply intervalIntegral.integral_congr
           intro t _
           have hh := congrArg Complex.re (hstar 2 (-t))
           simpa only [neg_neg,Complex.ofReal_ofNat,Complex.conj_re] using hh
         _ = V χ := by
           have hh := intervalIntegral.integral_comp_neg (fun t : ℝ => (logDeriv χ.completedLFunction (2+(t:ℂ)*I)).re)
             (a:=-T) (b:=T)
           simpa only [V,neg_neg] using hh
  have h := zeroCountL_right_half_contours hp hq hT hn
  change 2*Real.pi*(zeroCountL χ T:ℝ) = H χ (-T)-H (star χ) T-H χ T+H (star χ) (-T)+
    V χ+V (star χ)+2*T*Real.log (q:ℝ) at h
  have hh := hH (-T)
  rw [neg_neg] at hh
  rw [hh,hH T,hV] at h
  change Real.pi*(zeroCountL χ T:ℝ) = H χ (-T)-H χ T+V χ+T*Real.log (q:ℝ)
  linarith

end AnalyticNumberTheory.DirichletLFunctions
