import AnalyticNumberTheory.DirichletLFunctions.CharacterArgument
import AnalyticNumberTheory.DirichletLFunctions.CharacterHalfContour
import AnalyticNumberTheory.DirichletLFunctions.CharacterCompletedLogarithm

/-! # Exact Riemann–von Mangoldt formula with the character argument -/

noncomputable section

open Complex Real Set MeasureTheory

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem horizontal_mem_logDomain {x : ℝ} (hx : 0<x) (t : ℝ) :
    (x:ℂ)+(t:ℂ)*I∈characterLogDomain t := by
  change -(7/4:ℝ)<((x:ℂ)+(t:ℂ)*I).re ∧ t-1<((x:ℂ)+(t:ℂ)*I).im ∧ ((x:ℂ)+(t:ℂ)*I).im<t+1
  simp only [add_re,add_im,ofReal_re,ofReal_im,mul_I_re,mul_I_im,neg_zero,add_zero,zero_add]
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem horizontal_window_cuts {t : ℝ} (ht : t≠0) (hn : ∀ ρ ∈ CriticalStripZerosL χ, ρ.im≠t)
    (x : ℝ) (p : ℂ) (hp : p∈characterLogWindow χ t) : (x:ℂ)+(t:ℂ)*I-p∈slitPlane := by
  apply Or.inr
  rw [sub_im,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,sub_ne_zero]
  rcases Finset.mem_insert.mp hp with rfl|h
  · simpa using ht
  · obtain ⟨h₀,h₁,_,_,hL⟩ := (mem_criticalStripZeroFinset χ).mp h
    exact (hn p ⟨h₀,h₁,hL⟩).symm

set_option maxHeartbeats 600000 in
/-- Exact symmetric count of open-strip zeros, with multiplicities, at every
positive height for which neither edge passes through a zero. Both arguments
are continued horizontally from the Euler product for the same character. -/
theorem zeroCountL_eq_gammaPhase_add_argumentS (hp : χ.IsPrimitive) (hq : 2≤q)
    {T : ℝ} (hT : 0<T) (hn : ∀ ρ ∈ CriticalStripZerosL χ, ρ.im≠T ∧ ρ.im≠-T) :
    (zeroCountL χ T:ℝ) = characterGammaPhase χ T+characterArgumentS hp hq T := by
  let F := χ.completedLFunction
  let B := fun (t : ℝ) (z : ℂ) => characterArchimedeanLog χ z+characterWindowLog hp hq t z
  let E := fun z : ℂ => characterArchimedeanLog χ z+characterEulerLog χ z
  let P := fun (x t : ℝ) => (x:ℂ)+(t:ℂ)*I
  have hF := differentiable_completedLFunction_of_ne_one (isPrimitive_ne_one hp hq)
  have hd (s : ℂ) (hs : F s≠0) : ContinuousAt (logDeriv F) s :=
    ((hF.contDiff (n:=1)).continuous_deriv le_rfl).continuousAt.div (hF s).continuousAt hs
  have hhor (t : ℝ) (ht : t≠0) (hno : ∀ ρ ∈ CriticalStripZerosL χ, ρ.im≠t) :
      (∫ x in (1/2:ℝ)..2, (logDeriv F (P x t)).im) = (B t (P 2 t)).im-(B t (P (1/2) t)).im := by
    have hpath : Continuous (fun x : ℝ => P x t) := Complex.continuous_ofReal.add continuous_const
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => (B t (P x t)).im)
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      have hx₀ : 0<x := by linarith [hx.1]
      have hx' : 0<(P x t).re := by simpa [P] using hx₀
      have hder := hasDerivAt_completedWindowLog hp hq hx' (horizontal_mem_logDomain hx₀ t)
        (horizontal_window_cuts ht hno x)
      have hh : HasDerivAt (fun x : ℝ => B t (P x t)) (logDeriv F (P x t)) x := by
        simpa only [B,P,F,Function.comp_apply,id_eq,mul_one] using (hder.comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).add_const ((t:ℂ)*I))).comp_ofReal
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hh
    · apply ContinuousOn.intervalIntegrable
      intro x _
      have hne : F (P x t)≠0 := fun he => hno _ ((completedLFunction_eq_zero_iff_criticalStrip hp hq _).mp he) (by simp [P])
      exact (Complex.continuous_im.continuousAt.comp ((hd _ hne).comp (f:=fun u => P u t) hpath.continuousAt)).continuousWithinAt
  have hvert : (∫ t in (-T)..T, (logDeriv F (P 2 t)).re) = (E (P 2 T)).im-(E (P 2 (-T))).im := by
    have hpath : Continuous (P 2) := by dsimp [P]; fun_prop
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => (E (P 2 t)).im)
    · intro t _
      have hr : 1<(P 2 t).re := by norm_num [P]
      have hlin : HasDerivAt (fun z : ℂ => 2+z*I) I (t:ℂ) :=
        (((hasDerivAt_id (t:ℂ)).mul_const I).const_add 2).congr_deriv (by simp)
      have hh : HasDerivAt (fun v : ℝ => E (P 2 v)) (logDeriv F (P 2 t)*I) t := by
        simpa only [P,E,F,Function.comp_apply,Complex.ofReal_ofNat] using ((hasDerivAt_completedEulerLog χ hq hr).comp (t:ℂ) hlin).comp_ofReal
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hh).congr_deriv (by simp)
    · apply ContinuousOn.intervalIntegrable
      intro t _
      have hne : F (P 2 t)≠0 := DirichletCharacter.completedLFunction_ne_zero_of_one_le_re _
        (Or.inl (isPrimitive_ne_one hp hq)) (by simp [P])
      exact (Complex.continuous_re.continuousAt.comp ((hd _ hne).comp (f:=P 2) hpath.continuousAt)).continuousWithinAt
  have hedge (t : ℝ) : B t (P 2 t)=E (P 2 t) := by
    dsimp only [B,E]
    rw [characterWindowLog_eq_EulerLog hp hq (horizontal_mem_logDomain (by norm_num : (0:ℝ)<2) t) (by norm_num [P])]
  have h := zeroCountL_half_contour hT hp hq hn
  change Real.pi*(zeroCountL χ T:ℝ) = (∫ x in (1/2:ℝ)..2, (logDeriv F (P x (-T))).im)-
    (∫ x in (1/2:ℝ)..2, (logDeriv F (P x T)).im)+(∫ t in (-T)..T, (logDeriv F (P 2 t)).re)+_ at h
  rw [hhor (-T) (neg_ne_zero.mpr hT.ne') (fun ρ hρ => (hn ρ hρ).2),
    hhor T hT.ne' (fun ρ hρ => (hn ρ hρ).1),hvert,hedge,hedge] at h
  have hcrit (t : ℝ) : P (1/2) t=(1/2:ℂ)+(t:ℂ)*I := by simp [P]
  simp only [hcrit,B,Complex.add_im] at h
  have hg := characterArchimedeanLog_critical_difference χ T
  have he : (zeroCountL χ T:ℝ)-characterGammaPhase χ T=characterArgumentS hp hq T := by
    unfold characterArgumentS
    apply (eq_div_iff Real.pi_ne_zero).mpr
    linarith only [h,hg]
  linarith only [he]

/-- Sharp uniform Riemann–von Mangoldt formula retaining the two-sided character
argument and the parity constant, with an absolute O(1/T) remainder. -/
theorem zeroCountL_riemannVonMangoldt_with_argument :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
      (hp : χ.IsPrimitive) (hq : 2≤q) (T : ℝ), 2≤T →
      (∀ ρ ∈ CriticalStripZerosL χ, ρ.im≠T ∧ ρ.im≠-T) →
      |(zeroCountL χ T:ℝ)-((T/Real.pi)*Real.log ((q:ℝ)*T/(2*Real.pi*Real.exp 1))+
        (2*(parityExp χ:ℝ)-1)/4+characterArgumentS hp hq T)| ≤ C/T := by
  obtain ⟨C,hC,H⟩ := characterGammaPhase_asymptotic
  refine ⟨C,hC,fun {q} _ {χ} hp hq T ht hn => ?_⟩
  rw [zeroCountL_eq_gammaPhase_add_argumentS hp hq (by linarith) hn,add_sub_add_right_eq_sub]
  exact H χ T ht

end AnalyticNumberTheory.DirichletLFunctions
