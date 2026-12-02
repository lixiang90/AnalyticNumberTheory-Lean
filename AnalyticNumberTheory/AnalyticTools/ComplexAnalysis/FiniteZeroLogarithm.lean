import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.EntireZeroFactors
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.LogarithmBranch

/-! # Holomorphic logarithms after removing finitely many zeros -/

noncomputable section

open Complex Finset Set

namespace AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

/-- Exponentiating the multiplicity-weighted principal logarithms recovers the
finite product, for any regular point and with the usual principal values on the cut. -/
theorem exp_sum_log_linear_factors (Z : Finset ℂ) (m : ℂ→ℕ) {s : ℂ} (hs : ∀ p ∈ Z, s≠p) :
    Complex.exp (∑ p ∈ Z, (m p:ℂ)*Complex.log (s-p))=∏ p ∈ Z, (s-p)^(m p) := by
  rw [Complex.exp_sum]
  apply prod_congr rfl
  intro p hp
  rw [Complex.exp_nat_mul,Complex.exp_log (sub_ne_zero.mpr (hs p hp))]

/-- On a simply connected open region, remove a finite set containing every zero
of an entire function in the region. The remainder has a holomorphic logarithm even at
the removed zeros, normalized by a prescribed logarithm of the original function at a. -/
theorem exists_normalized_logarithmic_remainder {U : Set ℂ} (ho : IsOpen U) (hc : IsSimplyConnected U)
    (Z : Finset ℂ) {f : ℂ→ℂ} (hf : Differentiable ℂ f) (hZ : ∀ p ∈ Z, f p=0)
    (hcover : ∀ z ∈ U, f z=0 → z ∈ Z) {a w : ℂ} (ha : a∈U) (hw : Complex.exp w=f a) :
    ∃ g : ℂ→ℂ, DifferentiableOn ℂ g U ∧
      g a=w-∑ p ∈ Z, (analyticOrderNatAt f p:ℂ)*Complex.log (a-p) ∧
      (∀ s ∈ U, f s=(∏ p ∈ Z, (s-p)^(analyticOrderNatAt f p))*Complex.exp (g s)) ∧
      ∀ s ∈ U, f s≠0 → deriv g s=logDeriv f s-
        ∑ p ∈ Z, (analyticOrderNatAt f p:ℂ)*(s-p)⁻¹ := by
  classical
  let m := analyticOrderNatAt f
  let P : ℂ→ℂ := ∏ p ∈ Z, (fun z : ℂ => (z-p)^(m p))
  have hP (z : ℂ) : P z=∏ p ∈ Z, (z-p)^(m p) := Finset.prod_apply ..
  have hPa (z : ℂ) : DifferentiableAt ℂ P z := by dsimp only [P]; fun_prop
  have hne {z : ℂ} (hz : f z≠0) : ∀ p∈Z, z≠p := fun p hp he => hz (he ▸ hZ p hp)
  have hfa : f a≠0 := hw ▸ Complex.exp_ne_zero _
  have hf₀ : f≠0 := fun he => hfa (by simp [he])
  obtain ⟨u,hu,hu₀,HF⟩ := factor_entire_finite_zeros U Z hf hf₀ hcover
  have hprod {z : ℂ} (hz : f z≠0) : P z≠0 := by
    rw [hP]; exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (sub_ne_zero.mpr (hne hz p hp))
  have Hf : f=P*u := funext (fun z => by rw [Pi.mul_apply,hP]; exact HF z)
  let W := w-∑ p ∈ Z, (m p:ℂ)*Complex.log (a-p)
  have hW : Complex.exp W=u a := by
    rw [show Complex.exp W=Complex.exp w/Complex.exp (∑ p ∈ Z, (m p:ℂ)*Complex.log (a-p)) from Complex.exp_sub ..,
      hw,exp_sum_log_linear_factors Z m (hne hfa),←hP,HF a,←hP,mul_div_cancel_left₀ _ (hprod hfa)]
  obtain ⟨g,hga,hgexp,hgd⟩ := exists_holomorphic_logarithm ho hc hu.differentiableOn hu₀ ha hW
  refine ⟨g,fun z hz => (hgd z hz).differentiableAt.differentiableWithinAt,hga,?_,?_⟩
  · intro s hs; rw [hgexp s hs]; exact HF s
  · intro s hs hfs
    have hd := logDeriv_mul (f:=P) (g:=u) s (hprod hfs) (hu₀ s hs) (hPa s) (hu s)
    rw [←Hf] at hd
    have hP' : logDeriv P s=∑ p ∈ Z, (m p:ℂ)*(s-p)⁻¹ := by
      dsimp only [P]
      rw [logDeriv_prod (f:=fun p (z:ℂ) => (z-p)^(m p)) (x:=s) (s:=Z) (fun p hp => pow_ne_zero _ (sub_ne_zero.mpr (hne hfs p hp))) (by intros; fun_prop)]
      refine sum_congr rfl fun p _ => ?_
      rw [logDeriv_fun_pow (by fun_prop)]
      simp [logDeriv_apply]
    rw [hP'] at hd
    rw [(hgd s hs).deriv]
    change logDeriv u s = _
    linear_combination hd.symm

end AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
