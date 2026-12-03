import AnalyticNumberTheory.AnalyticTools.HankelMellin
import AnalyticNumberTheory.AnalyticTools.MellinTail
import AnalyticNumberTheory.RiemannZeta.HurwitzMellinEstimates

/-! # Hankel's integral for the real-shift Hurwitz zeta function -/

noncomputable section
open Set Real Complex MeasureTheory
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.RiemannZeta

/-- A logarithmic radius whose circle encloses only the simple kernel
pole at zero, with the simple-pole majorant valid throughout the disk. -/
def HurwitzHankelRadius (a X : ℝ) : Prop :=
  ∀ z : ℂ, 0<‖z‖ → ‖z‖≤Real.exp X → DifferentiableAt ℂ (hurwitzMellinKernel a) z ∧
    ‖z‖*‖hurwitzMellinKernel a z‖≤2

/-- Admissible Hankel circles exist for every real shift. -/
theorem exists_hurwitzHankelRadius (a : ℝ) : ∃ X, HurwitzHankelRadius a X := by
  obtain ⟨r,hr,H⟩ := exists_hurwitzMellinKernel_disk a
  exact ⟨Real.log r,by simpa only [HurwitzHankelRadius,Real.exp_log hr] using H⟩

/-- The circle together with both sides of the positive ray on the
continuous logarithm from argument zero to two pi. -/
def hurwitzHankel (a X : ℝ) (s : ℂ) : ℂ :=
  hankelMellinArc (hurwitzMellinKernel a) s X+(Complex.exp (s*(2*π*I))-1)*
    ∫ t : ℝ in Ioi (Real.exp X),hurwitzMellinKernel a t*(t:ℂ)^(s-1)

/-- For a positive shift the Hankel contour integral is entire in
the complex weight. -/
theorem differentiable_hurwitzHankel {a X : ℝ} (ha : 0<a) (hX : HurwitzHankelRadius a X) :
    Differentiable ℂ (hurwitzHankel a X) := by
  apply Differentiable.add
  · exact differentiable_hankelMellinArc _ _ fun z hz => (hX z (hz.symm ▸ Real.exp_pos X) hz.le).1.continuousAt
  · apply Differentiable.mul (by fun_prop)
    apply differentiable_mellinTail ha (Real.exp_pos X) _ (hurwitzMellinKernel_isBigO_atTop a)
    intro t ht
    exact ((differentiableAt_hurwitzMellinKernel a (show 0<(t:ℂ).re from (Real.exp_pos X).trans_le ht)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt

/-- Shrinking the contour on Re s > 1 gives the monodromy jump times
the classical Γ(s)ζ(s,a) integral, for the full Dirichlet-series range. -/
theorem hurwitzHankel_eq_on_right {a X : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hX : HurwitzHankelRadius a X)
    {s : ℂ} (hs : 1<s.re) :
    hurwitzHankel a X s = (Complex.exp (s*(2*π*I))-1)*(Complex.Gamma s*HurwitzZeta.hurwitzZeta a s) := by
  have hi := integrable_hurwitzMellinKernel ha.1 hs
  have h₁ := hi.mono_set (show Ioc 0 (Real.exp X)⊆Ioi 0 from fun _ ht => ht.1)
  have h₂ := hi.mono_set (Ioi_subset_Ioi (Real.exp_pos X).le)
  have harc := hankelMellinArc_eq_of_order (K:=hurwitzMellinKernel a) (C:=2) hs
    (fun z hz hr => (hX z hz hr).1) (fun z hz hr => by simpa only [Real.rpow_one] using (hX z hz hr).2) h₁
  have hfull : (∫ t : ℝ in Ioi 0, hurwitzMellinKernel a t*(t:ℂ)^(s-1)) =
      Complex.Gamma s*HurwitzZeta.hurwitzZeta a s := by
    simpa only [mellin,smul_eq_mul,mul_comm] using mellin_hurwitzMellinKernel ha hs
  rw [hurwitzHankel,harc,intervalIntegral.integral_of_le (Real.exp_pos X).le,←hfull,
    ←Ioc_union_Ioi_eq_Ioi (Real.exp_pos X).le,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h₁ h₂,mul_add]

end AnalyticNumberTheory.RiemannZeta
