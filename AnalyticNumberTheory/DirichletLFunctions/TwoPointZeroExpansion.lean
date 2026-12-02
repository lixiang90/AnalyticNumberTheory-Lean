import AnalyticNumberTheory.DirichletLFunctions.ConductorCompletion
import AnalyticNumberTheory.DirichletLFunctions.CharacterZeroSymmetry

/-! # Differences of logarithmic derivatives over distinct character zeros -/

noncomputable section

open Complex
open AnalyticNumberTheory.AnalyticTools.EntireFunctions

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The centered logarithmic derivative of the symmetric completion is the absolutely
convergent sum of centered poles over distinct zeros with their analytic multiplicities. -/
theorem hasSum_characterXi_centered_poles (hp : χ.IsPrimitive) (hq : 2 ≤ q) {s : ℂ}
    (hs : characterXi χ s ≠ 0) :
    HasSum (fun ρ : CriticalStripZerosL χ => (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*centeredPole (ρ:ℂ) s)
      (logDeriv (characterXi χ) s-logDeriv (characterXi χ) 0) := by
  obtain ⟨Z,_,H⟩ := exists_characterXi_hadamard hp hq
  have h2 : Summable (fun n => (‖Z.zero n‖^2)⁻¹) := by
    simpa only [Real.rpow_neg (norm_nonneg _),Real.rpow_two] using Z.summable_inv_rpow hp hq (p:=2) (by norm_num)
  have hP := summable_centeredPole Z.zero_ne_zero Z.finite_norm_le h2 s
  have he : logDeriv (characterXi χ) s-logDeriv (characterXi χ) 0=∑' n, centeredPole (Z.zero n) s := by
    rw [H s hs]; abel
  rw [he]
  apply (Z.hasSum_distinct (f:=fun z => centeredPole z s) hP.hasSum).congr_fun
  intro ρ
  rw [nsmul_eq_mul,analyticOrderNatAt_LFunction_eq_completedLFunction χ ρ.property.1 (.inl (isPrimitive_ne_one hp hq))]

/-- When the logarithmic derivatives at two regular points are subtracted, both the
Hadamard constant and the individual centering terms disappear. -/
theorem hasSum_characterXi_two_point_poles (hp : χ.IsPrimitive) (hq : 2 ≤ q) {s u : ℂ}
    (hs : characterXi χ s ≠ 0) (hu : characterXi χ u ≠ 0) :
    HasSum (fun ρ : CriticalStripZerosL χ => (analyticOrderNatAt χ.LFunction (ρ:ℂ):ℂ)*
      ((s-(ρ:ℂ))⁻¹-(u-(ρ:ℂ))⁻¹)) (logDeriv (characterXi χ) s-logDeriv (characterXi χ) u) := by
  have hne {w : ℂ} (hw : characterXi χ w ≠ 0) (ρ : CriticalStripZerosL χ) : w ≠ (ρ:ℂ) := by
    intro e
    have hF := (completedLFunction_eq_zero_iff_criticalStrip hp hq _).mpr ρ.property
    exact hw (by simp [characterXi,e,hF])
  have H := (hasSum_characterXi_centered_poles hp hq hs).sub (hasSum_characterXi_centered_poles hp hq hu)
  rw [sub_sub_sub_cancel_right] at H
  apply H.congr_fun
  intro ρ
  have hρ : (ρ:ℂ)≠0 := by
    intro e; have h := ρ.property.1; simp [e] at h
  rw [centeredPole_eq hρ (hne hs ρ),centeredPole_eq hρ (hne hu ρ)]
  simp only [one_div]
  ring

end AnalyticNumberTheory.DirichletLFunctions
