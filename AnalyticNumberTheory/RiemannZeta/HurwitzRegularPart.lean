import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZeta

/-! # The entire function obtained by subtracting the Hurwitz pole -/

noncomputable section
open Complex Filter Set HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- Entire continuation of the difference between Hurwitz zeta and its polar
term 1/(s-1), with the analytic finite part assigned at s=1. -/
def hurwitzZetaRegularPart (a : UnitAddCircle) (s : ℂ) : ℂ :=
  (hurwitzZeta a s-hurwitzZeta 0 s)+riemannZeta₀ s

/-- Subtraction of the common simple pole leaves an entire function. -/
theorem differentiable_hurwitzZetaRegularPart (a : UnitAddCircle) :
    Differentiable ℂ (hurwitzZetaRegularPart a) :=
  (differentiable_hurwitzZeta_sub_hurwitzZeta a 0).add differentiable_riemannZeta₀

/-- Decomposition into the reciprocal linear pole and its entire regular part. -/
theorem hurwitzZeta_eq_pole_add_regularPart (a : UnitAddCircle) {s : ℂ} (hs : s≠1) :
    hurwitzZeta a s=(s-1)⁻¹+hurwitzZetaRegularPart a s := by
  rw [hurwitzZetaRegularPart,hurwitzZeta_zero,riemannZeta_eq_inv_sub_add hs]
  ring

/-- The regular part at the unshifted point is the ordinary Riemann regular part. -/
theorem hurwitzZetaRegularPart_zero (s : ℂ) : hurwitzZetaRegularPart 0 s=riemannZeta₀ s := by
  simp [hurwitzZetaRegularPart]

/-- Punctured limit defining the finite part at the Hurwitz pole. -/
theorem tendsto_hurwitzZeta_minus_pole (a : UnitAddCircle) :
    Tendsto (fun s : ℂ => hurwitzZeta a s-(s-1)⁻¹) (𝓝[≠] 1) (𝓝 (hurwitzZetaRegularPart a 1)) := by
  apply ((differentiable_hurwitzZetaRegularPart a 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : s≠1)
  rw [hurwitzZeta_eq_pole_add_regularPart a hs];abel

end AnalyticNumberTheory.RiemannZeta
