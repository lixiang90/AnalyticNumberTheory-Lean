import AnalyticNumberTheory.RiemannZeta.PeriodicZetaFourier
import Mathlib.Analysis.Normed.Module.Connected

/-! # Uniqueness for the normalized Hurwitz Fourier equation -/

noncomputable section
open Set Real Complex Filter HurwitzZeta
open scoped Topology
namespace AnalyticNumberTheory.RiemannZeta

/-- A local proof of the normalized Hurwitz Fourier identity at one ordinary
point determines it throughout its common domain of holomorphy. -/
theorem hurwitzZeta_div_gamma_of_fourier_germ {a : UnitAddCircle} {w v : ℂ}
    (hw : w≠0) (hwa : w≠1 ∨ a≠0)
    (near : (fun z : ℂ => hurwitzZeta a (1-z)/Complex.Gamma z) =ᶠ[𝓝 w] hurwitzFourierFactor a)
    (h₀ : v≠0) (h₁ : v≠1 ∨ a≠0) :
    hurwitzZeta a (1-v)/Complex.Gamma v=hurwitzFourierFactor a v := by
  let U := {z : ℂ | z≠0 ∧ (z≠1 ∨ a≠0)}
  have hrank : 1<Module.rank ℝ ℂ := by norm_num [Complex.rank_real_complex]
  have hdom : IsOpen U ∧ IsPreconnected U := by
    by_cases haz : a=0
    · have he : U=({0,1}ᶜ : Set ℂ) := by ext z;simp [U,haz,not_or]
      rw [he]
      have hfin : ({0,1}:Set ℂ).Finite := (finite_singleton 1).insert 0
      exact ⟨hfin.isClosed.isOpen_compl,(hfin.countable.isConnected_compl_of_one_lt_rank hrank).isPreconnected⟩
    · have he : U=({0}ᶜ : Set ℂ) := by ext z;simp [U,haz]
      rw [he]
      exact ⟨isOpen_compl_singleton,(isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected⟩
  have hL : AnalyticOnNhd ℂ (fun z : ℂ => hurwitzZeta a (1-z)/Complex.Gamma z) U := by
    apply DifferentiableOn.analyticOnNhd _ hdom.1
    intro z hz
    have hn : 1-z≠1 := by intro e;apply hz.1;linear_combination -e
    have hd := (differentiableAt_hurwitzZeta a hn).comp z
      (show DifferentiableAt ℂ (fun u : ℂ => 1-u) z by fun_prop)
    apply DifferentiableAt.differentiableWithinAt
    change DifferentiableAt ℂ (fun u : ℂ => hurwitzZeta a (1-u)/Complex.Gamma u) z
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.mul
    · exact hd
    · exact Complex.differentiable_one_div_Gamma z
  have hR : AnalyticOnNhd ℂ (hurwitzFourierFactor a) U :=
    (show DifferentiableOn ℂ (hurwitzFourierFactor a) U from fun z hz =>
      (differentiableAt_hurwitzFourierFactor a hz.2).differentiableWithinAt).analyticOnNhd hdom.1
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hdom.2 ⟨hw,hwa⟩ near ⟨h₀,h₁⟩

end AnalyticNumberTheory.RiemannZeta
