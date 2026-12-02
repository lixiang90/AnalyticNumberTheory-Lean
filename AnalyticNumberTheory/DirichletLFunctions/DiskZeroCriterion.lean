import AnalyticNumberTheory.DirichletLFunctions.CharacterLandauDisks

/-! # A numerical zero-free width from two Dirichlet disk bounds -/

noncomputable section

open Complex Real

namespace AnalyticNumberTheory.DirichletLFunctions

/-- If the disk errors spend at most one tenth each of the available
pole scale, the horizontal interval of width h/10 is zero-free. -/
theorem LFunction_zero_free_of_disk_bounds {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {β t h R M C : ℝ} (ht : t ≠ 0) (hh : 0<h) (hR : 0<R) (hwidth : h≤R/4)
    (h₁ : LFunctionDiskBound χ h t R M) (h₂ : LFunctionDiskBound (χ^2) h (2*t) R M)
    (hp : (-deriv riemannZeta ((1+h:ℝ):ℂ)/riemannZeta ((1+h:ℝ):ℂ)).re ≤ 1/h+C)
    (hC : 3*C*h ≤ 1/10) (hM : (20/R*Real.log M)*h ≤ 1/10) (hβ : 1-h/10 ≤ β) :
    χ.LFunction ((β:ℂ)+t*I) ≠ 0 := by
  by_cases hright : 1 ≤ β
  · have hn : (β:ℂ)+t*I ≠ 1 := fun e => ht (by simpa using congrArg Complex.im e)
    exact χ.LFunction_ne_zero_of_one_le_re (.inr hn) (by simpa using hright)
  intro hz
  have hβ' := lt_of_not_ge hright
  have hg := LFunction_local_zero_inequality χ hh hR hβ' (by linarith) hz h₁ h₂ hp
  have hden : 1+h-β ≤ 11*h/10 := by linarith only [hβ]
  have hpos : 0 < 1+h-β := by linarith
  have hsmall : (40/11:ℝ)/h ≤ 4/(1+h-β) := by
    apply (div_le_div₀ (by norm_num : (0:ℝ)≤4) le_rfl hpos hden).trans_eq'
    ring
  have H := mul_le_mul_of_nonneg_right (hsmall.trans hg) hh.le
  rw [add_mul,add_mul,div_mul_cancel₀ _ hh.ne',div_mul_cancel₀ _ hh.ne'] at H
  linarith only [H,hC,hM]

end AnalyticNumberTheory.DirichletLFunctions
