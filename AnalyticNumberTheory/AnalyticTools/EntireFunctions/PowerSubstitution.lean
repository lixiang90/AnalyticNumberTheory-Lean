import AnalyticNumberTheory.AnalyticTools.EntireFunctions.Order

/-! # Change of growth order under a positive integral power substitution -/

noncomputable section
open Complex
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

variable {f : ℂ → ℂ} {ρ : ℝ} {n : ℕ}

/-- Substituting z to the n-th power multiplies the order bound by n. -/
theorem EntireOrderLe.comp_pow (hf : EntireOrderLe f ρ) (hn : 0 < n) :
    EntireOrderLe (fun z => f (z^n)) (n*ρ) := by
  refine ⟨hf.1.comp (differentiable_id.pow _),fun ε hε => ?_⟩
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨C,hC,h⟩ := hf.norm_le (div_pos hε hn')
  refine ⟨C,hC,fun z => ?_⟩
  have he : (n:ℝ) * (ρ + ε/n) = n*ρ+ε := by rw [mul_add,mul_div_cancel₀ _ hn'.ne']
  simpa only [norm_pow, ← Real.rpow_natCast_mul (norm_nonneg z), he] using h (z^n)

/-- The reverse implication uses any n-th root at each point. No holomorphic choice
of roots on the punctured plane is required. -/
theorem entireOrderLe_of_comp_pow (hf : Differentiable ℂ f) (hn : 0 < n)
    (h : EntireOrderLe (fun z => f (z^n)) (n*ρ)) : EntireOrderLe f ρ := by
  refine ⟨hf,fun ε hε => ?_⟩
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨C,hC,hb⟩ := h.norm_le (mul_pos hn' hε)
  refine ⟨C,hC,fun z => ?_⟩
  let w := z ^ ((n:ℂ)⁻¹)
  have hw : w^n = z := by
    unfold w
    rw [← Complex.cpow_mul_nat,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),cpow_one]
  have h' := hb w
  rw [← mul_add, Real.rpow_natCast_mul (norm_nonneg w), ← norm_pow, hw] at h'
  exact h'

/-- The exact order of a finite-order entire function scales by n under this substitution. -/
theorem exactOrder_comp_pow (hf : HasFiniteOrder f) (hn : 0 < n) :
    exactOrder (fun z => f (z^n)) = n*exactOrder f := by
  have ho := entireOrderLe_exactOrder hf
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hg := ho.comp_pow hn
  have hnn := mul_nonneg hn'.le (exactOrder_nonneg f)
  refine le_antisymm (exactOrder_le hnn hg) ?_
  let ρ := exactOrder (fun z => f (z^n))
  have ht : EntireOrderLe (fun z => f (z^n)) (n*(ρ/n)) := by
    rw [mul_div_cancel₀ _ hn'.ne']
    exact entireOrderLe_exactOrder (hg.hasFiniteOrder hnn)
  apply (le_div_iff₀' hn').mp
  exact exactOrder_le (div_nonneg (exactOrder_nonneg _) hn'.le)
    (entireOrderLe_of_comp_pow ho.1 hn ht)

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
