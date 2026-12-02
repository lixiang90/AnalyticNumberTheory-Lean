import AnalyticNumberTheory.DirichletLFunctions.PrimitiveZeroEnumeration

/-! # Exact order and exponent of convergence for primitive Dirichlet L-functions -/

noncomputable section

open Complex Real Set Finset Filter
open AnalyticNumberTheory.AnalyticTools.EntireFunctions

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The series of inverse moduli diverges for every multiplicity-respecting enumeration
of the zeros, independently of their ordering. -/
theorem PrimitiveZeroEnumeration.not_summable_inv_norm (Z : PrimitiveZeroEnumeration χ)
    (hp : χ.IsPrimitive) (hq : 2 ≤ q) : ¬Summable fun n => ‖Z.zero n‖⁻¹ := by
  classical
  intro h
  let g (ρ : ℂ) := ∑' n : Z.zero ⁻¹' {ρ}, ‖Z.zero n‖⁻¹
  have hg : Summable g := (h.hasSum.tsum_fiberwise Z.zero).summable
  have hg0 (ρ : ℂ) : 0 ≤ g ρ := tsum_nonneg fun _ => inv_nonneg.mpr (norm_nonneg _)
  have he (ρ : ℂ) (hρ : ρ ∈ CriticalStripZerosL χ) :
      g ρ = (analyticOrderNatAt χ.LFunction ρ:ℝ)/‖ρ‖ := by
    have hf : (Z.zero ⁻¹' {ρ}).Finite := (Z.finite_norm_le ‖ρ‖).subset fun n hn => by
      change ‖Z.zero n‖ ≤ ‖ρ‖
      rw [show Z.zero n=ρ from hn]
    let _ := hf.fintype
    have hn (i : Z.zero ⁻¹' {ρ}) : Z.zero i=ρ := i.property
    change (∑' i : Z.zero ⁻¹' {ρ}, ‖Z.zero i‖⁻¹)=_
    simp_rw [hn]
    rw [tsum_fintype,sum_const,card_univ,nsmul_eq_mul,Set.fintypeCard_eq_ncard]
    have hρ0 : ρ ≠ 0 := by intro e; have ht := hρ.1; simp [e] at ht
    change (({n | Z.zero n=ρ}.ncard:ℕ):ℝ)*‖ρ‖⁻¹=_
    rw [Z.count_fiber ρ hρ0,analyticOrderNatAt_LFunction_eq_completedLFunction χ hρ.1 (.inl (isPrimitive_ne_one hp hq)),div_eq_mul_inv]
  obtain ⟨T,hT⟩ := ((tendsto_sum_criticalStripZerosL_inv_norm χ).eventually_gt_atTop (∑' ρ, g ρ)).exists
  apply hT.not_ge
  apply le_trans _ (hg.sum_le_tsum (criticalStripZeroFinset χ (-T) T) (fun ρ _ => hg0 ρ))
  apply le_of_eq (sum_congr rfl ?_)
  intro ρ hρ
  obtain ⟨h0,h1,_,_,hz⟩ := (mem_criticalStripZeroFinset χ).mp hρ
  exact (he ρ ⟨h0,h1,hz⟩).symm

/-- The exponent of convergence of the sequence of nontrivial character zeros is exactly one. -/
theorem PrimitiveZeroEnumeration.convergenceExponent_eq_one (Z : PrimitiveZeroEnumeration χ)
    (hp : χ.IsPrimitive) (hq : 2 ≤ q) : convergenceExponent Z.zero = 1 := by
  have hfin : HasFiniteConvergenceExponent Z.zero := ⟨2,by norm_num,Z.summable_inv_rpow hp hq (by norm_num)⟩
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    apply convergenceExponent_le (by linarith)
    exact Z.summable_inv_rpow hp hq (by linarith)
  · by_contra! h
    have hh := summable_norm_rpow_neg_of_convergenceExponent_lt Z.zero_ne_zero hfin h
    exact Z.not_summable_inv_norm hp hq (by simpa only [Real.rpow_neg_one] using hh)

/-- The entire order of the completed L-function is exactly one for each primitive character
of modulus greater than one. -/
theorem exactOrder_completedLFunction_eq_one (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    exactOrder χ.completedLFunction = 1 := by
  obtain ⟨Z,_⟩ := exists_normalized_primitiveLFunction_hadamard hp hq
  refine le_antisymm (exactOrder_le zero_le_one (entireOrderLe_completedLFunction_one hp hq)) ?_
  rw [←Z.convergenceExponent_eq_one hp hq]
  exact convergenceExponent_le_of_enumeration (differentiable_completedLFunction_of_ne_one (isPrimitive_ne_one hp hq))
    (exactOrder_nonneg _) (entireOrderLe_exactOrder (hasFiniteOrder_completedLFunction hp hq))
    (completedLFunction_ne_zero_of_re_nonpos_of_isPrimitive hp hq (by simp)) Z.zero_ne_zero Z.finite_norm_le Z.count_fiber

end AnalyticNumberTheory.DirichletLFunctions
