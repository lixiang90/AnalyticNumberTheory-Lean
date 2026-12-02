import AnalyticNumberTheory.DirichletLFunctions.PrimitiveZeroEnumeration

/-! # Regrouping and reflecting sums over nontrivial character zeros -/

noncomputable section

open Complex Set Finset Filter
open scoped ComplexConjugate

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Regroup an absolutely convergent zero sum over the distinct zeros, using each
analytic multiplicity as a natural scalar. This works for real and complex summands alike. -/
theorem PrimitiveZeroEnumeration.hasSum_distinct (Z : PrimitiveZeroEnumeration χ)
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℂ → E} {u : E}
    (h : HasSum (fun n => f (Z.zero n)) u) :
    HasSum (fun ρ : CriticalStripZerosL χ => analyticOrderNatAt χ.completedLFunction ρ • f ρ) u := by
  classical
  let g (n : ℕ) : CriticalStripZerosL χ := ⟨Z.zero n,Z.mem_strip n⟩
  apply (h.tsum_fiberwise g).congr_fun
  intro ρ
  have hset : g ⁻¹' {ρ} = {n | Z.zero n=(ρ:ℂ)} := Set.ext fun _ => Subtype.ext_iff
  have hfin : (g ⁻¹' {ρ}).Finite := by
    rw [hset]
    exact (Z.finite_norm_le ‖(ρ:ℂ)‖).subset fun n hn => by
      change ‖Z.zero n‖ ≤ ‖(ρ:ℂ)‖
      rw [show Z.zero n=(ρ:ℂ) from hn]
  let _ := hfin.fintype
  have he (n : g ⁻¹' {ρ}) : Z.zero n=(ρ:ℂ) := congrArg Subtype.val (show g n=ρ from n.property)
  have hρ0 : (ρ:ℂ) ≠ 0 := by intro hz; have h := ρ.property.1; simp [hz] at h
  simp_rw [he]
  rw [tsum_fintype,sum_const,card_univ,Set.fintypeCard_eq_ncard,hset,Z.count_fiber _ hρ0]

/-- Reflection in the critical line permutes the zeros of the same primitive character. -/
def primitiveZeroReflection (hp : χ.IsPrimitive) (hq : 2 ≤ q) : CriticalStripZerosL χ ≃ CriticalStripZerosL χ where
  toFun ρ := ⟨1-conj (ρ:ℂ),(criticalStripZerosL_one_sub_conj_iff hp hq _).mpr ρ.property⟩
  invFun ρ := ⟨1-conj (ρ:ℂ),(criticalStripZerosL_one_sub_conj_iff hp hq _).mpr ρ.property⟩
  left_inv ρ := Subtype.ext (by simp)
  right_inv ρ := Subtype.ext (by simp)

/-- Reflection leaves the value of an absolutely convergent zero sum invariant, counting
multiplicities. The enumeration itself need not be ordered or reflection-equivariant. -/
theorem PrimitiveZeroEnumeration.tsum_reflect (Z : PrimitiveZeroEnumeration χ) (hp : χ.IsPrimitive) (hq : 2 ≤ q)
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ℂ → E}
    (hs : Summable (fun n => f (Z.zero n))) (hr : Summable (fun n => f (1-conj (Z.zero n)))) :
    (∑' n, f (1-conj (Z.zero n)))=∑' n, f (Z.zero n) := by
  let e := primitiveZeroReflection hp hq
  let W (ρ : CriticalStripZerosL χ) := analyticOrderNatAt χ.completedLFunction ρ • f ρ
  calc (∑' n, f (1-conj (Z.zero n))) =
         ∑' ρ : CriticalStripZerosL χ, analyticOrderNatAt χ.completedLFunction ρ • f (1-conj (ρ:ℂ)) :=
           (Z.hasSum_distinct (f:=fun z => f (1-conj z)) hr.hasSum).tsum_eq.symm
       _ = ∑' ρ : CriticalStripZerosL χ, W (e ρ) := by
         apply tsum_congr
         intro ρ
         change _=analyticOrderNatAt χ.completedLFunction (1-conj (ρ:ℂ)) • f (1-conj (ρ:ℂ))
         rw [analyticOrderNatAt_completedLFunction_one_sub_conj hp hq]
       _ = ∑' ρ, W ρ := e.tsum_eq _
       _ = _ := (Z.hasSum_distinct hs.hasSum).tsum_eq

end AnalyticNumberTheory.DirichletLFunctions
