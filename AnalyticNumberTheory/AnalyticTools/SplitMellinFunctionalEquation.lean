import Mathlib.NumberTheory.LSeries.AbstractFuncEq

/-! # Splitting the Mellin integral of a functional-equation pair at one -/

noncomputable section
open Set Real Complex MeasureTheory
namespace AnalyticNumberTheory.AnalyticTools

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The part of a Mellin integral over the positive real axis above one. -/
def upperMellin (f : ℝ → E) (s : ℂ) : E :=
  ∫ t : ℝ in Ioi 1, (t : ℂ)^(s-1) • f t

/-- Multiplying by the indicator of (1,∞) restricts a Mellin integral
to its upper part. -/
theorem mellin_indicator_above_one (f : ℝ → E) (s : ℂ) :
    mellin ((Ioi 1).indicator f) s = upperMellin f s := by
  rw [mellin,upperMellin,←Set.indicator_smul,integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (zero_le_one : (0:ℝ)≤1))]

private theorem modified_mellin_on (P : WeakFEPair E) (s : ℂ) {S : Set ℝ} (hS : MeasurableSet S) :
    MellinConvergent (S.indicator P.f_modif) s := by
  have hi : MellinConvergent P.f_modif s := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  rw [MellinConvergent,←Set.indicator_smul]
  exact hi.indicator hS

private theorem modified_eq_tail (P : WeakFEPair E) :
    (Ioi (1:ℝ)).indicator P.f_modif = (Ioi 1).indicator (fun t => P.f t-P.f₀) := by
  ext t
  by_cases ht : 1<t
  · simp only [WeakFEPair.f_modif,Pi.add_apply,indicator_of_mem (mem_Ioi.mpr ht),
      indicator_of_notMem (notMem_Ioo_of_ge ht.le),add_zero]
  · simp only [indicator_of_notMem (show t ∉ Ioi (1:ℝ) from ht)]

/-- The upper Mellin kernel of a functional-equation pair, with its
constant term removed, is absolutely integrable for every complex s. -/
theorem integrable_upper_mellin_kernel (P : WeakFEPair E) (s : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ)^(s-1) • (P.f t-P.f₀)) (Ioi 1) := by
  have hi : MellinConvergent P.f_modif s := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  apply (hi.mono_set (Ioi_subset_Ioi (zero_le_one : (0 : ℝ)≤1))).congr_fun _ measurableSet_Ioi
  intro t ht
  simp only [WeakFEPair.f_modif,Pi.add_apply,indicator_of_mem ht,
    indicator_of_notMem (notMem_Ioo_of_ge (mem_Ioi.mp ht).le),add_zero]

/-- After the change of variable t ↦ 1/t, the lower part of the regularized
kernel is the upper Mellin integral of the opposite kernel at k-s. -/
theorem lower_mellin_of_functional_equation (P : WeakFEPair E) (s : ℂ) :
    mellin ((Ioo 0 1).indicator P.f_modif) s =
      P.ε • upperMellin (fun t => P.g t-P.g₀) ((P.k : ℂ)-s) := by
  let lo := (Ioo 0 1).indicator P.f_modif
  let up := (Ioi (1:ℝ)).indicator (fun t => P.g t-P.g₀)
  have H (t : ℝ) (ht : 0<t) : lo t⁻¹ = P.ε • ((t : ℂ)^(P.k : ℂ) • up t) := by
    by_cases ht₁ : 1<t
    · have hinv : t⁻¹ ∈ Ioo (0:ℝ) 1 := ⟨inv_pos.mpr ht,inv_lt_one_of_one_lt₀ ht₁⟩
      rw [show lo t⁻¹=P.f_modif (1/t) by simp only [lo,one_div,indicator_of_mem hinv],P.hf_modif_FE t ht]
      simp only [WeakFEPair.g_modif,Pi.add_apply,indicator_of_mem (mem_Ioi.mpr ht₁),
        indicator_of_notMem (notMem_Ioo_of_ge ht₁.le),add_zero,up,
        Complex.ofReal_cpow ht.le,mul_smul]
    · have hl : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr (le_of_not_gt ht₁)
      simp only [lo,indicator_of_notMem (notMem_Ioo_of_ge hl),up,
        indicator_of_notMem (show t ∉ Ioi (1:ℝ) from ht₁),smul_zero]
  calc
    mellin lo s = mellin (fun t : ℝ => lo t⁻¹) (-s) := by rw [mellin_comp_inv,neg_neg]
    _ = mellin (fun t : ℝ => P.ε • ((t : ℂ)^(P.k : ℂ) • up t)) (-s) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => congrArg _ (H t ht))
    _ = P.ε • mellin up ((P.k : ℂ)-s) := by rw [mellin_const_smul,mellin_cpow_smul];congr 2;ring
    _ = _ := by rw [mellin_indicator_above_one]

/-- The entire part of a weak functional-equation pair is a sum of two
upper Mellin integrals. Both pieces converge for every complex parameter. -/
theorem regularized_mellin_eq_upper_pair (P : WeakFEPair E) (s : ℂ) :
    P.Λ₀ s = upperMellin (fun t => P.f t-P.f₀) s +
      P.ε • upperMellin (fun t => P.g t-P.g₀) ((P.k : ℂ)-s) := by
  let hi := (Ioi (1:ℝ)).indicator P.f_modif
  let lo := (Ioo (0:ℝ) 1).indicator P.f_modif
  have he (t : ℝ) (ht : 0<t) : P.f_modif t = hi t+lo t := by
    rcases lt_trichotomy t 1 with h | rfl | h
    · simp only [hi,lo,indicator_of_notMem (notMem_Ioi.mpr h.le),
        indicator_of_mem (mem_Ioo.mpr ⟨ht,h⟩),zero_add]
    · simp [hi,lo,WeakFEPair.f_modif]
    · simp only [hi,lo,indicator_of_mem (mem_Ioi.mpr h),indicator_of_notMem (notMem_Ioo_of_ge h.le),add_zero]
  calc
    P.Λ₀ s = mellin (fun t => hi t+lo t) s :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => congrArg _ (he t ht))
    _ = mellin hi s + mellin lo s := (hasMellin_add (modified_mellin_on P s measurableSet_Ioi)
      (modified_mellin_on P s measurableSet_Ioo)).2
    _ = _ := by dsimp only [hi,lo];rw [lower_mellin_of_functional_equation,modified_eq_tail,mellin_indicator_above_one]

end AnalyticNumberTheory.AnalyticTools
