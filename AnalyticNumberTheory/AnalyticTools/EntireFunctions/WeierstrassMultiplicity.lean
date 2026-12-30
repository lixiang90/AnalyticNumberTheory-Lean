import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassProduct
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.FiniteProductOrders

/-! # Exact zero multiplicities of variable-degree products -/

noncomputable section
open Set Complex
open scoped Topology
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

/-- The primary factor at a nonzero prescribed point has a simple zero,
regardless of the degree used for exponential correction. -/
theorem analyticOrderAt_primaryFactor_div (q : ℕ) {b : ℂ} (hb : b ≠ 0) :
    analyticOrderAt (fun w => weierstrassPrimaryFactor q (w/b)) b = 1 := by
  let g (w : ℂ) := (-(1/b)) * exp (∑ k ∈ Finset.Icc 1 q, (w/b)^k / (k:ℂ))
  have hg : Differentiable ℂ g := by
    refine (differentiable_const _).mul (Differentiable.cexp ?_)
    exact Differentiable.fun_sum fun k _ => ((differentiable_id.div_const _).pow k).div_const _
  have hg' : AnalyticAt ℂ g b := hg.differentiableOn.analyticOnNhd isOpen_univ b (mem_univ b)
  have hne : g b ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hb)) (exp_ne_zero _)
  have he : (fun w => weierstrassPrimaryFactor q (w/b)) = fun w => (w-b) * g w := by
    funext w
    dsimp only [weierstrassPrimaryFactor, g]
    rw [show 1 - w/b = (w-b) * (-(1/b)) by field_simp; ring, mul_assoc]
  have ha : AnalyticAt ℂ (fun w => w-b) b := analyticAt_id.sub analyticAt_const
  rw [he, analyticOrderAt_fun_mul ha hg',
    hg'.analyticOrderAt_eq_zero.mpr hne, add_zero]
  exact analyticOrderAt_id_sub_const_self

variable {ι : Type*} {a : ι → ℂ} {p : ι → ℕ}

/-- The multiplicity at each point equals its number of occurrences.
Only the finite subproduct indexed by that fiber contributes to the order. -/
theorem WeierstrassData.analyticOrderAt_eq (H : WeierstrassData a p) (z : ℂ) :
    analyticOrderAt (weierstrassProduct a p) z = ({i | a i = z}.ncard : ℕ∞) := by
  classical
  let S := {i | a i = z}
  let : Fintype S := (H.finite_fiber z).fintype
  let F (i : S) (w : ℂ) := weierstrassPrimaryFactor (p i) (w / a i)
  have hd (i : S) : AnalyticAt ℂ (F i) z := by
    have hf : Differentiable ℂ (F i) :=
      (differentiable_weierstrassPrimaryFactor _).comp (differentiable_id.div_const _)
    exact hf.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ _)
  have ho (i : S) : analyticOrderAt (F i) z = 1 := by
    have hi : a i = z := i.property
    rw [← hi]
    exact analyticOrderAt_primaryFactor_div _ (H.ne_zero i)
  have ha := (H.subtype S).differentiable.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ _)
  have hb := (H.subtype Sᶜ).differentiable.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ _)
  have hn : weierstrassProduct (fun i : (Sᶜ : Set ι) => a i) (fun i : (Sᶜ : Set ι) => p i) z ≠ 0 := by
    rw [ne_eq, (H.subtype Sᶜ).eq_zero_iff]
    rintro ⟨i,hi⟩
    exact i.property hi.symm
  rw [H.split S, analyticOrderAt_fun_mul ha hb, hb.analyticOrderAt_eq_zero.mpr hn, add_zero]
  have he : weierstrassProduct (fun i : S => a i) (fun i : S => p i) =
      fun w => ∏ i : S, F i w := funext fun w => tprod_fintype _
  rw [he, analyticOrderAt_finset_prod _ F z (fun i _ => hd i)]
  simp only [ho, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Set.fintypeCard_eq_ncard]
  rfl

/-- The natural-number version of the multiplicity identity. -/
theorem WeierstrassData.analyticOrderNatAt_eq (H : WeierstrassData a p) (z : ℂ) :
    analyticOrderNatAt (weierstrassProduct a p) z = {i | a i = z}.ncard := by
  simp [analyticOrderNatAt, H.analyticOrderAt_eq]

/-- Any prescribed nonzero family with finitely many occurrences on
each bounded disk is the zero divisor of an entire function normalized
at the origin. No growth condition is required. -/
theorem exists_entire_of_locally_finite_zeros (ha : ∀ i, a i ≠ 0)
    (ht : Filter.Tendsto (fun i => ‖a i‖) Filter.cofinite Filter.atTop) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 0 = 1 ∧
      (∀ z, F z = 0 ↔ ∃ i, z = a i) ∧
      ∀ z, analyticOrderNatAt F z = {i | a i = z}.ncard := by
  obtain ⟨p,H⟩ := exists_weierstrassData ha ht
  exact ⟨weierstrassProduct a p, H.differentiable, weierstrassProduct_zero a p,
    H.eq_zero_iff, H.analyticOrderNatAt_eq⟩

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
