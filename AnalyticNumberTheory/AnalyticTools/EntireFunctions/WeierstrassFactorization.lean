import AnalyticNumberTheory.AnalyticTools.EntireFunctions.EntireZeroFamily
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.WeierstrassMultiplicity

/-! # Weierstrass factorization of arbitrary nonzero entire functions -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

variable {ι κ : Type*} {a : ι → ℂ} {p : ι → ℕ} {f : ℂ → ℂ}

/-- Products realizing the same zero multiplicities differ by the exponential
of an entire function. The two choices of degrees need not agree. -/
theorem WeierstrassData.compare (H : WeierstrassData a p) {b : κ → ℂ} {q : κ → ℕ}
    (H' : WeierstrassData b q) (he : ∀ z, {i | a i = z}.ncard = {j | b j = z}.ncard) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ z, weierstrassProduct a p z = weierstrassProduct b q z * exp (g z) := by
  have h₁ : weierstrassProduct a p ≠ 0 := fun h => by simpa using congrFun h 0
  have h₂ : weierstrassProduct b q ≠ 0 := fun h => by simpa using congrFun h 0
  obtain ⟨u,hu,hu₀,h⟩ := quotient_entire_ne_zero_of_eq_analyticOrderNatAt
    H.differentiable h₁ H'.differentiable h₂ (fun z => by
      rw [H.analyticOrderNatAt_eq,H'.analyticOrderNatAt_eq,he])
  obtain ⟨g,hg,hg'⟩ := exists_cexp_eq_of_differentiable_ne_zero hu hu₀
  exact ⟨g,hg,fun z => by rw [h, hg']⟩

/-- Weierstrass factorization for a prescribed family of nonzero zeros
and any admissible choice of degrees. The zero at the origin is separated. -/
theorem weierstrass_factorization_of_data (hf : Differentiable ℂ f) (hne : f ≠ 0)
    (H : WeierstrassData a p)
    (hm : ∀ z ≠ 0, {i | a i = z}.ncard = analyticOrderNatAt f z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ z, f z = z ^ analyticOrderNatAt f 0 * exp (g z) * weierstrassProduct a p z := by
  obtain ⟨f₀,hd,h₀,he,ho⟩ := exists_div_pow_entire_of_differentiable hf hne 0
  have hne₀ : f₀ ≠ 0 := fun h => h₀ (by rw [h]; rfl)
  have hp : weierstrassProduct a p ≠ 0 := fun h => by simpa using congrFun h 0
  have horder (z : ℂ) : analyticOrderNatAt f₀ z =
      analyticOrderNatAt (weierstrassProduct a p) z := by
    by_cases hz : z = 0
    · subst z
      have ha := hd.differentiableOn.analyticOnNhd isOpen_univ 0 (mem_univ _)
      have hb := H.differentiable.differentiableOn.analyticOnNhd isOpen_univ 0 (mem_univ _)
      simp only [analyticOrderNatAt, ha.analyticOrderAt_eq_zero.mpr h₀,
        hb.analyticOrderAt_eq_zero.mpr (by simp)]
    rw [ho z hz, H.analyticOrderNatAt_eq, hm z hz]
  obtain ⟨u,hu,hu₀,h⟩ :=
    quotient_entire_ne_zero_of_eq_analyticOrderNatAt hd hne₀ H.differentiable hp horder
  obtain ⟨g,hg,hg'⟩ := exists_cexp_eq_of_differentiable_ne_zero hu hu₀
  refine ⟨g,hg,fun z => ?_⟩
  rw [he, sub_zero, h, hg']
  ring

/-- The Weierstrass factorization theorem, with no finite-order hypothesis.
The index family consists of the nonzero zeros of f with their multiplicities.
It may be empty, finite, or infinite. -/
theorem weierstrass_factorization (hf : Differentiable ℂ f) (hne : f ≠ 0) :
    ∃ (p : NonzeroZeroIndex f → ℕ) (g : ℂ → ℂ),
      WeierstrassData (zeroLocation f) p ∧ Differentiable ℂ g ∧
      ∀ z, f z = z ^ analyticOrderNatAt f 0 * exp (g z) *
        weierstrassProduct (zeroLocation f) p z := by
  obtain ⟨p,H⟩ := exists_weierstrassData_zeroLocation hf hne
  obtain ⟨g,hg,he⟩ := weierstrass_factorization_of_data hf hne H
    (fun _ hz => ncard_zeroLocation_fiber f hz)
  exact ⟨p,g,H,hg,he⟩

/-- For a supplied sequence escaping to infinity, the primary factor
of degree n at the nth zero is sufficient for the full factorization. -/
theorem weierstrass_factorization_of_sequence (hf : Differentiable ℂ f) (hne : f ≠ 0)
    {b : ℕ → ℂ} (hb : ∀ n, b n ≠ 0)
    (ht : Filter.Tendsto (fun n => ‖b n‖) Filter.atTop Filter.atTop)
    (hm : ∀ z ≠ 0, {i | b i = z}.ncard = analyticOrderNatAt f z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ z, f z = z ^ analyticOrderNatAt f 0 * exp (g z) *
        ∏' n : ℕ, weierstrassPrimaryFactor n (z / b n) :=
  weierstrass_factorization_of_data hf hne (weierstrassData_degree_index hb ht) hm

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
