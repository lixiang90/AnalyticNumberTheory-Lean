import AnalyticNumberTheory.DirichletLFunctions.StechkinLogDerivative
import AnalyticNumberTheory.DirichletLFunctions.ConductorEulerDerivative
import AnalyticNumberTheory.DirichletLFunctions.ConductorZeros

/-! # Stechkin's logarithmic derivative bound at arbitrary levels -/

noncomputable section

open Complex Real Finset
open AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Induction leaves the actual set of open-strip zero locations unchanged. -/
theorem criticalStripZerosL_eq_primitiveCharacter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] : CriticalStripZerosL χ=CriticalStripZerosL χ.primitiveCharacter := by
  ext ρ
  have he (h₀ : 0<ρ.re) (h₁ : ρ.re<1) : χ.LFunction ρ=0 ↔ χ.primitiveCharacter.LFunction ρ=0 := by
    have h := (LFunction_changeLevel_strip_zero_order χ.conductor_dvd_level χ.primitiveCharacter h₀ h₁).1
    rwa [χ.changeLevel_primitiveCharacter] at h
  exact ⟨fun ⟨h₀,h₁,h⟩ => ⟨h₀,h₁,(he h₀ h₁).mp h⟩,fun ⟨h₀,h₁,h⟩ => ⟨h₀,h₁,(he h₀ h₁).mpr h⟩⟩

/-- Stechkin's bound for every nonprincipal character. The logarithmic main
term involves its conductor, and induction contributes at most an explicit
double logarithm of the level. Distinguished zeros retain their multiplicities. -/
theorem stechkin_neg_re_logDeriv_conductor :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      χ≠1 → ∀ {s : ℂ}, 1<s.re → ∀ (A : Finset (CriticalStripZerosL χ)) (w : CriticalStripZerosL χ→ℕ),
      (∀ ρ∈A, w ρ≤analyticOrderNatAt χ.LFunction (ρ:ℂ)) →
      -(logDeriv χ.LFunction s).re ≤ stechkinLogCoefficient*Real.log ((χ.conductor:ℝ)*(|s.im|+2))-
        (∑ ρ∈A, (w ρ:ℝ)*((s-(ρ:ℂ))⁻¹).re)+4*(∑ ρ∈A, (w ρ:ℝ))+
          2*Real.log (Real.log ((q:ℝ)+2))+C := by
  classical
  obtain ⟨C,hC,H⟩ := stechkin_neg_re_logDeriv_primitive
  refine ⟨C+2*(mertensOneBound+1),by positivity [mertensOneBound_pos],?_⟩
  intro q _ χ hn s hs A w hw
  let _ := neZero_conductor χ
  let e : CriticalStripZerosL χ ≃ CriticalStripZerosL χ.primitiveCharacter :=
    Equiv.subtypeEquivRight fun z => Set.ext_iff.mp (criticalStripZerosL_eq_primitiveCharacter χ) z
  have hv (ρ : CriticalStripZerosL χ) : (e ρ:ℂ)=(ρ:ℂ) := rfl
  have hm (ρ : CriticalStripZerosL χ) : analyticOrderNatAt χ.LFunction (ρ:ℂ)=
      analyticOrderNatAt χ.primitiveCharacter.LFunction (e ρ:ℂ) := by
    have h := (LFunction_changeLevel_strip_zero_order χ.conductor_dvd_level χ.primitiveCharacter ρ.property.1 ρ.property.2.1).2
    rwa [χ.changeLevel_primitiveCharacter] at h
  have hcond : 2≤χ.conductor := by have := three_le_conductor_of_ne_one hn; omega
  have h := H χ.primitiveCharacter_isPrimitive hcond hs (A.map e.toEmbedding) (fun ν => w (e.symm ν))
    (by
      intro ν hν
      obtain ⟨ρ,hρ,rfl⟩ := mem_map.mp hν
      simpa using (hw ρ hρ).trans_eq (hm ρ))
  simp only [sum_map,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,hv] at h
  have he := Complex.abs_re_le_norm (logDeriv χ.LFunction s-logDeriv χ.primitiveCharacter.LFunction s)
  have hb := (abs_le.mp (he.trans (norm_logDeriv_sub_primitive_le_loglog χ hs.le (.inl hn)))).1
  rw [sub_re] at hb
  linarith only [h,hb]

end AnalyticNumberTheory.DirichletLFunctions
