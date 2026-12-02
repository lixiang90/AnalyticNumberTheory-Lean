import AnalyticNumberTheory.DirichletLFunctions.HybridZeroFreeRegion
import AnalyticNumberTheory.DirichletLFunctions.OddRealCharacters
import AnalyticNumberTheory.DirichletLFunctions.ConductorZeros

/-! # The hybrid zero-free region at the primitive conductor -/

noncomputable section

open Complex Real
open AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The uniform all-height zero-free region can be stated with the primitive
conductor even at an arbitrarily large imprimitive level. Multiplicity and
uniqueness on the real interval are preserved. -/
theorem conductor_vinogradovKorobov_zero_free_region :
    ∃ c : ℝ, 0<c ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      (χ≠1 ∨ s≠1) → 1-c/dirichletVinogradovDenom χ.conductor (|s.im|+10) ≤ s.re →
      χ.LFunction s=0 → IsReal χ ∧ χ≠1 ∧ s.im=0 ∧ analyticOrderNatAt χ.LFunction s=1 ∧
        ∀ β : ℝ, 1-c/dirichletVinogradovDenom χ.conductor 10 ≤ β → χ.LFunction (β:ℂ)=0 → β=s.re := by
  obtain ⟨d,hd,H⟩ := dirichlet_vinogradovKorobov_zero_free_region
  let D₀ := vinogradovKorobovDenom 10
  have hd₀ : 0<D₀ := by simpa [D₀,dirichletVinogradovDenom] using dirichletVinogradovDenom_pos 1 (T:=10) le_rfl
  let c := min d (D₀/2)
  have hc : 0<c := lt_min hd (by positivity)
  have hwidth {f : ℕ} [NeZero f] {t : ℝ} (ht : 10≤t) :
      c/dirichletVinogradovDenom f t ≤ 1/2 ∧
      c/dirichletVinogradovDenom f t ≤ d/dirichletVinogradovDenom f t := by
    have hf := dirichletVinogradovDenom_pos f ht
    have hlog : 0≤Real.log (f:ℝ) := Real.log_nonneg (by exact_mod_cast NeZero.pos f)
    have hD : D₀≤dirichletVinogradovDenom f t :=
      (vinogradovKorobovDenom_mono_on_ten (show (10:ℝ)≤10 from le_rfl) ht ht).trans (le_add_of_nonneg_right hlog)
    refine ⟨(div_le_iff₀ hf).mpr ?_,div_le_div_of_nonneg_right (min_le_left ..) hf.le⟩
    linarith only [min_le_right d (D₀/2),hD]
  refine ⟨c,hc,?_⟩
  intro q _ χ s hχs hs hz
  let _ := neZero_conductor χ
  have hw := hwidth (f:=χ.conductor) (show 10≤|s.im|+10 by linarith [abs_nonneg s.im])
  have hpos : 0<s.re := by linarith only [hs,hw.1]
  have hlt : s.re<1 := lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re hχs h hz
  have he := LFunction_changeLevel_strip_zero_order χ.conductor_dvd_level χ.primitiveCharacter hpos hlt
  rw [χ.changeLevel_primitiveCharacter] at he
  obtain ⟨hr,hn,hi,_,hm,HU⟩ := H χ.primitiveCharacter s (.inr (fun e => by simp [e] at hlt))
    (by linarith only [hs,hw.2]) (he.1.mp hz)
  have hnp : χ ≠ 1 := by
    intro e
    apply hn
    have he' := χ.changeLevel_primitiveCharacter.trans e
    simpa only [DirichletCharacter.changeLevel_eq_one_iff] using he'
  refine ⟨(isReal_primitiveCharacter_iff χ).mp hr,hnp,hi,he.2.trans hm,?_⟩
  intro β hβ hzβ
  have hw' := hwidth (f:=χ.conductor) (t:=10) le_rfl
  have hb : 0<β := by linarith only [hβ,hw'.1]
  have hl : β<1 := lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (.inl hnp) h hzβ
  have Hβ := (LFunction_changeLevel_strip_zero_order χ.conductor_dvd_level χ.primitiveCharacter (s:=(β:ℂ)) hb hl).1
  rw [χ.changeLevel_primitiveCharacter] at Hβ
  exact HU β (by linarith only [hβ,hw'.2]) (Hβ.mp hzβ)

end AnalyticNumberTheory.DirichletLFunctions
