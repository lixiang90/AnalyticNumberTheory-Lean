import AnalyticNumberTheory.DirichletLFunctions.LowRealCharacterZeros
import AnalyticNumberTheory.RiemannZeta.Littlewood

/-! # Arbitrarily wide logarithmic strips for principal characters -/

noncomputable section

open Complex Real Filter
open AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.DirichletLFunctions

/-- For every fixed A > 0 the principal L-functions of all levels are
zero-free in the strip of width A/log(q(|t|+2)) for sufficiently large
q(|t|+2), with the pole excluded. -/
theorem principal_character_arbitrary_logarithmic_width {A : ℝ} (hA : 0 < A) :
    ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ (q : ℕ) [NeZero q] (s : ℂ), s ≠ 1 →
      Y₀ ≤ (q:ℝ)*(|s.im|+2) → 1-A/Real.log ((q:ℝ)*(|s.im|+2)) ≤ s.re →
        (1 : DirichletCharacter ℂ q).LFunction s ≠ 0 := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (littlewood_zero_free hA)
  let T := max 4 U
  have hT : 4 ≤ T := le_max_left ..
  obtain ⟨δ,hδ,H⟩ := principal_LFunction_bounded_height_zero_free T (by linarith)
  let M := max (2*A) (A/δ)
  refine ⟨max 4 (Real.exp M),le_max_left ..,?_⟩
  intro q _ s hn hY hβ
  let Y := (q:ℝ)*(|s.im|+2)
  let L := Real.log Y
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hM : M ≤ L := by
    rw [←Real.log_exp M]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right ..).trans hY)
  have hL : 0 < L := (mul_pos (two_pos (α:=ℝ)) hA).trans_le ((le_max_left ..).trans hM)
  have hδ' : A/L ≤ δ := (div_le_iff₀ hL).mpr (by
    have h := (div_le_iff₀ hδ).mp ((le_max_right ..).trans hM : A/δ ≤ L); linarith)
  change 1-A/L ≤ s.re at hβ
  by_cases ht : |s.im| ≤ T
  · exact H q s ht (by linarith) hn
  · have hu : 4 ≤ |s.im| := hT.trans (le_of_not_ge ht)
    have hu' : 0 < Real.log |s.im| := Real.log_pos (by linarith)
    have hl : Real.log |s.im| ≤ L := Real.log_le_log (by linarith)
      (by dsimp only [Y]; nlinarith only [hq,abs_nonneg s.im,
        mul_le_mul_of_nonneg_right hq (show 0≤|s.im|+2 by positivity)])
    have hw := div_le_div_of_nonneg_left hA.le hu' hl
    have hz := hU U le_rfl s.re s.im ((le_max_right ..).trans (le_of_not_ge ht)) (by linarith only [hβ,hw])
    rw [Complex.re_add_im] at hz
    by_cases hs : 1 ≤ s.re
    · exact (1 : DirichletCharacter ℂ q).LFunction_ne_zero_of_one_le_re (.inr hn) hs
    have hML : 2*A ≤ L := (le_max_left ..).trans hM
    have hhalf : A/L ≤ 1/2 := (div_le_iff₀ hL).mpr (by linarith only [hML])
    have he := (LFunction_changeLevel_strip_zero_order (one_dvd q) (1 : DirichletCharacter ℂ 1)
      (s:=s) (by linarith) (lt_of_not_ge hs)).1
    rw [DirichletCharacter.changeLevel_one,DirichletCharacter.LFunction_modOne_eq] at he
    exact fun h => hz (he.mp h)

end AnalyticNumberTheory.DirichletLFunctions
