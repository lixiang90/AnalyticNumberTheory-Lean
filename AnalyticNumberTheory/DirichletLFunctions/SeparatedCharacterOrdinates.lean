import AnalyticNumberTheory.DirichletLFunctions.OrdinaryLocalZeroPoles
import AnalyticNumberTheory.DirichletLFunctions.TrivialZeroDerivatives

/-! # Whole horizontal lines separated from character zeros -/

noncomputable section

open Complex Real Finset
open AnalyticNumberTheory.AnalyticTools.Gamma

namespace AnalyticNumberTheory.DirichletLFunctions

/-- If t is separated by δ from zero and all nontrivial zero ordinates, then
the open horizontal band of radius δ is free of all ordinary primitive L-function zeros. -/
theorem LFunction_ne_zero_in_ordinate_gap {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hq : 2 ≤ q) {t δ : ℝ} (ht : δ ≤ |t|)
    (hgap : ∀ ρ : CriticalStripZerosL χ, δ ≤ |t-(ρ:ℂ).im|)
    {s : ℂ} (hs : |t-s.im|<δ) : χ.LFunction s ≠ 0 := by
  intro he
  rcases (isPrimitive_LFunction_eq_zero_iff hp hq s).mp he with ⟨n,hn⟩|hz
  · have hi : s.im=0 := by simp [hn]
    rw [hi,sub_zero] at hs; linarith
  · exact (not_le.mpr hs) (hgap ⟨s,hz⟩)

/-- A gap of size δ from zero and the nontrivial ordinates controls the ordinary
logarithmic derivative on the entire horizontal line, uniformly in its real coordinate. -/
theorem norm_logDeriv_LFunction_on_separated_line :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q], 2≤q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ s : ℂ, ∀ {δ : ℝ}, 0<δ → δ ≤ |s.im| →
      (∀ ρ : CriticalStripZerosL χ, δ ≤ |s.im-(ρ:ℂ).im|) →
      ‖logDeriv χ.LFunction s‖ ≤ C*(1+δ⁻¹)*Real.log ((q:ℝ)*(‖s‖+2)) := by
  obtain ⟨A,hA,HA⟩ := exists_LFunction_global_zero_bound
  obtain ⟨B,hB,HB⟩ := primitive_zero_window_multiplicity
  refine ⟨A+2*B+1,by positivity,?_⟩
  intro q _ hq χ hp s δ hδ hi hgap
  let L := Real.log ((q:ℝ)*(‖s‖+2))
  let T := Real.log ((q:ℝ)*(|s.im|+2))
  let z := (s+(parityExp χ:ℂ))/2
  let S := characterZeroWindow χ s.im 1
  let m (ρ : CriticalStripZerosL χ) := analyticOrderNatAt χ.LFunction (ρ:ℂ)
  let P := ∑ ρ ∈ S, (m ρ:ℂ)*(s-(ρ:ℂ))⁻¹
  have hL : 1≤L := (conductor_log_bounds hq (norm_nonneg s)).1
  have hTL : T≤L := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
    (add_le_add (Complex.abs_im_le_norm s) le_rfl) (Nat.cast_nonneg q))
  have hreg := LFunction_ne_zero_in_ordinate_gap hp hq hi hgap (s:=s) (by simpa using hδ)
  have h := HA hq hp s hreg
  change ‖logDeriv χ.LFunction s-P‖ ≤ (poleDistance z)⁻¹/2+A*L at h
  have hdist : δ/2 ≤ poleDistance z := by
    obtain ⟨n,hn⟩ := exists_poleDistance_eq_norm z
    have hh := Complex.abs_im_le_norm (z+(n:ℂ))
    have him : (z+(n:ℂ)).im=s.im/2 := by simp [z]
    rw [him,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),←hn] at hh
    linarith
  have hinv : (poleDistance z)⁻¹/2 ≤ δ⁻¹ := by
    have hh := inv_anti₀ (show 0<δ/2 by positivity) hdist
    rw [inv_div] at hh
    rw [div_eq_mul_inv] at hh
    linarith
  have hP : ‖P‖ ≤ δ⁻¹*(2*B*L) := by
    have hm := HB hq hp s.im 1 zero_le_one
    norm_num only [one_pow,one_add_one_eq_two] at hm
    change (∑ ρ ∈ S, (m ρ:ℝ)) ≤ 2*B*T at hm
    have hM := hm.trans (mul_le_mul_of_nonneg_left hTL (by positivity : 0≤2*B))
    refine (norm_sum_le ..).trans ?_
    calc ∑ ρ ∈ S, ‖(m ρ:ℂ)*(s-(ρ:ℂ))⁻¹‖ ≤ ∑ ρ ∈ S, δ⁻¹*(m ρ:ℝ) := by
           apply sum_le_sum
           intro ρ _
           have hh := (hgap ρ).trans (Complex.abs_im_le_norm (s-(ρ:ℂ)))
           rw [norm_mul,Complex.norm_natCast,norm_inv,mul_comm]
           exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hh) (Nat.cast_nonneg _)
         _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hT := norm_add_le (logDeriv χ.LFunction s-P) P
  rw [sub_add_cancel] at hT
  change _ ≤ (A+2*B+1)*(1+δ⁻¹)*L
  have hL₀ := zero_le_one.trans hL
  have hδ₀ := (inv_pos.mpr hδ).le
  nlinarith only [hT,h,hP,hinv,mul_nonneg (mul_nonneg hA.le hδ₀) hL₀,
    mul_nonneg hB.le hL₀,hL₀,mul_nonneg hδ₀ (sub_nonneg.mpr hL)]

end AnalyticNumberTheory.DirichletLFunctions
