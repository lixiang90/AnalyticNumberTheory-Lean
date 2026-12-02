import AnalyticNumberTheory.DirichletLFunctions.SeparatedCharacterOrdinates
import AnalyticNumberTheory.AnalyticTools.OrdinateSeparation

/-! # A globally good horizontal line in every real unit interval -/

noncomputable section

open Complex Real Finset Set

namespace AnalyticNumberTheory.DirichletLFunctions

/-- In the middle half of every real unit interval there is an ordinate separated
from zero and from all nontrivial ordinates by c/log(q(|T|+2)). -/
theorem exists_LFunction_separated_ordinate :
    ∃ c : ℝ, 0<c ∧ ∀ {q : ℕ} [NeZero q], 2≤q → ∀ {χ : DirichletCharacter ℂ q},
      χ ≠ 1 → ∀ T : ℝ,
      let δ := c/Real.log ((q:ℝ)*(|T|+2))
      ∃ t ∈ Icc (T+1/4) (T+3/4), δ ≤ |t| ∧ ∀ ρ : CriticalStripZerosL χ, δ ≤ |t-(ρ:ℂ).im| := by
  classical
  let J := jensenUnitZeroDensityConst
  have hJ : 0<J := jensenUnitZeroDensityConst_pos
  let c := 1/(4*(J+2))
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro q _ hq χ hn T δ
  let L := Real.log ((q:ℝ)*(|T|+2))
  let Z := criticalStripZeroFinset χ T (T+1)
  let S := insert (0:ℂ) Z
  have hL : 1≤L := (conductor_log_bounds hq (abs_nonneg T)).1
  have hLp := zero_lt_one.trans_le hL
  have hZ : (Z.card:ℝ) ≤ J*L := finset_card_zeros_unit_interval_le hn T (fun z hz => (mem_criticalStripZeroFinset χ).mp hz)
  have hS : (S.card:ℝ) ≤ (Z.card:ℝ)+1 := by exact_mod_cast card_insert_le 0 Z
  have hSL : (S.card:ℝ)+1 ≤ (J+2)*L := by linarith
  have hδ : δ ≤ (T+3/4-(T+1/4))/(2*((S.card:ℝ)+1)) := by
    change (1/(4*(J+2)))/L ≤ _
    rw [div_div,show T+3/4-(T+1/4)=(1/2:ℝ) by ring,div_div,one_div_le_one_div (by positivity) (by positivity)]
    linarith
  have hsmall : δ≤1/4 := by
    change (1/(4*(J+2)))/L≤1/4
    rw [div_div,one_div_le_one_div (by positivity) (by positivity)]
    nlinarith only [hL,mul_nonneg hJ.le hLp.le]
  obtain ⟨t,ht,H⟩ := AnalyticTools.exists_mem_Icc_separated_from_finset S Complex.im (a:=T+1/4) (b:=T+3/4) (by linarith)
  refine ⟨t,ht,?_,?_⟩
  · simpa using hδ.trans (H 0 (mem_insert_self ..))
  · intro ρ
    by_cases hz : (ρ:ℂ)∈Z
    · exact hδ.trans (H _ (mem_insert_of_mem hz))
    · have ho : (ρ:ℂ).im<T ∨ T+1<(ρ:ℂ).im := by
        by_contra! h; exact hz ((mem_criticalStripZeroFinset χ).mpr ⟨ρ.property.1,ρ.property.2.1,h.1,h.2,ρ.property.2.2⟩)
      refine hsmall.trans ?_
      rcases ho with h|h
      · linarith [ht.1,le_abs_self (t-(ρ:ℂ).im)]
      · linarith [ht.2,neg_abs_le (t-(ρ:ℂ).im)]

/-- Every real unit interval contains a line with a zero-free closed neighborhood
of inverse-logarithmic width and a squared-logarithm bound for L'/L at every real part.
The zero exclusion includes all trivial zeros. -/
theorem exists_primitive_LFunction_good_line :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ {q : ℕ} [NeZero q], 2≤q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ T : ℝ, ∃ t ∈ Icc T (T+1),
      (∀ s : ℂ, |s.im-t| ≤ c/Real.log ((q:ℝ)*(|T|+2)) → χ.LFunction s ≠ 0) ∧
      ∀ s : ℂ, s.im=t → ‖logDeriv χ.LFunction s‖ ≤ C*Real.log ((q:ℝ)*(‖s‖+2))^2 := by
  obtain ⟨c,hc,Hc⟩ := exists_LFunction_separated_ordinate
  obtain ⟨A,hA,HA⟩ := norm_logDeriv_LFunction_on_separated_line
  refine ⟨c/2,A*(1+2/c),by positivity,by positivity,?_⟩
  intro q _ hq χ hp T
  let L := Real.log ((q:ℝ)*(|T|+2))
  have hL : 1≤L := (conductor_log_bounds hq (abs_nonneg T)).1
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨t,ht,ht₀,hgap⟩ := Hc hq (isPrimitive_ne_one hp hq) T
  have hδ : 0<c/L := div_pos hc hL₀
  refine ⟨t,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_,?_⟩
  · intro s hs
    apply LFunction_ne_zero_in_ordinate_gap hp hq ht₀ hgap
    rw [abs_sub_comm]
    change |s.im-t| ≤ c/2/L at hs
    change |s.im-t| < c/L
    linarith [show c/2/L=(c/L)/2 by ring]
  · intro s hs
    let X := (q:ℝ)*(‖s‖+2)
    have hX : 1 ≤ Real.log X := (conductor_log_bounds hq (norm_nonneg s)).1
    have hXp : 0<X := by dsimp [X]; positivity
    have hT : |T|≤‖s‖+1 := by
      have hdis : |T-t|≤1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
      have hh := abs_add_le (T-t) t
      rw [sub_add_cancel,←hs] at hh
      rw [←hs] at hdis
      linarith [Complex.abs_im_le_norm s]
    have hL₂ : L ≤ 2*Real.log X := by
      have hh : (q:ℝ)*(|T|+2) ≤ 2*X := by
        change _ ≤ 2*((q:ℝ)*(‖s‖+2))
        rw [show 2*((q:ℝ)*(‖s‖+2))=(q:ℝ)*(2*(‖s‖+2)) by ring]
        exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg s]) (Nat.cast_nonneg _)
      have hh' := Real.log_le_log (by positivity) hh
      rw [Real.log_mul (by norm_num) hXp.ne'] at hh'
      dsimp only [L]; linarith [Real.log_two_lt_d9]
    have H := HA hq hp s hδ (hs ▸ ht₀) (hs ▸ hgap)
    rw [inv_div] at H
    have hc₂ := div_le_div_of_nonneg_right hL₂ hc.le
    have hcoeff : 1+L/c ≤ (1+2/c)*Real.log X :=
      (add_le_add hX hc₂).trans_eq (by ring)
    calc _ ≤ A*(1+L/c)*Real.log X := H
         _ ≤ A*((1+2/c)*Real.log X)*Real.log X := by
           apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hA.le) (zero_le_one.trans hX)
         _ = A*(1+2/c)*Real.log X^2 := by ring

end AnalyticNumberTheory.DirichletLFunctions
