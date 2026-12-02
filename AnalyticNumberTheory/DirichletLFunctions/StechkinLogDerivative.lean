import AnalyticNumberTheory.DirichletLFunctions.StechkinZeroSum
import AnalyticNumberTheory.DirichletLFunctions.ArchimedeanRealPart

/-! # The improved conductor coefficient in the ordinary logarithmic derivative -/

noncomputable section

open Complex Real Finset
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The leading coefficient (5−√5)/10 in Stechkin's refined upper bound. -/
def stechkinLogCoefficient : ℝ := (1-1/Real.sqrt 5)/2

/-- Stechkin's bound for a primitive character, with any chosen nontrivial
zeros subtracted at their chosen multiplicities. The additive constant is
absolute, for every height and every σ>1. -/
theorem stechkin_neg_re_logDeriv_primitive :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → 2≤q → ∀ {s : ℂ}, 1<s.re →
      ∀ (A : Finset (CriticalStripZerosL χ)) (w : CriticalStripZerosL χ→ℕ),
      (∀ ρ∈A, w ρ≤analyticOrderNatAt χ.LFunction (ρ:ℂ)) →
      -(logDeriv χ.LFunction s).re ≤ stechkinLogCoefficient*Real.log ((q:ℝ)*(|s.im|+2))-
        (∑ ρ∈A, (w ρ:ℝ)*((s-(ρ:ℂ))⁻¹).re)+4*(∑ ρ∈A, (w ρ:ℝ))+C := by
  obtain ⟨D,hD,HD⟩ := abs_re_completion_sub_half_log_height 3
  obtain ⟨B,hB,HB⟩ := norm_logDeriv_LFunction_closed_halfPlane (3/2) (by norm_num)
  let k := 1/Real.sqrt 5
  have hk : 0≤k := by dsimp [k]; positivity
  have hk' : k≤1 := by dsimp [k]; apply (div_le_iff₀ (by positivity)).mpr; norm_num
  refine ⟨2*D+B,by positivity,fun {q} _ {χ} hp hq {s} hs A w hw => ?_⟩
  have hsum : (∑ ρ∈A, (w ρ:ℝ)*(((s-(ρ:ℂ))⁻¹).re-4)) =
      (∑ ρ∈A, (w ρ:ℝ)*((s-(ρ:ℂ))⁻¹).re)-4*(∑ ρ∈A, (w ρ:ℝ)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,mul_comm _ (4:ℝ),Finset.mul_sum]
  let L := Real.log ((q:ℝ)*(|s.im|+2))
  have hq' : (2:ℝ)≤q := by exact_mod_cast hq
  have hL : 0≤L := Real.log_nonneg (by nlinarith [abs_nonneg s.im,mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (abs_nonneg s.im)])
  by_cases h₂ : 2≤s.re
  · have hzeros : (∑ ρ∈A, (w ρ:ℝ)*(((s-(ρ:ℂ))⁻¹).re-4))≤0 := by
      refine Finset.sum_nonpos fun ρ _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
      have hr : 1≤(s-(ρ:ℂ)).re := by rw [sub_re]; linarith [ρ.property.2.1]
      have hm := hr.trans (Complex.re_le_norm _)
      have hb : ((s-(ρ:ℂ))⁻¹).re≤1 := (Complex.re_le_norm _).trans (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hm)
      linarith
    rw [hsum] at hzeros
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (HB χ (s:=s) (by linarith)))).1
    have hα : 0≤stechkinLogCoefficient := by change 0≤(1-k)/2; linarith
    linarith only [h,hzeros,mul_nonneg hα hL,hD]
  · let v := stechkinPoint s
    have hvr : v.re=stechkinShift s.re := by simp [v,stechkinPoint]
    have hvi : v.im=s.im := by simp [v,stechkinPoint]
    have hv₀ : 3/2≤v.re := by rw [hvr]; linarith [(stechkinShift_spec s.re).2]
    have hv₁ : v.re≤3 := by
      rw [hvr,stechkinShift]
      have hr : Real.sqrt (1+4*s.re^2)≤5 := (Real.sqrt_le_left (by norm_num)).mpr (by
        have he : s.re^2≤2^2 := sq_le_sq' (by linarith) (le_of_lt (lt_of_not_ge h₂))
        nlinarith only [he])
      linarith
    have hn := isPrimitive_ne_one hp hq
    have h₁ := (abs_le.mp (HD hn hq hs.le (show s.re≤3 by linarith))).2
    have h₂' := (abs_le.mp (HD hn hq (show 1≤v.re by linarith) hv₁)).1
    rw [hvi] at h₂'
    have hd := (abs_le.mp ((Complex.abs_re_le_norm _).trans (HB χ hv₀))).1
    have he := stechkin_selected_zeros_le hp hq hs A w hw
    rw [hsum] at he
    change _≤(logDeriv (characterXi χ) s).re-k*(logDeriv (characterXi χ) v).re at he
    change -(logDeriv χ.LFunction s).re ≤ ((1-k)/2)*L-_+_+_
    change (logDeriv (characterXi χ) s).re-(logDeriv χ.LFunction s).re-L/2≤D at h₁
    change -D≤(logDeriv (characterXi χ) v).re-(logDeriv χ.LFunction v).re-L/2 at h₂'
    linarith only [he,h₁,mul_le_mul_of_nonneg_left h₂' hk,mul_le_mul_of_nonneg_left hd hk,
      mul_le_mul_of_nonneg_right hk' hB.le,mul_le_mul_of_nonneg_right hk' hD.le]

/-- With no distinguished zero the improved coefficient holds unchanged. -/
theorem stechkin_neg_re_logDeriv_primitive_no_zeros :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → 2≤q → ∀ {s : ℂ}, 1<s.re →
      -(logDeriv χ.LFunction s).re≤stechkinLogCoefficient*Real.log ((q:ℝ)*(|s.im|+2))+C := by
  obtain ⟨C,hC,H⟩ := stechkin_neg_re_logDeriv_primitive
  refine ⟨C,hC,fun {q} _ {χ} hp hq {s} hs => ?_⟩
  simpa using H hp hq hs ∅ (fun _ => 0) (by simp)

end AnalyticNumberTheory.DirichletLFunctions
