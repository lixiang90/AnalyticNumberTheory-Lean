import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.StechkinKernel
import AnalyticNumberTheory.DirichletLFunctions.RealZeroExpansion

/-! # Stechkin differencing with a prescribed finite family of zeros -/

noncomputable section

open Complex Real Set Finset
open scoped ComplexConjugate
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace AnalyticNumberTheory.DirichletLFunctions

/-- Shift only the real part of an argument in Stechkin's difference. -/
def stechkinPoint (s : ℂ) : ℂ := (stechkinShift s.re:ℂ)+(s.im:ℂ)*I

private theorem pole_re_nonneg {s ρ : ℂ} (h : ρ.re≤s.re) : 0≤((s-ρ)⁻¹).re := by
  rw [Complex.inv_re,sub_re]
  exact div_nonneg (sub_nonneg.mpr h) (Complex.normSq_nonneg _)

private theorem shifted_pole_re_le {s ρ : ℂ} (hs : 1<s.re) (hρ : ρ.re≤1) :
    ((stechkinPoint s-ρ)⁻¹).re≤2 := by
  have h : 1/2<(stechkinPoint s-ρ).re := by
    simp only [stechkinPoint,sub_re,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
    linarith [(stechkinShift_spec s.re).2]
  have hn : 1/2<‖stechkinPoint s-ρ‖ := h.trans_le (Complex.re_le_norm _)
  calc
    _ ≤ ‖(stechkinPoint s-ρ)⁻¹‖ := Complex.re_le_norm _
    _ ≤ 2 := by rw [norm_inv,←one_div]; exact (div_le_iff₀ (by linarith)).mpr (by linarith)

private theorem paired_selection {a b c d k : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hc : c≤2) (hd : d≤2) (hk : 0≤k) (hk' : k≤1) (h : k*(c+d)≤a+b) :
    max 0 (a-4)+max 0 (b-4)≤(a-k*c)+(b-k*d) := by
  have he : k*(c+d)≤4 := (mul_le_mul_of_nonneg_left (by linarith : c+d≤4) hk).trans (by linarith)
  rcases le_total (a-4) 0 with h₁|h₁ <;> rcases le_total (b-4) 0 with h₂|h₂ <;>
    simp only [max_eq_left h₁,max_eq_right h₁,max_eq_left h₂,max_eq_right h₂] <;> linarith only [h,he,ha,hb]

/-- The Stechkin difference of the completed logarithmic derivatives dominates
the real poles of any finite selection of zero copies, up to four per copy.
Each zero may be selected up to its analytic multiplicity. -/
theorem stechkin_selected_zeros_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hq : 2≤q) {s : ℂ} (hs : 1<s.re)
    (A : Finset (CriticalStripZerosL χ)) (w : CriticalStripZerosL χ→ℕ)
    (hw : ∀ ρ∈A, w ρ≤analyticOrderNatAt χ.LFunction (ρ:ℂ)) :
    (∑ ρ∈A, (w ρ:ℝ)*(((s-(ρ:ℂ))⁻¹).re-4)) ≤ (logDeriv (characterXi χ) s).re-
      (1/Real.sqrt 5)*(logDeriv (characterXi χ) (stechkinPoint s)).re := by
  classical
  let e := primitiveZeroReflection hp hq
  let k := (1/Real.sqrt 5)
  let m (ρ : CriticalStripZerosL χ) : ℝ := analyticOrderNatAt χ.LFunction (ρ:ℂ)
  let P (v : ℂ) (ρ : CriticalStripZerosL χ) := ((v-(ρ:ℂ))⁻¹).re
  let d (ρ : CriticalStripZerosL χ) := if ρ∈A then (w ρ:ℝ)*(P s ρ-4) else 0
  let U (ρ : CriticalStripZerosL χ) := m ρ*P s ρ-k*(m ρ*P (stechkinPoint s) ρ)
  have hsum (v : ℂ) (hv : 1<v.re) : HasSum (fun ρ => m ρ*P v ρ) (logDeriv (characterXi χ) v).re := by
    apply hasSum_re_logDeriv_characterXi hp hq
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Nat.cast_ne_zero.mpr (NeZero.ne q))))
      (DirichletCharacter.completedLFunction_ne_zero_of_one_le_re _ (.inl (isPrimitive_ne_one hp hq)) hv.le)
  have hsr : 1<(stechkinPoint s).re := by simp [stechkinPoint]; linarith [(stechkinShift_spec s.re).2]
  have hU : HasSum U ((logDeriv (characterXi χ) s).re-k*(logDeriv (characterXi χ) (stechkinPoint s)).re) :=
    (hsum s hs).sub ((hsum _ hsr).mul_left k)
  have hd : Summable d := summable_of_ne_finset_zero (s:=A) fun ρ hρ => by simp [d,hρ]
  have ht : ∑' ρ, d ρ=∑ ρ∈A, (w ρ:ℝ)*(P s ρ-4) := by
    rw [tsum_eq_sum (s:=A) (fun ρ hρ => by simp [d,hρ])]
    exact sum_congr rfl fun ρ hρ => by simp [d,hρ]
  have hmax (ρ : CriticalStripZerosL χ) : d ρ≤m ρ*max 0 (P s ρ-4) := by
    by_cases hr : ρ∈A
    · simp only [d,ite_eq_left hr]
      exact (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg (w ρ))).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hw ρ hr)) (le_max_left ..))
    · simp only [d,ite_eq_right hr]
      exact mul_nonneg (Nat.cast_nonneg _) (le_max_left ..)
  have hm (ρ : CriticalStripZerosL χ) : m (e ρ)=m ρ := by
    change (analyticOrderNatAt χ.LFunction (1-conj (ρ:ℂ)):ℝ)=_
    rw [analyticOrderNatAt_LFunction_one_sub_conj hp hq ρ.property.1 ρ.property.2.1]
  have hpole (ρ : CriticalStripZerosL χ) : d ρ+d (e ρ)≤U ρ+U (e ρ) := by
    have he (v : ℂ) : reflectedPoleKernel v.re (ρ:ℂ).re (v.im-(ρ:ℂ).im)=P v ρ+P v (e ρ) :=
      reflectedPoleKernel_eq_re_inv v (ρ:ℂ)
    have hw' := stechkin_reflected_kernel_le hs ⟨ρ.property.1.le,ρ.property.2.1.le⟩ (s.im-(ρ:ℂ).im)
    have h' : k*(P (stechkinPoint s) ρ+P (stechkinPoint s) (e ρ))≤P s ρ+P s (e ρ) := by
      rw [←he,←he]
      simpa only [stechkinPoint,add_re,add_im,ofReal_re,ofReal_im,mul_I_re,mul_I_im,neg_zero,zero_add,add_zero] using hw'
    have hpair := paired_selection (pole_re_nonneg (ρ.property.2.1.le.trans hs.le))
      (pole_re_nonneg ((e ρ).property.2.1.le.trans hs.le)) (shifted_pole_re_le hs ρ.property.2.1.le)
      (shifted_pole_re_le hs (e ρ).property.2.1.le) (by dsimp [k]; positivity)
      (by dsimp [k]; apply (div_le_iff₀ (by positivity)).mpr; norm_num) h'
    have hh := add_le_add (hmax ρ) (hmax (e ρ))
    rw [hm] at hh
    dsimp only [U]
    rw [hm]
    dsimp only [P] at hh ⊢
    have hb := mul_le_mul_of_nonneg_left hpair (show 0≤m ρ from Nat.cast_nonneg _)
    linarith only [hh,hb]
  have h₁ := hd.hasSum.add (e.hasSum_iff.mpr hd.hasSum)
  have h₂ := hU.add (e.hasSum_iff.mpr hU)
  have h := hasSum_le hpole h₁ h₂
  rw [ht] at h
  linarith only [h]

end AnalyticNumberTheory.DirichletLFunctions
