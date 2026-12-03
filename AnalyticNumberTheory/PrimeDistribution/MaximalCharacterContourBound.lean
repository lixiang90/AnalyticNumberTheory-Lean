import AnalyticNumberTheory.PrimeDistribution.SharpCharacterPerronDifference
import AnalyticNumberTheory.PrimeDistribution.PrimitiveConductorBlockSums
import AnalyticNumberTheory.DirichletSeries.SharpPerronIntegralBounds

/-! # Majorizing the maximal character prime sum by two fixed norm integrals -/

noncomputable section
open Complex Finset Real MeasureTheory
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.ExponentialSums
namespace AnalyticNumberTheory.PrimeDistribution

/-- The maximum over all real endpoints up to x is controlled by a pair
of absolutely convergent norm integrals with common transition 2X+1.
No choice of ordinate or endpoint depends on a maximizing character. -/
theorem maximalPsiCharNorm_le_two_contours {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {U V X : ℕ} (hV : 1 ≤ V) (hX : 1 ≤ X)
    {x : ℝ} (hx : 0 ≤ x) (hxX : ⌊x⌋₊ ≤ X) :
    let E := primeContourRegularPart χ U V
    let B := primeContourTailPart χ U V X
    let H := 2*(X : ℝ)+1
    maximalPsiCharNorm x χ ≤
      3*Real.sqrt X*(∫ t : ℝ, sharpPerronWeight (1/2) H t*‖E ((1/2 : ℂ)+t*I)‖) +
      3*(X : ℝ)*(∫ t : ℝ, sharpPerronWeight 1 H t*‖B ((1 : ℂ)+t*I)‖) := by
  intro E B H
  have hH : 0 ≤ H := by dsimp only [H];positivity
  have fixed {y : ℝ} (hy : 0 < y) (hc : ⌊y⌋₊ ≤ X) :=
    logSmoothedPsiChar_two_contours_fixed hq hχ (U:=U) hV hy hc
  have one := fixed zero_lt_one (by simpa using hX : ⌊(1 : ℝ)⌋₊ ≤ X)
  apply csSup_le
  · exact ⟨_,⟨0,⟨le_rfl,hx⟩,rfl⟩⟩
  rintro m ⟨y,hy,rfl⟩
  let N := ⌊y⌋₊
  have hNX : N ≤ X := (Nat.floor_mono hy.2).trans hxX
  have emp : psiChar y χ = psiChar N χ := by simp only [N,psiChar,Nat.floor_natCast]
  change ‖psiChar y χ‖ ≤ _
  rw [emp]
  by_cases hn : N=0
  · simp only [hn,Nat.cast_zero,psiChar,Nat.floor_zero,Finset.Icc_eq_empty_of_lt (by decide : 0<1),
      sum_empty,norm_zero]
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun t =>
      mul_nonneg (sharpPerronWeight_nonneg hH _ _) (norm_nonneg _)))
      (mul_nonneg (by positivity) (integral_nonneg fun t =>
      mul_nonneg (sharpPerronWeight_nonneg hH _ _) (norm_nonneg _)))
  have hN := Nat.pos_of_ne_zero hn
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hy' : 0 < (N : ℝ)+1/2 := by positivity
  have hf : ⌊(N : ℝ)+1/2⌋₊=N := by rw [Nat.floor_eq_iff hy'.le]; constructor <;> linarith
  have left := fixed hp ((Nat.floor_natCast N).le.trans hNX)
  have right := fixed hy' (hf.le.trans hNX)
  rw [psiChar_eq_two_contour_difference hq hχ (U:=U) hV hN hNX,add_div]
  apply (norm_add_le ..).trans
  apply add_le_add
  · have he := norm_logPerronIntegral_half_step_le E (by norm_num : (0 : ℝ)<1/2) (by norm_num)
      hN hNX one.1 left.1 right.1
    simpa only [Real.sqrt_eq_rpow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,H] using he
  · have hb := norm_logPerronIntegral_half_step_le B zero_lt_one le_rfl hN hNX one.2.1 left.2.1 right.2.1
    simpa only [Real.rpow_one,Complex.ofReal_one,H] using hb

end AnalyticNumberTheory.PrimeDistribution
