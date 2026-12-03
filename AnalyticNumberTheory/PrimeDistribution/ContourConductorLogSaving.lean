import AnalyticNumberTheory.PrimeDistribution.LargeConductorContourMean
import AnalyticNumberTheory.PrimeDistribution.MaximalSmallConductors

/-! # Logarithmic savings from the two-contour conductor estimate -/

noncomputable section
open Finset Real
open scoped Classical
namespace AnalyticNumberTheory.PrimeDistribution

/-- The maximal primitive-character mean by complex integration. For a
real saving A ≥ 0, the lower splitting point is floor((log x)^(A+6))
and the upper conductor exponent is 3A/2+8. -/
theorem primitive_contour_maximal_log_saving (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x Q : ℝ}, 4 ≤ x → 1 ≤ Q →
      Q ≤ Real.sqrt x/(Real.log x)^(3*A/2+8) →
      (∑ q ∈ Icc 2 ⌊Q⌋₊, (q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        maximalPsiCharNorm x χ) ≤ C*x/(Real.log x)^A := by
  obtain ⟨C,hC,small⟩ := sum_smallConductor_maximalPsiChar_le A (show 0≤A+6 by linarith)
  obtain ⟨K,hK,large⟩ := primitive_large_conductor_mean_by_contours
  refine ⟨C+3*K,by positivity,?_⟩
  intro x Q hx hQ hupper
  let W := Real.log x
  let d := ⌊W^(A+6)⌋₊
  let f (q : ℕ) := (q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, maximalPsiCharNorm x χ
  have hx₀ : 0 ≤ x := by linarith
  have hW : 1 ≤ W := (Real.le_log_iff_exp_le (by linarith : 0 < x)).mpr (by linarith only [hx,Real.exp_one_lt_three])
  have hw := zero_lt_one.trans_le hW
  have hsplitpos : 1 ≤ W^(A+6) := Real.one_le_rpow hW (by linarith)
  have hd : 1 ≤ d := (Nat.one_le_floor_iff _).mpr hsplitpos
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hxlevel := (Nat.floor_le (by linarith : 0≤Q)).trans hupper
  have hNx : (⌊Q⌋₊ : ℝ) ≤ x := hxlevel.trans ((div_le_self (Real.sqrt_nonneg _)
    (Real.one_le_rpow hW (by linarith : 0 ≤ 3*A/2+8))).trans (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))))
  have hroot : Real.sqrt d ≤ W^(A/2+3) := by
    apply (Real.sqrt_le_sqrt (Nat.floor_le (zero_le_one.trans hsplitpos))).trans_eq
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hw.le]
    congr 1;ring
  have he : W^(3*A/2+8) = W^A*W^(A/2+3)*W^5 := by
    rw [show 3*A/2+8=A+(A/2+3)+(5 : ℕ) by push_cast;ring,Real.rpow_add hw,Real.rpow_add hw,Real.rpow_natCast]
  have ht : Real.sqrt x*⌊Q⌋₊*Real.sqrt d*W^5 ≤ x/W^A := by
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hxlevel (Real.sqrt_nonneg _)) hroot (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hw.le _)))) (pow_nonneg hw.le 5)).trans_eq
    change Real.sqrt x*(Real.sqrt x/W^(3*A/2+8))*W^(A/2+3)*W^5=x/W^A
    rw [he]
    field_simp [(Real.rpow_pos_of_pos hw A).ne',(Real.rpow_pos_of_pos hw (A/2+3)).ne',hw.ne']
    nlinarith only [Real.sq_sqrt hx₀]
  have hlow := (Nat.div_two_lt_floor hsplitpos).le
  have h6 : W^(A+6)=W^A*W^6 := by rw [Real.rpow_add hw];norm_num
  have hlow' : W^A*W^6 ≤ 2*(d : ℝ) := by
    change W^(A+6)/2 ≤ (d : ℝ) at hlow
    rw [← h6]
    linarith only [hlow]
  have htail : x*W^6/(d : ℝ) ≤ 2*x/W^A := (div_le_div_iff₀ hd₀ (Real.rpow_pos_of_pos hw _)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left hlow' hx₀])
  have hbig := large hd hx hNx
  change (∑ q ∈ Ioc d ⌊Q⌋₊, f q) ≤ K*(Real.sqrt x*⌊Q⌋₊*Real.sqrt d*W^5+x*W^6/d) at hbig
  have hlarge : (∑ q ∈ Ioc d ⌊Q⌋₊, f q) ≤ 3*K*x/W^A :=
    hbig.trans ((mul_le_mul_of_nonneg_left (add_le_add ht htail) hK.le).trans_eq (by ring))
  have hsmall := small (Q:=Q) (by linarith : 2 ≤ x) hW
  have eqsplit := sum_filter_add_sum_filter_not (Icc 2 ⌊Q⌋₊) (fun q => q≤d) f
  have hfl : ⌊min Q (W^(A+6))⌋₊=min ⌊Q⌋₊ d := Nat.floor_mono.map_min
  have hI : (Icc 2 ⌊Q⌋₊).filter (fun q => q≤d)=Icc 2 ⌊min Q (W^(A+6))⌋₊ := by
    ext q; simp only [mem_filter,mem_Icc,hfl,le_min_iff];tauto
  have hJ : (Icc 2 ⌊Q⌋₊).filter (fun q => ¬q≤d)=Ioc d ⌊Q⌋₊ := by
    ext q;simp only [mem_filter,mem_Icc,mem_Ioc];omega
  rw [hI,hJ] at eqsplit
  change (∑ q ∈ Icc 2 ⌊Q⌋₊, f q) ≤ _
  rw [←eqsplit]
  exact (add_le_add hsmall hlarge).trans_eq (by dsimp only [W];ring)

end AnalyticNumberTheory.PrimeDistribution
