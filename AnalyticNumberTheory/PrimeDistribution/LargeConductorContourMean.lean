import AnalyticNumberTheory.PrimeDistribution.ConductorTwoContourBound
import AnalyticNumberTheory.AnalyticTools.Summation.DyadicUniformBounds

/-! # Summing the prime contour estimate above a conductor cutoff -/

noncomputable section
open Finset Real
open scoped Classical
open AnalyticNumberTheory.AnalyticTools.Summation
namespace AnalyticNumberTheory.PrimeDistribution

/-- The large-conductor part of the maximal primitive mean by complex
integration. A fixed splitting parameter d serves as the lower conductor
cutoff and in both Vaughan polynomials on each dyadic block. -/
theorem primitive_large_conductor_mean_by_contours : ∃ C : ℝ, 0 < C ∧ ∀ {d N : ℕ} {x : ℝ},
    1 ≤ d → 4 ≤ x → (N : ℝ) ≤ x →
    (∑ q ∈ Ioc d N, (q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      maximalPsiCharNorm x χ) ≤
    C*(Real.sqrt x*N*Real.sqrt d*(Real.log x)^5+x*(Real.log x)^6/d) := by
  obtain ⟨C,hC,block⟩ := primitive_dyadic_mean_by_contours
  refine ⟨128*C,by positivity,?_⟩
  intro d N x hd hx hNx
  let W := Real.log x
  let X := ⌊x⌋₊
  let f (q : ℕ) := (q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, maximalPsiCharNorm x χ
  have hW : 1 ≤ W := (Real.le_log_iff_exp_le (by linarith : 0<x)).mpr (by linarith only [hx,Real.exp_one_lt_three])
  have hW₀ := zero_le_one.trans hW
  have hx₀ : 0 ≤ x := by linarith
  have hNX : N ≤ X := Nat.le_floor hNx
  have hXx : (X : ℝ) ≤ x := Nat.floor_le hx₀
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  by_cases hcut : d ≤ N
  · have hN := hd.trans hcut
    have hX := hN.trans hNX
    have hlogX := Real.log_le_log (Nat.cast_pos.mpr hX : (0 : ℝ)<X) hXx
    have hlogN := Real.log_le_log (Nat.cast_pos.mpr hN : (0 : ℝ)<N) hNx
    have hl : 1+Real.log X ≤ 2*W := by change Real.log X ≤ W at hlogX; linarith only [hlogX,hW]
    let Z := C*(Real.sqrt x*N*Real.sqrt d*(2*W)^4+x*(2*W)^5/d)
    have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
    have hblock {Q R : ℕ} (hdQ : d ≤ Q) (hQN : Q ≤ N) (hR : R ≤ 2*Q) :
        (∑ q ∈ Ioc Q R, f q) ≤ Z := by
      have h := block hd hdQ (hQN.trans hNX) hR hx₀ (le_refl X)
      rw [conductorBlockMean_eq_sum] at h
      apply h.trans
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply add_le_add
      · apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hl 4) (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact mul_le_mul (Real.sqrt_le_sqrt hXx) (Nat.cast_le.mpr hQN) (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      · exact div_le_div_of_nonneg_right (mul_le_mul hXx (pow_le_pow_left₀ (by positivity) hl 5)
          (by positivity) hx₀) hd₀.le
    have bound := sum_Ioc_le_of_uniform_dyadic f hd hcut hZ (fun hdQ hQN hR => hblock hdQ hQN hR)
    have hc : 2*(1+Real.log N) ≤ 4*W := by change Real.log N ≤ W at hlogN;linarith only [hW,hlogN]
    apply (bound.trans (mul_le_mul_of_nonneg_right hc hZ)).trans
    change 4*W*Z ≤ 128*C*(Real.sqrt x*N*Real.sqrt d*W^5+x*W^6/d)
    let u := Real.sqrt x*N*Real.sqrt d*W^5
    let v := x*W^6/d
    have hu : 0 ≤ u := by dsimp only [u]; positivity
    calc
      4*W*Z = C*(64*u+128*v) := by dsimp only [u,v,Z]; ring
      _ ≤ C*(128*u+128*v) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hu) (le_refl _)) hC.le
      _ = 128*C*(u+v) := by ring
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hcut),sum_empty]
    positivity

end AnalyticNumberTheory.PrimeDistribution
