import AnalyticNumberTheory.PrimeDistribution.FiniteZetaPerronEdges
import AnalyticNumberTheory.PrimeDistribution.ZetaExplicitFormulaError

/-! # The sharp zeta explicit formula at arbitrary finite heights -/

noncomputable section

open Complex
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

/-- The von Mangoldt midpoint formula with an absolute finite-height error bound,
including heights equal to zero ordinates and cutoffs equal to prime powers. -/
theorem uniform_zeta_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ {x T : ℝ}, 2 ≤ x → 2 ≤ T →
      ‖zetaExplicitApproximation x T - (midpointPsi x : ℂ)‖ ≤
        C*((x/T)*((Real.log x)^2+(Real.log (T+3))^2) +
          Real.log x * min 1 (x/(T*primePowerCutoffDistance x))) := by
  obtain ⟨K,hK,HK⟩ := exists_uniform_zetaPerron_edge_bounds
  obtain ⟨J,hJ,HJ⟩ := sharpZetaZeroSum_unit_variation
  refine ⟨608+3*K+J,by positivity,?_⟩
  intro x T hx hT
  obtain ⟨U,hTU,hUT,hgood,H⟩ := HK hT
  let N := ⌈T⌉₊
  let L := Real.log (T+3)
  let D := primePowerCutoffDistance x
  let B := (x/T)*((Real.log x)^2+L^2)
  let V := Real.log x * min 1 (x/(T*D))
  have hT₀ : 0 < T := by linarith
  have hU := hT₀.trans hTU
  have hx₁ : 1 < x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hD : 0 < D := primePowerCutoffDistance_pos hx₀
  have hxlog := Real.log_pos hx₁
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le (by linarith : 0 < T+3)).mpr (by linarith [Real.exp_one_lt_d9])
  have hscale : (x/T)*L^2 ≤ B := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
  have hV : 0 ≤ V := mul_nonneg hxlog.le (le_min zero_le_one (by positivity))
  have hr := norm_zetaExplicitApproximation_sub_midpoint_le_edges hx hU (perronCutoffAbscissa_bounds hx).1 T hgood
  have hmain : x*(Real.log x)^2/U ≤ B := calc
    _ ≤ x*(Real.log x)^2/T := div_le_div_of_nonneg_left (by positivity) hT₀ hTU.le
    _ = (x/T)*(Real.log x)^2 := by ring
    _ ≤ B := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  have hclose : Real.log x * min 1 (x/(U*D)) ≤ V := by
    apply mul_le_mul_of_nonneg_left _ hxlog.le
    exact min_le_min le_rfl (div_le_div_of_nonneg_left hx₀.le (by positivity)
      (mul_le_mul_of_nonneg_right hTU.le hD.le))
  have hright := (norm_zeta_perron_sub_midpoint_le hx hU).trans
    (mul_le_mul_of_nonneg_left (add_le_add hmain hclose) (by norm_num))
  have hone : 1/T ≤ B := calc
    _ ≤ x/T := div_le_div_of_nonneg_right hx₁.le hT₀.le
    _ ≤ (x/T)*L^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
    _ ≤ B := hscale
  have htriv : 2*(x^N)⁻¹ ≤ 8*B := by
    have hn := Nat.le_ceil T
    have hsmall : (x^N)⁻¹ ≤ ((N : ℝ)+1)*(x^N)⁻¹ :=
      le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) N])
    have h₁ := hsmall.trans (nat_succ_mul_inv_pow_le hx N)
    have h₂ : 4/((N : ℝ)+1) ≤ 4/T := div_le_div_of_nonneg_left (by norm_num) hT₀ (by
      change T ≤ (⌈T⌉₊ : ℝ)+1
      linarith)
    linarith only [h₁,h₂,hone,show 4/T=4*(1/T) by ring]
  have hKscale := mul_le_mul_of_nonneg_left hscale hK.le
  have htop := ((H hx).1 U (abs_of_pos hU)).trans hKscale
  have hbot := ((H hx).1 (-U) (by simp [abs_of_pos hU])).trans hKscale
  have hleft := (H hx).2.trans hKscale
  have hlog : Real.log T ≤ L^2 :=
    (Real.log_le_log hT₀ (by linarith : T ≤ T+3)).trans (by
      simpa only [sq] using le_mul_of_one_le_right (by linarith : 0 ≤ L) hL)
  have hstep : ‖zetaExplicitApproximation x T - zetaExplicitApproximation x U‖ ≤ J*B := by
    have he : zetaExplicitApproximation x T - zetaExplicitApproximation x U =
        sharpZetaZeroSum x U - sharpZetaZeroSum x T := by unfold zetaExplicitApproximation; ring
    rw [he]
    apply (HJ hx₁.le hT hTU.le hUT.le).trans
    calc
      _ = J*((x/T)*Real.log T) := by ring
      _ ≤ J*((x/T)*L^2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) hJ.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale hJ.le
  change _ ≤ (608+3*K+J)*(B+V)
  calc
    _ = ‖(zetaExplicitApproximation x T-zetaExplicitApproximation x U) +
        (zetaExplicitApproximation x U-(midpointPsi x : ℂ))‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by
      change _ ≤ _ + 2*(x^N)⁻¹ + _ at hr
      nlinarith only [hstep,hr,hright,htriv,htop,hbot,hleft,hV,mul_nonneg hK.le hV,mul_nonneg hJ.le hV])

end AnalyticNumberTheory.PrimeDistribution
