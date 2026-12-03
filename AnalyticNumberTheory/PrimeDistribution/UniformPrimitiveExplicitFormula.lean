import AnalyticNumberTheory.PrimeDistribution.GoodHeightPrimitiveExplicitFormula
import AnalyticNumberTheory.PrimeDistribution.SharpCharacterUnitInterval

/-! # The sharp finite-height explicit formula for primitive Dirichlet characters -/

noncomputable section

open Complex Set
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- The sharp midpoint explicit formula at every x,T at least two and every primitive
character of level at least two. The height is arbitrary, including the ordinate of a zero.
The constant is independent of x, T, the conductor, and the parity. -/
theorem uniform_primitive_character_explicit_formula :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∀ {x T : ℝ}, 2 ≤ x → 2 ≤ T →
        ‖primitiveCharacterExplicitApproximation χ x T - midpointPsiChar x χ‖ ≤
          C * ((x/T)*((Real.log x)^2 + (Real.log ((q : ℝ)*(T+3)))^2) +
            Real.log x * min 1 (x/(T*primePowerCutoffDistance x))) := by
  obtain ⟨A,hA,HA⟩ := exists_good_height_primitive_explicit_formula_bound
  let J := jensenUnitZeroDensityConst
  have hJ : 0 < J := jensenUnitZeroDensityConst_pos
  refine ⟨2*A+6*J, by positivity, ?_⟩
  intro q _ hq χ hp x T hx hT
  obtain ⟨t, ht, H⟩ := HA hq hp
  let n := ⌊T⌋₊
  let l := Real.log ((q : ℝ)*((n : ℝ)+3))
  let L := Real.log ((q : ℝ)*(T+3))
  let D := primePowerCutoffDistance x
  let W := (x/T)*((Real.log x)^2 + L^2)
  let V := Real.log x * min 1 (x/(T*D))
  have hT₀ : 0 < T := by linarith
  have hx₁ : 1 < x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hlogx := Real.log_pos hx₁
  have hD : 0 < D := primePowerCutoffDistance_pos hx₀
  have hn : 2 ≤ n := (Nat.le_floor_iff hT₀.le).mpr (by exact_mod_cast hT)
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hTn : (n : ℝ) ≤ T := Nat.floor_le hT₀.le
  have hnT : T ≤ (n : ℝ)+1 := (Nat.lt_floor_add_one T).le
  have hl : 1 ≤ l := by
    have h := (conductor_log_bounds hq (x := (n : ℝ)+1) (by positivity)).1
    simpa [l, show (n : ℝ)+1+2=(n : ℝ)+3 by ring] using h
  have hlL : l ≤ L := Real.log_le_log (by positivity : 0 < (q : ℝ)*((n : ℝ)+3))
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q))
  have hL := hl.trans hlL
  have hxscale : x/(n : ℝ) ≤ 2*(x/T) := by
    calc
      _ = (x/T)*(T/(n : ℝ)) := by field_simp
      _ ≤ (x/T)*2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hn₀).mpr (by linarith)) (by positivity)
      _ = _ := by ring
  have hWS : (x/T)*L^2 ≤ W := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
  have hmain : (x/(n : ℝ))*((Real.log x)^2+l^2) ≤ 2*W :=
    (mul_le_mul hxscale (add_le_add le_rfl (pow_le_pow_left₀ (by linarith) hlL 2))
      (by positivity) (by positivity)).trans_eq (by dsimp [W]; ring)
  have hratio : x/((n : ℝ)*D) ≤ 2*(x/(T*D)) := by
    convert mul_le_mul_of_nonneg_right hxscale (inv_nonneg.mpr hD.le) using 1 <;> ring
  have hnear : Real.log x * min 1 (x/((n : ℝ)*D)) ≤ 2*V := by
    have hm : min 1 (x/((n : ℝ)*D)) ≤ 2*min 1 (x/(T*D)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_one]
      exact le_min ((min_le_left 1 _).trans (by norm_num)) ((min_le_right _ _).trans hratio)
    exact (mul_le_mul_of_nonneg_left hm hlogx.le).trans_eq (by dsimp [V]; ring)
  have hgood := (H n hn hx).trans (mul_le_mul_of_nonneg_left (add_le_add hmain hnear) hA.le)
  have hdiff := norm_sharpCharacterZeroSum_sub_in_unit_interval (isPrimitive_ne_one hp hq) hx₁.le hn₀
    (show T ∈ Icc (n : ℝ) ((n : ℝ)+1) from ⟨hTn,hnT⟩)
    (show t n ∈ Icc (n : ℝ) ((n : ℝ)+1) from ht n)
  have hl₂ : l ≤ L^2 := hlL.trans (by simpa [sq] using le_mul_of_one_le_right (by linarith : 0 ≤ L) hL)
  have hvar : (x/(n : ℝ))*(3*J*l) ≤ (6*J)*W := by
    calc
      _ = (3*J)*((x/(n : ℝ))*l) := by ring
      _ ≤ (3*J)*((2*(x/T))*L^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul hxscale hl₂ (by linarith) (by positivity)) (by positivity)
      _ = (6*J)*((x/T)*L^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hWS (by positivity)
  have hstep : ‖primitiveCharacterExplicitApproximation χ x T -
      primitiveCharacterExplicitApproximation χ x (t n)‖ ≤ (6*J)*W := by
    have he : primitiveCharacterExplicitApproximation χ x T - primitiveCharacterExplicitApproximation χ x (t n) =
        sharpCharacterZeroSum χ x (t n) - sharpCharacterZeroSum χ x T := by
      unfold primitiveCharacterExplicitApproximation
      ring
    rw [he]
    exact hdiff.trans hvar
  have hV : 0 ≤ V := mul_nonneg hlogx.le (le_min zero_le_one (by positivity))
  change _ ≤ (2*A+6*J)*(W+V)
  calc
    _ = ‖(primitiveCharacterExplicitApproximation χ x T - primitiveCharacterExplicitApproximation χ x (t n)) +
          (primitiveCharacterExplicitApproximation χ x (t n) - midpointPsiChar x χ)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by nlinarith only [hstep,hgood,mul_nonneg hJ.le hV])

end AnalyticNumberTheory.PrimeDistribution
