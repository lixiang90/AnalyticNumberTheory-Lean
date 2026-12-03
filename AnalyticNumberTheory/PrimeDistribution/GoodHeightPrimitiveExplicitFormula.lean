import AnalyticNumberTheory.PrimeDistribution.FiniteCharacterPerronEdges
import AnalyticNumberTheory.PrimeDistribution.PrimitiveExplicitFormulaError
import AnalyticNumberTheory.PrimeDistribution.CharacterPerronCutoff

/-! # Uniform sharp explicit formula along one good height in each unit interval -/

noncomputable section

open Complex
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- One height in every unit interval gives a sharp explicit formula with an absolute
constant, explicit dependence on x and the conductor, and the distance to the nearest
distinct prime power. The same heights apply at every cutoff. -/
theorem exists_good_height_primitive_explicit_formula_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∃ t : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) ≤ t n ∧ t n ≤ (n : ℝ)+1) ∧
      ∀ n : ℕ, 2 ≤ n → ∀ {x : ℝ}, 2 ≤ x →
        ‖primitiveCharacterExplicitApproximation χ x (t n) - midpointPsiChar x χ‖ ≤
          C * ((x/(n : ℝ))*((Real.log x)^2 + (Real.log ((q : ℝ)*((n : ℝ)+3)))^2) +
            Real.log x * min 1 (x/((n : ℝ)*primePowerCutoffDistance x))) := by
  obtain ⟨K,hK,HK⟩ := exists_uniform_characterPerron_edge_bounds
  refine ⟨608+3*K, by positivity, ?_⟩
  intro q _ hq χ hp
  obtain ⟨t, ht, hgood, Ht⟩ := HK hq hp
  refine ⟨t, ht, ?_⟩
  intro n hn x hx
  let L := Real.log ((q : ℝ)*((n : ℝ)+3))
  let D := primePowerCutoffDistance x
  let B := (x/(n : ℝ))*((Real.log x)^2+L^2)
  let V := Real.log x * min 1 (x/((n : ℝ)*D))
  let c := perronCutoffAbscissa x
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht₀ := hn₀.trans_le (ht n).1
  have hx₁ : 1 < x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hD : 0 < D := primePowerCutoffDistance_pos hx₀
  have hxlog := Real.log_pos hx₁
  have hL : 1 ≤ L := by
    have h := (conductor_log_bounds hq (x := (n : ℝ)+1) (by positivity)).1
    simpa [L, show (n : ℝ)+1+2=(n : ℝ)+3 by ring] using h
  have hscale : (x/(n : ℝ))*L^2 ≤ B :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
  have hV : 0 ≤ V := mul_nonneg hxlog.le (le_min zero_le_one (by positivity))
  have hR := norm_primitiveCharacterExplicitApproximation_sub_midpoint_le_edges hp hq hx ht₀
    (perronCutoffAbscissa_bounds hx).1 n (hgood n)
  have hP := norm_twisted_perron_sub_midpoint_le χ hx ht₀
  have hmain : x*(Real.log x)^2 / t n ≤ B := by
    calc
      _ ≤ x*(Real.log x)^2/(n : ℝ) := div_le_div_of_nonneg_left (by positivity) hn₀ (ht n).1
      _ = (x/(n : ℝ))*(Real.log x)^2 := by ring
      _ ≤ B := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  have hclose : Real.log x * min 1 (x/(t n*D)) ≤ V := by
    apply mul_le_mul_of_nonneg_left _ hxlog.le
    exact min_le_min le_rfl (div_le_div_of_nonneg_left hx₀.le (by positivity)
      (mul_le_mul_of_nonneg_right (ht n).1 hD.le))
  have hP' := hP.trans (mul_le_mul_of_nonneg_left (add_le_add hmain hclose) (by norm_num))
  have hone : 1/(n : ℝ) ≤ B := by
    calc
      _ ≤ x/(n : ℝ) := div_le_div_of_nonneg_right hx₁.le hn₀.le
      _ ≤ (x/(n : ℝ))*L^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
      _ ≤ B := hscale
  have htriv : 2*(x^n)⁻¹ ≤ 8*B := by
    have hsmall : (x^n)⁻¹ ≤ ((n : ℝ)+1)*(x^n)⁻¹ := le_mul_of_one_le_left (by positivity) (by linarith)
    have h₁ := hsmall.trans (nat_succ_mul_inv_pow_le hx n)
    have h₂ : 4/((n : ℝ)+1) ≤ 4/(n : ℝ) := div_le_div_of_nonneg_left (by norm_num) hn₀ (by linarith)
    linarith only [h₁, h₂, hone, show 4/(n : ℝ)=4*(1/(n : ℝ)) by ring]
  have hKscale := mul_le_mul_of_nonneg_left hscale hK.le
  have htop := ((Ht n hn hx).1 (t n) (abs_of_pos ht₀)).trans hKscale
  have hbot := ((Ht n hn hx).1 (-(t n)) (by simp [abs_of_pos ht₀])).trans hKscale
  have hleft := (Ht n hn hx).2.trans hKscale
  change _ ≤ (608+3*K)*(B+V)
  refine hR.trans ?_
  nlinarith only [hP', htriv, htop, hbot, hleft, hV, mul_nonneg hK.le hV]

end AnalyticNumberTheory.PrimeDistribution
