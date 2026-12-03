import AnalyticNumberTheory.PrimeDistribution.UniformCharacterRectangleHeights
import AnalyticNumberTheory.PrimeDistribution.VariableCharacterPerronContour
import AnalyticNumberTheory.PrimeDistribution.CharacterPerronEdgeBounds
import AnalyticNumberTheory.AnalyticTools.ComplexAnalysis.HorizontalPerronIntegral
import AnalyticNumberTheory.DirichletSeries.PerronCutoffLine

/-! # Uniform bounds for the three auxiliary edges at finite heights -/

noncomputable section

open Complex Set
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis AnalyticNumberTheory.DirichletSeries
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- A depth n at base x at least two absorbs the length of the left contour and
still saves a reciprocal factor n+1. -/
theorem nat_succ_mul_inv_pow_le {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    ((n : ℝ)+1)*(x^n)⁻¹ ≤ 4/((n : ℝ)+1) := by
  have hpow (k : ℕ) : ((k : ℝ)+1)^2 ≤ 4*(2 : ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      by_cases hk : k ≤ 1
      · interval_cases k <;> norm_num
      · have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        rw [Nat.cast_succ, pow_succ (2 : ℝ) k]
        nlinarith [sq_nonneg ((k : ℝ)-2)]
  have hx₀ : 0 < x := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = ((n : ℝ)+1)^2 / x^n := by ring
    _ ≤ 4 := (div_le_iff₀ (pow_pos hx₀ n)).mpr ((hpow n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hx n) (by norm_num)))

/-- For a primitive character there is a common good height in each unit interval.
On the logarithmic right abscissa all three auxiliary contour edges cost at most
K x log²(q(n+3))/n, with one absolute K and all x at least two. -/
theorem exists_uniform_characterPerron_edge_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ∃ t : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) ≤ t n ∧ t n ≤ (n : ℝ)+1) ∧
      (∀ n : ℕ, ∀ z : ℂ, |z.im| = t n → χ.LFunction z ≠ 0) ∧
      ∀ n : ℕ, 2 ≤ n → ∀ {x : ℝ}, 2 ≤ x →
        let E := K * (x/(n : ℝ) * (Real.log ((q : ℝ)*((n : ℝ)+3)))^2)
        (∀ y : ℝ, |y| = t n → ‖characterPerronHorizontalTo χ x n y (perronCutoffAbscissa x)‖ ≤ E) ∧
          ‖characterPerronLeftIntegral χ x n (t n)‖ ≤ E := by
  obtain ⟨C, hC, HC⟩ := exists_uniform_characterPerron_rectangle_heights
  refine ⟨8*C, by positivity, ?_⟩
  intro q _ hq χ hp
  obtain ⟨t, ht, hgood, H⟩ := HC hq hp
  refine ⟨t, ht, hgood, ?_⟩
  intro n hn x hx E
  let L := Real.log ((q : ℝ)*((n : ℝ)+3))
  let c := perronCutoffAbscissa x
  let a := characterPerronLeftEdge n
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hx₁ : 1 < x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have ht₀ := hn₀.trans_le (ht n).1
  have hL : 1 ≤ L := by
    have h := (conductor_log_bounds hq (x := (n : ℝ)+1) (by positivity)).1
    simpa [L, show (n : ℝ)+1+2=(n : ℝ)+3 by ring] using h
  have hL₀ : 0 ≤ L := by linarith
  have hlogx : (1/2 : ℝ) ≤ Real.log x :=
    (by linarith [Real.log_two_gt_d9] : (1/2 : ℝ) ≤ Real.log 2).trans (Real.log_le_log zero_lt_two hx)
  obtain ⟨hc, hc'⟩ := perronCutoffAbscissa_bounds hx
  have ha : a ≤ c := by dsimp [a,characterPerronLeftEdge]; linarith
  have hnum : x^c/Real.log x ≤ 6*x := by
    rw [div_le_iff₀ (Real.log_pos hx₁), show x^c=x*Real.exp 1 from rpow_perronCutoffAbscissa hx₁]
    have h₁ : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hx₀.le, mul_le_mul_of_nonneg_left hlogx (by positivity : 0 ≤ 6*x)]
  constructor
  · intro y hy
    have habs : 0 < |y| := hy.symm ▸ ht₀
    have hF (σ : ℝ) (hσ : σ ∈ Icc a c) :
        ‖-logDeriv χ.LFunction ((σ : ℂ)+y*I)‖ ≤ C*L^2 := by
      rw [norm_neg]
      exact (H n).1 σ ⟨hσ.1,hσ.2.trans hc'⟩ y hy
    have h := norm_horizontal_perron_integral_le (fun z => -logDeriv χ.LFunction z) hx₁ habs ha
      (mul_nonneg hC.le (sq_nonneg L)) hF
    change ‖characterPerronHorizontalTo χ x n y c‖ ≤ C*L^2 / |y| * (x^c/Real.log x) at h
    rw [hy] at h
    calc
      _ ≤ C*L^2 / t n * (x^c/Real.log x) := h
      _ ≤ C*L^2 / (n : ℝ) * (6*x) := mul_le_mul
        (div_le_div_of_nonneg_left (by positivity) hn₀ (ht n).1) hnum (by positivity) (by positivity)
      _ = (6*C)*(x/(n : ℝ)*L^2) := by ring
      _ ≤ E := mul_le_mul_of_nonneg_right (by linarith : 6*C ≤ 8*C) (by positivity)
  · have h := norm_characterPerronLeftIntegral_le hx₁.le ht₀.le (mul_nonneg hC.le hL₀)
      (by omega : 1 ≤ n) (H n).2
    have hmono : L ≤ x*L^2 := by
      calc
        L ≤ L*L := le_mul_of_one_le_right hL₀ hL
        _ ≤ x*(L*L) := le_mul_of_one_le_left (by positivity) hx₁.le
        _ = _ := by ring
    calc
      _ ≤ 2*t n*(C*L)*(x^n)⁻¹ := h
      _ ≤ 2*((n : ℝ)+1)*(C*L)*(x^n)⁻¹ := by gcongr; exact (ht n).2
      _ = (2*C*L)*(((n : ℝ)+1)*(x^n)⁻¹) := by ring
      _ ≤ (2*C*L)*(4/((n : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (nat_succ_mul_inv_pow_le hx n) (by positivity)
      _ ≤ (2*C*L)*(4/(n : ℝ)) := by gcongr; linarith
      _ = (8*C/(n : ℝ))*L := by ring
      _ ≤ (8*C/(n : ℝ))*(x*L^2) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = E := by dsimp [E,L]; ring

end AnalyticNumberTheory.PrimeDistribution
