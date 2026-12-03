import AnalyticNumberTheory.PrimeDistribution.FinitePerronWeights
import AnalyticNumberTheory.PrimeDistribution.UniformZetaRectangleHeights
import AnalyticNumberTheory.PrimeDistribution.VariableZetaPerronContour

/-! # The three finite-height error integrals in the zeta explicit formula -/

noncomputable section

open Complex Set
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.PrimeDistribution

/-- Each T at least two admits a zero-free height U between T and T+1 at which both
horizontal integrals and the left vertical integral cost O(x log²(T+3)/T).
The same height works for every cutoff x at least two. -/
theorem exists_uniform_zetaPerron_edge_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ}, 2 ≤ T → ∃ U : ℝ, T < U ∧ U < T+1 ∧
      (∀ z : ℂ, |z.im| = U → riemannZeta z ≠ 0) ∧ ∀ {x : ℝ}, 2 ≤ x →
      let E := K*(x/T*(Real.log (T+3))^2)
      (∀ y : ℝ, |y| = U → ‖zetaPerronHorizontalTo x T y (perronCutoffAbscissa x)‖ ≤ E) ∧
        ‖zetaPerronLeft x T U‖ ≤ E := by
  obtain ⟨C,hC,HC⟩ := exists_uniform_zetaPerron_rectangle_height
  refine ⟨8*C,by positivity,?_⟩
  intro T hT
  obtain ⟨U,hTU,hUT,hgood,hH,hV⟩ := HC hT
  refine ⟨U,hTU,hUT,hgood,?_⟩
  intro x hx E
  let L := Real.log (T+3)
  let a := perronLeftEdge T
  let c := perronCutoffAbscissa x
  let N := ⌈T⌉₊
  have hx₁ : 1 < x := by linarith
  have hT₀ : 0 < T := by linarith
  have hU := hT₀.trans hTU
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le (by linarith : 0 < T+3)).mpr (by linarith [Real.exp_one_lt_d9])
  have hL₀ : 0 ≤ L := by linarith
  have ha : a ≤ -1 := by dsimp [a,perronLeftEdge]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have haN : a ≤ -(N : ℝ) := by dsimp [a,perronLeftEdge,N]; linarith [Nat.cast_nonneg (α:=ℝ) ⌈T⌉₊]
  have hceil : T ≤ (N : ℝ) := Nat.le_ceil T
  obtain ⟨hc,hc'⟩ := perronCutoffAbscissa_bounds hx
  constructor
  · intro y hy
    have hF (σ : ℝ) (hσ : σ ∈ Icc a c) :
        ‖-logDeriv riemannZeta ((σ : ℂ)+y*I)‖ ≤ C*L^2 := by
      rw [norm_neg]
      exact hH σ ⟨hσ.1,hσ.2.trans hc'⟩ y hy
    have hh := norm_horizontal_perron_integral_le (fun z => -logDeriv riemannZeta z) hx₁
      (hy.symm ▸ hU) (show a ≤ c by change a ≤ perronCutoffAbscissa x; linarith) (mul_nonneg hC.le (sq_nonneg L)) hF
    change ‖zetaPerronHorizontalTo x T y c‖ ≤ C*L^2 / |y| * (x^c/Real.log x) at hh
    rw [hy] at hh
    calc
      _ ≤ C*L^2/U * (x^c/Real.log x) := hh
      _ ≤ C*L^2/T * (6*x) := mul_le_mul
        (div_le_div_of_nonneg_left (by positivity) hT₀ hTU.le)
        (perronCutoffAbscissa_weight_le hx)
        (div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _) (Real.log_pos hx₁).le) (by positivity)
      _ = (6*C)*(x/T*L^2) := by ring
      _ ≤ E := mul_le_mul_of_nonneg_right (by linarith : 6*C ≤ 8*C) (by positivity)
  · have h := norm_left_perron_integral_le (fun z => -logDeriv riemannZeta z) hx₁.le hU.le
      ha haN (mul_nonneg hC.le hL₀) (fun t ht => by simpa only [norm_neg] using hV t ht)
    change ‖zetaPerronLeft x T U‖ ≤ 2*U*(C*L)*(x^N)⁻¹ at h
    have hmono : L ≤ x*L^2 := by
      calc
        L ≤ L*L := le_mul_of_one_le_right hL₀ hL
        _ ≤ x*(L*L) := le_mul_of_one_le_left (by positivity) hx₁.le
        _ = _ := by ring
    calc
      _ ≤ 2*U*(C*L)*(x^N)⁻¹ := h
      _ ≤ 2*((N : ℝ)+1)*(C*L)*(x^N)⁻¹ := by gcongr; linarith
      _ = (2*C*L)*(((N : ℝ)+1)*(x^N)⁻¹) := by ring
      _ ≤ (2*C*L)*(4/((N : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (nat_succ_mul_inv_pow_le hx N) (by positivity)
      _ ≤ (2*C*L)*(4/T) := by gcongr; linarith
      _ = (8*C/T)*L := by ring
      _ ≤ (8*C/T)*(x*L^2) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = E := by dsimp [E,L]; ring

end AnalyticNumberTheory.PrimeDistribution
