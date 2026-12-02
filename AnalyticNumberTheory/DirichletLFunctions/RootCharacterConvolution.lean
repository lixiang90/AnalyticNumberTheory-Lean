import AnalyticNumberTheory.DirichletLFunctions.QuadraticConvolution
import AnalyticNumberTheory.DivisorProblems.DirichletHyperbola
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Square-root weighting of a character convolution

The coefficients of ζ(s)L(s,χ), weighted by the reciprocal square root,
admit an exact hyperbola decomposition. For a real character every square
contributes at least the reciprocal of its root.
-/

noncomputable section

open Finset Filter ArithmeticFunction
open AnalyticNumberTheory.DivisorProblems
open scoped LSeries.notation Topology

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The reciprocal square root of a natural number as a complex weight. -/
def reciprocalRoot (n : ℕ) : ℂ := (((Real.sqrt n)⁻¹ : ℝ) : ℂ)

/-- The sharp partial sum of the coefficients of ζ(s)L(s,χ), weighted by 1/√n. -/
def rootWeightedZetaMul {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  partialSum (fun n => χ.zetaMul n * reciprocalRoot n) x

/-- Reciprocal square-root weighting distributes over both factors of the convolution. -/
theorem zetaMul_mul_reciprocalRoot {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    χ.zetaMul n * reciprocalRoot n =
      ((fun d : ℕ => χ d * reciprocalRoot d) ⍟ reciprocalRoot) n := by
  have hm (a b : ℕ) : reciprocalRoot (a * b) = reciprocalRoot a * reciprocalRoot b := by
    simp [reciprocalRoot, Real.sqrt_mul (Nat.cast_nonneg a), mul_comm]
  have hc : χ.zetaMul n = ∑ d ∈ n.divisors, χ d := by
    rw [DirichletCharacter.zetaMul, coe_zeta_mul_apply]
    exact sum_congr rfl fun d hd => by simp [toArithmeticFunction, (Nat.pos_of_mem_divisors hd).ne']
  rw [hc, ← Nat.sum_divisorsAntidiagonal (fun d _ => χ d), sum_mul, LSeries.convolution_def]
  apply sum_congr rfl
  intro u hu
  have hn := (Nat.mem_divisorsAntidiagonal.mp hu).1
  rw [← hn, hm, mul_assoc]

/-- The exact hyperbola identity after the symmetric split at √x.
The second sum retains only the tail above the splitting point. -/
theorem rootWeightedZetaMul_hyperbola {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    rootWeightedZetaMul χ x =
      (∑ d ∈ Icc 1 ⌊Real.sqrt x⌋₊,
        (χ d * reciprocalRoot d) * partialSum reciprocalRoot (x / d)) +
      ∑ m ∈ Icc 1 ⌊Real.sqrt x⌋₊, reciprocalRoot m *
        (partialSum (fun d : ℕ => χ d * reciprocalRoot d) (x / m) -
         partialSum (fun d : ℕ => χ d * reciprocalRoot d) (Real.sqrt x)) := by
  unfold rootWeightedZetaMul
  simp_rw [zetaMul_mul_reciprocalRoot]
  rw [dirichlet_hyperbola_sqrt]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  unfold partialSum
  ring

/-- The square terms alone imply a logarithmic lower bound for every real
character, including the principal character. -/
theorem log_sqrt_le_rootWeightedZetaMul {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ ^ 2 = 1) {x : ℝ} (hx : 0 ≤ x) :
    Real.log (Real.sqrt x) ≤ (rootWeightedZetaMul χ x).re := by
  let S := Icc 1 ⌊Real.sqrt x⌋₊
  let w (n : ℕ) := (χ.zetaMul n).re * (Real.sqrt n)⁻¹
  have hn (n : ℕ) : 0 ≤ w n :=
    mul_nonneg (DirichletCharacter.zetaMul_nonneg hχ n).1 (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hsubset : S.image (fun n => n ^ 2) ⊆ Icc 1 ⌊x⌋₊ := by
    intro k hk
    obtain ⟨n, hnS, rfl⟩ := mem_image.mp hk
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hnS
    have hr : (n : ℝ) ≤ Real.sqrt x :=
      (Nat.cast_le.mpr hhi).trans (Nat.floor_le (Real.sqrt_nonneg _))
    have hx' := (pow_le_pow_left₀ (Nat.cast_nonneg n) hr 2).trans_eq (Real.sq_sqrt hx)
    exact mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega)), Nat.le_floor (by exact_mod_cast hx')⟩
  calc
    _ ≤ (harmonic ⌊Real.sqrt x⌋₊ : ℝ) := log_le_harmonic_floor _ (Real.sqrt_nonneg _)
    _ = ∑ n ∈ S, (n : ℝ)⁻¹ := by simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, S]
    _ ≤ ∑ n ∈ S, w (n ^ 2) := by
      apply sum_le_sum
      intro n hnS
      have h := one_le_zetaMul_square hχ (mem_Icc.mp hnS).1
      simpa only [w, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg n), one_mul] using
        mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (Nat.cast_nonneg n : 0 ≤ (n : ℝ)))
    _ = ∑ n ∈ S.image (fun n => n ^ 2), w n := by
      rw [sum_image]
      exact fun _ _ _ _ he => Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) he
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, w n := sum_le_sum_of_subset_of_nonneg hsubset (fun n _ _ => hn n)
    _ = _ := by simp only [rootWeightedZetaMul, partialSum, w, reciprocalRoot, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- The square-root weighted convolution of a real character grows without bound. -/
theorem tendsto_rootWeightedZetaMul_re {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ ^ 2 = 1) :
    Tendsto (fun x => (rootWeightedZetaMul χ x).re) atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx => log_sqrt_le_rootWeightedZetaMul hχ hx)
    (Real.tendsto_log_atTop.comp Real.tendsto_sqrt_atTop)

end AnalyticNumberTheory.DirichletLFunctions
