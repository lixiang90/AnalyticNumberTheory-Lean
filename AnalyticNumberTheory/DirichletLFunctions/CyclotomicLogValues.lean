import AnalyticNumberTheory.DirichletLFunctions.PolyaTruncation
import AnalyticNumberTheory.DirichletLFunctions.GaussSums
import AnalyticNumberTheory.DirichletLFunctions.Characters
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Primitive Dirichlet values at one as cyclotomic logarithms

The finite Fourier transform of a primitive character turns its radially
damped harmonic series into a finite sum of principal logarithms.
Abel's limit theorem takes the radius to one.
-/

noncomputable section

open Complex Finset Filter
open AnalyticNumberTheory.DirichletSeries
open scoped Topology

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Radial Abel limit of the harmonic series of a nonprincipal character. -/
theorem tendsto_char_harmonic_abel (hχ : χ ≠ 1) :
    Tendsto (fun r : ℝ => ∑' n : ℕ, (χ n / (n : ℂ)) * (r : ℂ) ^ n)
      (𝓝[<] 1) (𝓝 (χ.LFunction 1)) := by
  apply (tendsto_map'_iff (g := Complex.ofReal)
    (f := fun z : ℂ => ∑' n : ℕ, (χ n / (n : ℂ)) * z ^ n)).mp
  apply Complex.tendsto_tsum_powerSeries_nhdsWithin_lt
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply (tendsto_dirichletPoly_LFunction hχ (s := 1) (by norm_num)).congr'
  filter_upwards with N
  simp only [dirichletPoly, cpow_neg_one, div_eq_mul_inv]
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, sum_Icc_succ_top (by omega), ih]

/-- Inside the unit disk the primitive Gauss sum times the character power
series is a finite sum of logarithms of cyclotomic factors. -/
theorem gaussSum_mul_harmonic_abel_eq (hχ : χ.IsPrimitive) {z : ℂ} (hz : ‖z‖ < 1) :
    gaussSum χ⁻¹ 1 * (∑' n : ℕ, (χ n / (n : ℂ)) * z ^ n) =
      ∑ a : ZMod q, χ⁻¹ a * (-Complex.log (1 - z * ZMod.stdAddChar a)) := by
  have hg (n : ℕ) : ∑ a : ZMod q, χ⁻¹ a * (ZMod.stdAddChar a) ^ n =
      χ n * gaussSum χ⁻¹ 1 := by
    calc
      _ = gaussSum χ⁻¹ (n : ZMod q) := by
        simp only [gaussSum, _root_.gaussSum, AddChar.mulShift_apply, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
      _ = _ := by simpa only [inv_inv] using gaussSum_eq_inv_mul_of_isPrimitive hχ.inv (n : ZMod q)
  have hs := hasSum_sum (s := (univ : Finset (ZMod q))) fun a _ =>
    (Complex.hasSum_taylorSeries_neg_log (z := z * ZMod.stdAddChar a)
      (by simpa [ZMod.stdAddChar_apply] using hz)).mul_left (χ⁻¹ a)
  rw [← hs.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro n
  calc
    _ = (χ n * gaussSum χ⁻¹ 1) * (z ^ n / n) := by ring
    _ = (∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar a ^ n) * (z ^ n / n) := by rw [hg]
    _ = _ := by rw [sum_mul]; apply sum_congr rfl; intro a _; rw [mul_pow]; ring

private theorem one_sub_stdAddChar_mem_slitPlane {a : ZMod q} (ha : a ≠ 0) :
    1 - ZMod.stdAddChar a ∈ Complex.slitPlane := by
  let z := ZMod.stdAddChar a
  have hz : ‖z‖ = 1 := by simp [z, ZMod.stdAddChar_apply]
  have hz1 : z ≠ 1 := fun h => ha (ZMod.injective_stdAddChar (h.trans ZMod.stdAddChar.map_zero_eq_one.symm))
  rw [mem_slitPlane_iff, sub_re, one_re, sub_im, one_im, zero_sub, neg_ne_zero]
  by_cases hi : z.im = 0
  · left
    apply sub_pos.mpr ((Complex.re_le_norm z).trans_eq hz |>.lt_of_ne ?_)
    exact fun he => hz1 (Complex.ext he hi)
  · exact Or.inr hi

/-- The primitive value at one multiplied by the Gauss sum of the inverse
character is a finite, branch-specified sum of cyclotomic logarithms. -/
theorem gaussSum_mul_LFunction_one_eq_cyclotomicLog (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    gaussSum χ⁻¹ 1 * χ.LFunction 1 =
      ∑ a : ZMod q, χ⁻¹ a * (-Complex.log (1 - ZMod.stdAddChar a)) := by
  have hq := three_le_level_of_ne_one hne
  have hL := (tendsto_char_harmonic_abel hne).const_mul (gaussSum χ⁻¹ 1)
  have hr : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] 1) (𝓝 (1 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt (s := Set.Iio (1 : ℝ)) (x := 1)).tendsto
  have hsum := tendsto_finsetSum (univ : Finset (ZMod q)) fun a _ =>
    (show Tendsto (fun r : ℝ => χ⁻¹ a * (-Complex.log (1 - (r : ℂ) * ZMod.stdAddChar a)))
      (𝓝[<] 1) (𝓝 (χ⁻¹ a * (-Complex.log (1 - ZMod.stdAddChar a)))) from by
      by_cases ha : a = 0
      · subst a
        simp [χ⁻¹.map_zero' (by omega : q ≠ 1)]
      · have hw : Tendsto (fun r : ℝ => 1 - (r : ℂ) * ZMod.stdAddChar a) (𝓝[<] 1)
            (𝓝 (1 - ZMod.stdAddChar a)) := by
          simpa using tendsto_const_nhds.sub (hr.mul_const (ZMod.stdAddChar a))
        exact (hw.clog (one_sub_stdAddChar_mem_slitPlane ha)).neg.const_mul _)
  apply tendsto_nhds_unique hL (hsum.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with r (hr1 : r < 1) (hr0 : 0 < r)
  exact (gaussSum_mul_harmonic_abel_eq hχ (z := (r : ℂ)) (by simpa [abs_of_pos hr0] using hr1)).symm

/-- Explicit value of a primitive nonprincipal L-function at one. -/
theorem LFunction_one_eq_cyclotomicLog (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    χ.LFunction 1 = (∑ a : ZMod q, χ⁻¹ a * (-Complex.log (1 - ZMod.stdAddChar a))) /
      gaussSum χ⁻¹ 1 := by
  rw [eq_div_iff (gaussSum_one_ne_zero_of_isPrimitive hχ.inv), mul_comm]
  exact gaussSum_mul_LFunction_one_eq_cyclotomicLog hχ hne

end AnalyticNumberTheory.DirichletLFunctions
