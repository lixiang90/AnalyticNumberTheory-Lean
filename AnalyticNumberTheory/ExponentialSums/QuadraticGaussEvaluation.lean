import AnalyticNumberTheory.ExponentialSums.QuadraticPoissonIntegrals
import Mathlib.Order.Filter.AtTopBot.Interval

/-! # The sign of the quadratic Gauss sum

The even and odd Fourier frequencies tile the real line by two translated
families of intervals. Their common improper Fresnel integral fixes the
complex phase of the complete sum at every positive modulus.
-/

noncomputable section

open Finset Real Complex MeasureTheory Filter
open AnalyticNumberTheory.AnalyticTools
open scoped Topology

namespace AnalyticNumberTheory.ExponentialSums

private def parityEquiv : ℤ × Fin 2 ≃ ℤ where
  toFun x := -(2 * x.1 + x.2.val)
  invFun k := ((-k) / 2, ⟨((-k) % 2).toNat, by omega⟩)
  left_inv := by
    rintro ⟨z, j⟩
    apply Prod.ext
    · dsimp
      omega
    · apply Fin.ext
      dsimp
      omega
  right_inv := by intro k; dsimp; omega

private theorem hasSum_parity_pairs {J : ℤ → ℂ} {S : ℂ} (h : HasSum J S) :
    HasSum (fun z : ℤ => J (-(2 * z)) + J (-(2 * z + 1))) S := by
  have hp := parityEquiv.hasSum_iff.mpr h
  have hh := hp.prod_fiberwise (fun z => hasSum_fintype (fun j : Fin 2 => J (parityEquiv (z, j))))
  simpa [parityEquiv, Function.comp_def, Fin.sum_univ_two] using hh

/-- Adjacent quadratic Fresnel cells combine into one integral with its exact endpoints. -/
theorem sum_quadraticFresnelCell (q N : ℕ) (c : ℝ) :
    ∑ z ∈ Ico (-(N : ℤ)) N, quadraticFresnelCell q c z =
      ∫ t in ((-(N : ℝ) + c) * q)..(((N : ℝ) + c) * q), e (t ^ 2 / q) := by
  let A (i : ℕ) := ((i : ℝ) - N + c) * q
  let W (t : ℝ) := e (t ^ 2 / q)
  have hc : Continuous W := by unfold W e; fun_prop
  have hre : (∑ i ∈ range (2 * N), quadraticFresnelCell q c ((i : ℤ) - N)) =
      ∑ z ∈ Ico (-(N : ℤ)) N, quadraticFresnelCell q c z := by
    refine sum_bij (fun i _ => (i : ℤ) - N) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      have h := mem_range.mp hi
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i _ j _ he
      omega
    · intro z hz
      obtain ⟨hl, hu⟩ := mem_Ico.mp hz
      exact ⟨(z + N).toNat, mem_range.mpr (by omega), by omega⟩
  rw [← hre]
  calc
    _ = ∑ i ∈ range (2 * N), ∫ t in A i..A (i + 1), W t := by
      apply sum_congr rfl
      intro i _
      dsimp only [quadraticFresnelCell, A, W]
      push_cast
      ring_nf
    _ = ∫ t in A 0..A (2 * N), W t :=
      intervalIntegral.sum_integral_adjacent_intervals fun i _ => hc.intervalIntegrable (A i) (A (i + 1))
    _ = _ := by
      dsimp only [A, W]
      push_cast
      ring_nf

/-- The improper Fresnel integral with independently moving left and right endpoints. -/
theorem tendsto_scaled_fresnel_of_endpoints {ι : Type*} {l : Filter ι}
    {a b : ι → ℝ} (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) {v : ℝ} (hv : 0 < v) :
    Tendsto (fun i => ∫ t in a i..b i, e (v * t ^ 2)) l
      (𝓝 (((Real.sqrt v)⁻¹ : ℝ) * ((1 + Complex.I) / 2) : ℂ)) := by
  have hd := Real.sqrt_pos.mpr hv
  have hleft : Tendsto (fun i => 1 - Real.sqrt v * a i) l atTop := by
    simpa only [Function.comp_def, sub_eq_add_neg, mul_neg] using
      tendsto_atTop_add_const_left l 1 ((tendsto_neg_atBot_atTop.comp ha).const_mul_atTop hd)
  have hright : Tendsto (fun i => 1 + Real.sqrt v * b i) l atTop :=
    tendsto_atTop_add_const_left l 1 (hb.const_mul_atTop hd)
  have hl : Tendsto (fun i => 3 / (1 - Real.sqrt v * a i)) l (𝓝 0) := tendsto_const_nhds.div_atTop hleft
  have hr : Tendsto (fun i => 3 / (1 + Real.sqrt v * b i)) l (𝓝 0) := tendsto_const_nhds.div_atTop hright
  have he := (hl.add hr).const_mul (Real.sqrt v)⁻¹
  rw [add_zero, mul_zero] at he
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [ha.eventually_le_atBot 0, hb.eventually_ge_atTop 0] with i hai hbi
  exact norm_scaled_fresnel_sub_le hai hbi hv

/-- Each translated family of cells contributes the same limiting Gaussian integral. -/
theorem tendsto_sum_quadraticFresnelCell (q : ℕ) [NeZero q] (c : ℝ) :
    Tendsto (fun N : ℕ => ∑ z ∈ Ico (-(N : ℤ)) N, quadraticFresnelCell q c z) atTop
      (𝓝 ((Real.sqrt q : ℂ) * ((1 + Complex.I) / 2))) := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have ha : Tendsto (fun N : ℕ => (-(N : ℝ) + c) * q) atTop atBot :=
    (tendsto_atBot_add_const_right atTop c (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).atBot_mul_const hq
  have hb : Tendsto (fun N : ℕ => ((N : ℝ) + c) * q) atTop atTop :=
    (tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop).atTop_mul_const hq
  simp_rw [sum_quadraticFresnelCell]
  simpa only [div_eq_inv_mul, Real.sqrt_inv, inv_inv] using
    tendsto_scaled_fresnel_of_endpoints ha hb (inv_pos.mpr hq)

/-- The full complex quadratic Gauss sum at every positive modulus, with its phase:
S(q,1,2) = (1 + exp(-πiq/2)) √q (1+i)/2. -/
theorem completeExpSum_quadratic_fresnel (q : ℕ) [NeZero q] :
    completeExpSum q 1 2 = (1 + e (-(q : ℝ) / 4)) * ((Real.sqrt q : ℂ) * ((1 + Complex.I) / 2)) := by
  have H := hasSum_parity_pairs (hasSum_quadraticPoissonCoeff q)
  simp_rw [quadraticPoissonCoeff_even, quadraticPoissonCoeff_odd] at H
  have hp := H.comp (Finset.tendsto_Ico_neg (R := ℤ))
  have he := tendsto_sum_quadraticFresnelCell q 0
  have ho := (tendsto_sum_quadraticFresnelCell q (1 / 2)).const_mul (e (-(q : ℝ) / 4))
  have h := he.add ho
  rw [add_mul, one_mul]
  apply tendsto_nhds_unique _ h
  simpa only [Function.comp_def, sum_add_distrib, ← mul_sum, Pi.add_apply] using hp

end AnalyticNumberTheory.ExponentialSums
