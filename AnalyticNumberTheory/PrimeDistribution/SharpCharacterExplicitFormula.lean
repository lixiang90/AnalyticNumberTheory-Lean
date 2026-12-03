import AnalyticNumberTheory.PrimeDistribution.CharacterPerronEdgeLimits
import AnalyticNumberTheory.PrimeDistribution.SharpCharacterHeight

/-! # The exact midpoint explicit formula for a primitive Dirichlet character

The zero sum is truncated symmetrically at arbitrary real heights. The pole at zero
and the complete series at the negative integers are evaluated for each parity.
-/

noncomputable section

open Complex Finset Filter
open scoped Topology
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- The sharp, multiplicity-weighted zero sum converges as the real height tends to
infinity. Its limit includes the exact midpoint mass at every arithmetic endpoint. -/
theorem tendsto_sharpCharacterZeroSum {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hq : 2 ≤ q) {x : ℝ} (hx : 1 < x) :
    Tendsto (sharpCharacterZeroSum χ x) atTop
      (𝓝 (-characterOriginConstant χ-(1-(parityExp χ : ℂ))*(Real.log x : ℂ)+
        (characterTrivialZeroTerm χ x : ℂ)-midpointPsiChar x χ)) := by
  obtain ⟨t,ht,hoff,hpos,hneg,hleft⟩ := exists_tendsto_characterPerron_edges hp hq hx
  have htop : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => (ht n).1) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx₀ := zero_lt_one.trans hx
  have hright := (tendsto_characterPerron_midpoint χ hx₀ (c:=2) (by norm_num)).comp htop
  have htriv := (hasSum_neg_cpow_characterTrivialZero_div χ hx).tendsto_sum_nat
  have herr := (((hpos.sub hneg).add (hleft.const_mul I)).div_const (2*Real.pi*I : ℂ))
  let b := -characterOriginConstant χ-(1-(parityExp χ : ℂ))*(Real.log x : ℂ)
  have h := (((tendsto_const_nhds (x:=b)).add htriv).sub hright).add herr
  simp only [sub_zero,mul_zero,add_zero,zero_div] at h
  apply tendsto_sharpCharacterZeroSum_of_unit_heights (isPrimitive_ne_one hp hq) hx.le ht
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact (sharpCharacterZeroSum_eq_contour hp hq hx₀ (by linarith [(ht n).1]) n (hoff n)).symm

/-- The explicit formula for the midpoint twisted Chebyshev sum at every real x>1.
The elementary term is positive for both parities; only the even case also has −log x. -/
theorem tendsto_explicit_formula_midpointPsiChar {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hq : 2 ≤ q) {x : ℝ} (hx : 1 < x) :
    Tendsto (fun T : ℝ => -sharpCharacterZeroSum χ x T - characterOriginConstant χ -
      (1-(parityExp χ : ℂ))*(Real.log x : ℂ)+(characterTrivialZeroTerm χ x : ℂ)) atTop (𝓝 (midpointPsiChar x χ)) := by
  have h := ((((tendsto_sharpCharacterZeroSum hp hq hx).neg.sub_const (characterOriginConstant χ)).sub_const
    ((1-(parityExp χ : ℂ))*(Real.log x : ℂ))).add_const (characterTrivialZeroTerm χ x : ℂ))
  convert h using 1
  congr 1
  ring

end AnalyticNumberTheory.PrimeDistribution
