import AnalyticNumberTheory.PrimeDistribution.LinearMangoldtSlope
import AnalyticNumberTheory.PrimeDistribution.SymmetricZeroCounts
import AnalyticNumberTheory.RiemannZeta.RiemannHypothesis

/-! # Truncating the linear Chebyshev zero sum

The error separates into a first-order remainder for the retained zeros and an
inverse-square tail for all omitted zeros. Boundary zeros may be taken on either side.
-/

noncomputable section

open Complex Finset Filter Set
open scoped Classical Topology
open AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.AnalyticTools.EntireFunctions
open AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

/-- A finite sharp sum over chosen distinct zeros, counting each with analytic multiplicity. -/
def sharpZeroSumOn (x : ℝ) (S : Finset CriticalStripZeros) : ℂ :=
  ∑ z ∈ S, (zeroMultiplicity z : ℂ)*((x : ℂ)^(z : ℂ)/(z : ℂ))

/-- The inclusive symmetric cutoff gives the usual sharp zero sum. -/
theorem sharpZeroSumOn_upTo (x T : ℝ) :
    sharpZeroSumOn x (criticalStripZerosUpTo T) = sharpZetaZeroSum x T := by
  apply Finset.sum_subtype_of_mem (s := nontrivialZerosUpTo T) (p := (· ∈ CriticalStripZeros))
    (fun z : ℂ => (zeroMultiplicity z : ℂ)*((x : ℂ)^z/z))
  intro z hz
  obtain ⟨ha,hb,hc,_⟩ := mem_nontrivialZerosUpTo.mp hz
  exact mem_criticalStripZeros.mpr ⟨ha,hb,hc⟩

private theorem hasSum_on_finset {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] (S : Finset ι) (g : ι → E) :
    HasSum (fun z => if z ∈ S then g z else 0) (∑ z ∈ S, g z) := by
  have h := hasSum_sum_of_ne_finset_zero (L := .unconditional ι) (s := S)
    (f := fun z => if z ∈ S then g z else 0) (fun z hz => ite_eq_right hz)
  convert h using 1
  exact sum_congr rfl fun z hz => (ite_eq_left hz).symm

/-- On RH, omitting only zeros of absolute ordinate at least T costs an explicit
inverse-square tail. For the retained zeros the error depends only on their total
multiplicity. The bound applies to either sign of h. -/
theorem norm_linear_zero_sum_sub_sharp_le_of_rh (hRH : RiemannHypothesisProp)
    (Z : ZetaZeroEnumeration) (S : Finset CriticalStripZeros) {x h T : ℝ}
    (hx : 1 ≤ x) (hxh : 1 ≤ x+h) (hs : |h| < x) (hh : h ≠ 0) (hT : 0 < T)
    (homit : ∀ z : CriticalStripZeros, z ∉ S → T ≤ |(z:ℂ).im|) :
    ‖(∑' n, linearPoleSlope (Z.zero n) x h) - sharpZeroSumOn x S‖ ≤
      |h|/(2*Real.sqrt (x-|h|)) * (∑ z ∈ S, (zeroMultiplicity z : ℝ)) +
      (((x+h)^(3/2 : ℝ)+x^(3/2 : ℝ))/|h|) * ∑' z : CriticalStripZeros,
        if T ≤ |(z:ℂ).im| then (zeroMultiplicity z : ℝ)/(z:ℂ).im^2 else 0 := by
  let m (z : CriticalStripZeros) : ℝ := zeroMultiplicity z
  let F (z : CriticalStripZeros) := (zeroMultiplicity z : ℂ)*linearPoleSlope (z:ℂ) x h
  let G (z : CriticalStripZeros) := (zeroMultiplicity z : ℂ)*((x:ℂ)^(z:ℂ)/(z:ℂ))
  let L (z : CriticalStripZeros) := if z ∈ S then m z else 0
  let H (z : CriticalStripZeros) := if T ≤ |(z:ℂ).im| then m z/(z:ℂ).im^2 else 0
  let A := |h|/(2*Real.sqrt (x-|h|))
  let B := ((x+h)^(3/2 : ℝ)+x^(3/2 : ℝ))/|h|
  have hreal (z : CriticalStripZeros) : (z:ℂ).re = 1/2 :=
    let hz := mem_criticalStripZeros.mp z.property
    hRH z hz.1 hz.2.1 hz.2.2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hH (z : CriticalStripZeros) : 0 ≤ H z := by dsimp only [H,m]; split_ifs <;> positivity
  have hsH : Summable H := summable_zeroMultiplicity_div_im_sq.of_nonneg_of_le hH
    (fun z => by dsimp only [H,m]; split_ifs <;> first | exact le_rfl | positivity)
  have hF₀ := (summable_norm_linearPoleWeight_zeta Z hx).1.of_norm
  have hF₁ := (summable_norm_linearPoleWeight_zeta Z hxh).1.of_norm
  have hF : HasSum F (∑' n, linearPoleSlope (Z.zero n) x h) :=
    Z.hasSum_distinct (f := fun z => linearPoleSlope z x h) (hasSum_linearPoleSlope hF₀ hF₁).summable.hasSum
  have hG := hasSum_on_finset S G
  have hL : HasSum L (∑ z ∈ S, m z) := hasSum_on_finset S m
  change ‖(∑' n, linearPoleSlope (Z.zero n) x h)-(∑ z ∈ S, G z)‖ ≤ A*(∑ z ∈ S, m z)+B*(∑' z, H z)
  apply (hF.sub hG).norm_le_of_bounded ((hL.mul_left A).add (hsH.hasSum.mul_left B))
  intro z
  by_cases hz : z ∈ S
  · rw [ite_eq_left hz, show L z = m z from ite_eq_left hz]
    change ‖(zeroMultiplicity z : ℂ)*linearPoleSlope (z:ℂ) x h - (zeroMultiplicity z : ℂ)*_‖ ≤ _
    rw [← mul_sub, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (norm_linearPoleSlope_sub_residue_le_critical (hreal z) hs hh)
      (Nat.cast_nonneg _)).trans (by dsimp only [m,A]; linarith [mul_nonneg hB (hH z)])
  · have hzT := homit z hz
    have hheight := norm_linearPoleSlope_le_height (abs_pos.mp (hT.trans_le hzT))
      (zero_lt_one.trans_le hx) (zero_lt_one.trans_le hxh) hh
    rw [hreal z, show (1:ℝ)/2+1 = 3/2 by norm_num] at hheight
    rw [ite_eq_right hz, sub_zero, show L z = 0 from ite_eq_right hz, mul_zero, zero_add,
      show H z = m z/(z:ℂ).im^2 from ite_eq_left hzT]
    change ‖(zeroMultiplicity z : ℂ)*_‖ ≤ _
    rw [norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hheight (Nat.cast_nonneg _)).trans_eq (by
      dsimp only [m,B]; simp only [div_eq_mul_inv, mul_inv_rev]; ring)

private theorem rpow_three_halves {v : ℝ} (hv : 0 < v) :
    v^(3/2 : ℝ) = v*Real.sqrt v := by
  rw [show (3:ℝ)/2=1+1/2 by norm_num, Real.rpow_add hv, Real.rpow_one, ← Real.sqrt_eq_rpow]

private theorem endpoint_three_halves_le {x v : ℝ} (hx : 0 < x) (hv : 0 < v) (hvx : v ≤ 3*x/2) :
    v^(3/2 : ℝ) ≤ 2*x*Real.sqrt x := by
  have hr : Real.sqrt v ≤ 4/3*Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith only [Real.sq_sqrt hx.le, hvx, hx.le]
  rw [rpow_three_halves hv]
  exact (mul_le_mul hvx hr (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)

/-- Beyond one absolute height, every finite cutoff retaining all zeros below T and
only zeros up to T has explicit low- and high-ordinate errors. The cutoff may split
the boundary ordinates. No condition linking h and T is needed. -/
theorem eventually_linear_zero_sum_sub_sharp_le_of_rh (hRH : RiemannHypothesisProp) :
    ∀ᶠ T : ℝ in atTop, ∀ (Z : ZetaZeroEnumeration) (S : Finset CriticalStripZeros) {x h : ℝ},
      3 ≤ x → 0 < |h| → |h| ≤ x/2 → S ⊆ criticalStripZerosUpTo T →
      (∀ z : CriticalStripZeros, z ∉ S → T ≤ |(z:ℂ).im|) →
      ‖(∑' n, linearPoleSlope (Z.zero n) x h) - sharpZeroSumOn x S‖ ≤
        (13/40)*(|h| *T*Real.log T/Real.sqrt x) +
        (39/40)*(x*Real.sqrt x*Real.log T/(|h| *T)) := by
  let c : ℝ := 13/40
  have hc : 1/Real.pi < c := by
    rw [div_lt_iff₀ Real.pi_pos]
    dsimp only [c]
    linarith [Real.pi_gt_d2]
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_symmetric_zero_count_le hc,
    eventually_symmetric_zero_tail_le hc] with T hT hcount htail
  intro Z S x h hx hh hs hsub homit
  have hx₀ : 0 < x := by linarith
  have hT₀ : 0 < T := by linarith
  have hx₁ : 1 ≤ x+h := by linarith [neg_abs_le h]
  have hxh : 0 < x+h := zero_lt_one.trans_le hx₁
  have hsx : 0 < x-|h| := by linarith
  have hroot := Real.sqrt_pos.mpr hx₀
  have hroots := Real.sqrt_pos.mpr hsx
  have hr : Real.sqrt x ≤ 2*Real.sqrt (x-|h|) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [Real.sq_sqrt hsx.le, hs, hx₀.le]
  have ha := div_le_div_of_nonneg_left hh.le hroot hr
  have hb : (((x+h)^(3/2:ℝ)+x^(3/2:ℝ))/|h|) ≤ 3*x*Real.sqrt x/|h| := by
    apply div_le_div_of_nonneg_right _ hh.le
    rw [rpow_three_halves hx₀]
    linarith only [endpoint_three_halves_le hx₀ hxh (by linarith [le_abs_self h])]
  have hs_count : (∑ z ∈ S, (zeroMultiplicity z:ℝ)) ≤ c*T*Real.log T := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => Nat.cast_nonneg (α:=ℝ) (zeroMultiplicity z))).trans
    apply le_trans ?_ hcount
    exact le_of_eq (Finset.sum_subtype_of_mem (s:=nontrivialZerosUpTo T) (p := (· ∈ CriticalStripZeros))
      (fun z : ℂ => (zeroMultiplicity z:ℝ)) (by
        intro z hz
        obtain ⟨h₀,h₁,h₂,_⟩ := mem_nontrivialZerosUpTo.mp hz
        exact mem_criticalStripZeros.mpr ⟨h₀,h₁,h₂⟩))
  have htotal := norm_linear_zero_sum_sub_sharp_le_of_rh hRH Z S (by linarith : 1 ≤ x)
    hx₁ (sub_pos.mp hsx) (abs_pos.mp hh) hT₀ homit
  apply htotal.trans
  have hlow := mul_le_mul ha hs_count (Finset.sum_nonneg (fun z _ => Nat.cast_nonneg (α:=ℝ) (zeroMultiplicity z)))
    (div_nonneg hh.le hroot.le)
  have hhigh := mul_le_mul hb htail (tsum_nonneg (fun z => by split_ifs <;> positivity)) (by positivity)
  exact (add_le_add hlow hhigh).trans_eq (by dsimp only [c]; simp only [div_eq_mul_inv, mul_inv_rev]; ring)

end AnalyticNumberTheory.PrimeDistribution
