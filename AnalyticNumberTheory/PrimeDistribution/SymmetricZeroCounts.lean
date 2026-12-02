import AnalyticNumberTheory.PrimeDistribution.ZeroTailAsymptotic
import AnalyticNumberTheory.PrimeDistribution.IntegratedShiftedZeros

/-! # Two-sided zero counts and reciprocal-square tails

Conjugation pairs the two open half planes without fixed points. With multiplicities,
both the symmetric count and the leading coefficient of its reciprocal-square tail
are twice the corresponding positive-ordinate quantities.
-/

noncomputable section

open Complex Finset Filter Set
open scoped Classical Topology ComplexConjugate
open AnalyticNumberTheory.RiemannZeta

namespace AnalyticNumberTheory.PrimeDistribution

/-- Complex conjugation as an involution of the distinct critical-strip zeros. -/
def zetaZeroConj : CriticalStripZeros ≃ CriticalStripZeros where
  toFun z := ⟨conj (z : ℂ), by
    simpa only [mem_criticalStripZeros, riemannZeta_conj, map_eq_zero, Complex.conj_re]
      using z.property⟩
  invFun z := ⟨conj (z : ℂ), by
    simpa only [mem_criticalStripZeros, riemannZeta_conj, map_eq_zero, Complex.conj_re]
      using z.property⟩
  left_inv z := Subtype.ext (Complex.conj_conj _)
  right_inv z := Subtype.ext (Complex.conj_conj _)

/-- Pairing a conjugation-invariant weight over the two half planes doubles its
positive-ordinate sum. Only the positive half needs a summability hypothesis. -/
theorem tsum_zetaZeros_eq_twice_positive {E : Type*} [NormedAddCommGroup E]
    (f : CriticalStripZeros → E) (hsym : ∀ z, f (zetaZeroConj z) = f z)
    (hs : Summable fun z : CriticalStripZeros => if 0 < (z:ℂ).im then f z else 0) :
    (∑' z, f z) = 2 • ∑' z : CriticalStripZeros, if 0 < (z:ℂ).im then f z else 0 := by
  let P (z : CriticalStripZeros) := if 0 < (z:ℂ).im then f z else 0
  have hpair (z : CriticalStripZeros) : f z = P z+P (zetaZeroConj z) := by
    have hne := im_ne_zero_of_mem_criticalStripZeros z.property
    change _ = (if 0 < (z:ℂ).im then f z else 0)+(if 0 < (conj (z:ℂ)).im then f (zetaZeroConj z) else 0)
    rcases lt_or_gt_of_ne hne with hz|hz <;> simp [hsym, hz, not_lt.mpr hz.le]
  change (∑' z, f z) = 2 • ∑' z, P z
  change Summable P at hs
  have hs' : Summable (fun z => P (zetaZeroConj z)) := zetaZeroConj.summable_iff.mpr hs
  rw [tsum_congr hpair, hs.tsum_add hs', zetaZeroConj.tsum_eq P, two_nsmul]

private theorem multiplicity_conj_zero (z : CriticalStripZeros) :
    zeroMultiplicity (zetaZeroConj z : ℂ) = zeroMultiplicity (z : ℂ) :=
  analyticOrderNatAt_riemannZeta_star (mem_criticalStripZeros.mp z.property).2.1
    (mem_criticalStripZeros.mp z.property).2.2

/-- The total multiplicity with |Im ρ| ≤ T is exactly 2N(T), including both
boundary ordinates. This identity holds for every real T. -/
theorem sum_nontrivialZerosUpTo_multiplicity_eq_twice (T : ℝ) :
    (∑ z ∈ nontrivialZerosUpTo T, (zeroMultiplicity z : ℝ)) = 2*(zeroCountUpTo T : ℝ) := by
  let S := criticalStripZerosUpTo T
  let P := positiveZerosUpTo T
  let m (z : CriticalStripZeros) : ℝ := zeroMultiplicity z
  let f (z : CriticalStripZeros) := if z ∈ S then m z else 0
  have hsym (z : CriticalStripZeros) : f (zetaZeroConj z) = f z := by
    simp only [f, S, mem_criticalStripZerosUpTo, m, multiplicity_conj_zero]
    change (if |(conj (z:ℂ)).im| ≤ T then _ else _) = _
    rw [Complex.conj_im, abs_neg]
  have hp (z : CriticalStripZeros) : (if 0 < (z:ℂ).im then f z else 0) =
      (if z ∈ P then m z else 0) := by
    simp only [P, positiveZerosUpTo, Finset.mem_filter, S, f]
    split_ifs <;> simp_all
  have hs : Summable (fun z : CriticalStripZeros => if 0 < (z:ℂ).im then f z else 0) :=
    summable_of_ne_finset_zero (s := P) (fun z hz => by rw [hp,ite_eq_right hz])
  have h := tsum_zetaZeros_eq_twice_positive f hsym hs
  rw [tsum_eq_sum (s := S) (fun z hz => ite_eq_right hz), tsum_congr hp,
    tsum_eq_sum (s := P) (fun z hz => ite_eq_right hz), two_nsmul] at h
  have hleft : (∑ z ∈ S, f z) = ∑ z ∈ nontrivialZerosUpTo T, (zeroMultiplicity z : ℝ) := by
    rw [show (∑ z ∈ S, f z) = ∑ z ∈ S, m z from sum_congr rfl (fun z hz => ite_eq_left hz)]
    apply Finset.sum_subtype_of_mem (s := nontrivialZerosUpTo T) (p := (· ∈ CriticalStripZeros))
      (fun z : ℂ => (zeroMultiplicity z : ℝ))
    intro z hz
    obtain ⟨h₀,h₁,h₂,_⟩ := mem_nontrivialZerosUpTo.mp hz
    exact mem_criticalStripZeros.mpr ⟨h₀,h₁,h₂⟩
  have hright : (∑ z ∈ P, if z ∈ P then m z else 0) = (zeroCountUpTo T : ℝ) :=
    (sum_congr rfl (fun z hz => ite_eq_left hz)).trans (sum_positiveZerosUpTo_multiplicity T)
  rwa [hleft, hright, ← two_mul] at h

/-- The complete sum of the multiplicity divided by the squared ordinate converges. -/
theorem summable_zeroMultiplicity_div_im_sq :
    Summable fun z : CriticalStripZeros => (zeroMultiplicity z : ℝ)/(z:ℂ).im^2 := by
  have hs : Summable fun z : CriticalStripZeros => (zeroMultiplicity z : ℝ)/(1+(z:ℂ).im^2) := by
    simpa only [zero_sub, even_two.neg_pow, zeroMultiplicity] using summable_criticalStripZeros_inv_one_add_sq 0
  apply (hs.mul_left 2).of_norm_bounded_eventually
  filter_upwards [(criticalStripZerosUpTo 1).finite_toSet.compl_mem_cofinite] with z hz
  have him : 1 < |(z:ℂ).im| := lt_of_not_ge (fun h => hz (mem_criticalStripZerosUpTo.mpr h))
  have hsq : 1 ≤ (z:ℂ).im^2 := by nlinarith [sq_abs (z:ℂ).im, sq_nonneg (|(z:ℂ).im|-1)]
  rw [Real.norm_of_nonneg (by positivity), mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) (zeroMultiplicity z))]

/-- The inclusive reciprocal-square tail in both half planes is twice the positive tail. -/
theorem tsum_zeroMultiplicity_div_im_sq_tail_eq_twice {T : ℝ} (hT : 0 < T) :
    (∑' z : CriticalStripZeros, if T ≤ |(z:ℂ).im| then (zeroMultiplicity z : ℝ)/(z:ℂ).im^2 else 0) =
      2 * ∑' z : CriticalStripZeros, if T ≤ (z:ℂ).im then (zeroMultiplicity z : ℝ)/(z:ℂ).im^2 else 0 := by
  let f (z : CriticalStripZeros) := if T ≤ |(z:ℂ).im| then (zeroMultiplicity z : ℝ)/(z:ℂ).im^2 else 0
  have he (z : CriticalStripZeros) : f (zetaZeroConj z) = f z := by
    simp only [f, multiplicity_conj_zero]
    change (if T ≤ |(conj (z:ℂ)).im| then _ / (conj (z:ℂ)).im^2 else _) = _
    rw [Complex.conj_im, abs_neg, even_two.neg_pow]
  have hp (z : CriticalStripZeros) : (if 0 < (z:ℂ).im then f z else 0) =
      (if T ≤ (z:ℂ).im then (zeroMultiplicity z : ℝ)/(z:ℂ).im^2 else 0) := by
    by_cases hz : 0 < (z:ℂ).im
    · simp [hz, f, abs_of_pos hz]
    · simp [hz, not_le.mpr ((not_lt.mp hz).trans_lt hT)]
  have hs : Summable fun z : CriticalStripZeros => if 0 < (z:ℂ).im then f z else 0 := by
    apply summable_zeroMultiplicity_div_im_sq.of_nonneg_of_le
    · intro z; rw [hp]; split_ifs <;> positivity
    · intro z; rw [hp]; split_ifs <;> first | exact le_rfl | positivity
  have h := tsum_zetaZeros_eq_twice_positive f he hs
  simpa only [tsum_congr hp, two_nsmul, ← two_mul] using h

/-- The symmetric reciprocal-square tail has a two-term expansion at every real
height T ≥ 2, even if zeros lie directly on its boundary. -/
theorem tsum_zeroMultiplicity_div_im_sq_two_term :
    ∃ C > 0, ∀ {T : ℝ}, 2 ≤ T →
      |(∑' z : CriticalStripZeros, if T ≤ |(z:ℂ).im| then (zeroMultiplicity z : ℝ)/(z:ℂ).im^2 else 0) -
        (Real.log (T/(2*Real.pi))+1)/(Real.pi*T)| ≤ C*Real.log T/T^2 := by
  obtain ⟨C,hC,H⟩ := tsum_positiveZero_div_im_sq_two_term
  refine ⟨2*C,by positivity,?_⟩
  intro T hT
  rw [tsum_zeroMultiplicity_div_im_sq_tail_eq_twice (by linarith : 0 < T),
    show (Real.log (T/(2*Real.pi))+1)/(Real.pi*T) = 2*((Real.log (T/(2*Real.pi))+1)/(2*Real.pi*T)) by ring,
    ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left (H hT) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- Any coefficient strictly above 1/π bounds the total multiplicity up to height T
after multiplication by T log T, for all sufficiently large T. -/
theorem eventually_symmetric_zero_count_le {c : ℝ} (hc : 1/Real.pi < c) :
    ∀ᶠ T : ℝ in atTop, (∑ z ∈ nontrivialZerosUpTo T, (zeroMultiplicity z : ℝ)) ≤ c*T*Real.log T := by
  obtain ⟨K,hK,H⟩ := riemannVonMangoldt_asymptotic
  have hd := sub_pos.mpr hc
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop ((2*K+2)/(c-1/Real.pi))] with T hT he hδ
  have hT₀ : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos _) he
  have hπ : 1 ≤ 2*Real.pi*Real.exp 1 := by
    have h' : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    exact one_le_mul_of_one_le_of_one_le h' (Real.one_le_exp (by norm_num))
  have hl := Real.log_le_log (div_pos hT₀ (zero_lt_one.trans_le hπ))
    (div_le_self hT₀.le hπ)
  have hm := mul_le_mul_of_nonneg_left hl (div_nonneg hT₀.le (by positivity : 0 ≤ 2*Real.pi))
  have hn := (abs_le.mp (H T hT)).2
  have hscale := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hδ) (zero_le_one.trans hL)
  rw [sum_nontrivialZerosUpTo_multiplicity_eq_twice]
  have hmain : 2*(T/(2*Real.pi)*Real.log T) = (1/Real.pi)*T*Real.log T := by ring
  nlinarith only [hm, hn, hscale, hmain, hL]

/-- The same coefficient 1/π controls the inclusive symmetric reciprocal-square
tail after scaling by log T / T. -/
theorem eventually_symmetric_zero_tail_le {c : ℝ} (hc : 1/Real.pi < c) :
    ∀ᶠ T : ℝ in atTop,
      (∑' z : CriticalStripZeros, if T ≤ |(z:ℂ).im| then (zeroMultiplicity z : ℝ)/(z:ℂ).im^2 else 0)
        ≤ c*(Real.log T/T) := by
  obtain ⟨K,hK,H⟩ := tsum_positiveZero_div_im_sq_main_term
  have hd := sub_pos.mpr hc
  filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (2*K/(c-1/Real.pi))]
    with T hT hL
  have hT₀ : 0 < T := by linarith
  have hn := (abs_le.mp (H hT)).2
  have hratio : (∑' z : CriticalStripZeros, if T ≤ (z:ℂ).im then (zeroMultiplicity z : ℝ)/(z:ℂ).im^2 else 0)
      ≤ Real.log T/(2*Real.pi*T)+K/T := by linarith only [hn]
  rw [tsum_zeroMultiplicity_div_im_sq_tail_eq_twice hT₀]
  apply (mul_le_mul_of_nonneg_left hratio (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [show 2*(Real.log T/(2*Real.pi*T)+K/T) = ((1/Real.pi)*Real.log T+2*K)/T by ring,
    ← mul_div_assoc, div_le_div_iff_of_pos_right hT₀]
  nlinarith only [(div_le_iff₀ hd).mp hL]

end AnalyticNumberTheory.PrimeDistribution
