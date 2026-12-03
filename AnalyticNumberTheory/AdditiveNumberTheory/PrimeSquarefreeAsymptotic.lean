import AnalyticNumberTheory.AdditiveNumberTheory.PrimeSquarefreeTruncation
import AnalyticNumberTheory.AdditiveNumberTheory.PrimeSquarefreeDensityTail
import AnalyticNumberTheory.AdditiveNumberTheory.SmallSquarePrimeClasses

/-! # Asymptotic formula for representations by a prime and a squarefree integer -/

noncomputable section
open Filter Finset Real Asymptotics
open scoped Topology ArithmeticFunction.Moebius
open AnalyticNumberTheory.DivisorProblems AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.AdditiveNumberTheory

/-- The representation count is π(m) times the varying singular series, with
error Oₖ(m/logᵏm) for every fixed natural k. -/
theorem primeSquarefreeCount_log_error (k : ℕ) :
    ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      |(primeSquarefreeCount m : ℝ)-primePi m*primeSquarefreeDensity m| ≤ C*m/(log m)^k := by
  obtain ⟨B,hB,HB⟩ := abs_small_primeSquarefree_classes k
  obtain ⟨J,hJ,HJ⟩ := abs_primeSquarefreeDensity_sub_partial
  refine ⟨4+B+2*J,by positivity,?_⟩
  have hcut := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1/2)).bound (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop 3,hcut] with m hm hcut
  let x : ℝ := m
  let Z := (log x)^k
  let D := ⌊Z⌋₊
  let E := x/Z
  let P := primePi m
  let S := ∑ d ∈ Icc 1 D, primeSquarefreeCoefficient m d
  let F := ∑ d ∈ Icc 1 D, (μ d : ℝ)*strictPrimeClassCount m (d^2)
  have hmr : 3 ≤ x := by dsimp only [x]; exact_mod_cast hm
  have hx₀ : 0 < x := by linarith
  have hL := (le_log_iff_exp_le hx₀).2 (exp_one_lt_three.le.trans hmr)
  have hZ : 1 ≤ Z := one_le_pow₀ hL
  have hZ₀ := zero_lt_one.trans_le hZ
  have hzr : Z ≤ sqrt x := by
    change ‖(log x)^(k : ℝ)‖ ≤ 1*‖x^(1/2 : ℝ)‖ at hcut
    simpa only [rpow_natCast,←sqrt_eq_rpow,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans hL) k),
      abs_of_nonneg (sqrt_nonneg _),one_mul] using hcut
  have hD : 1 ≤ D := (Nat.one_le_floor_iff Z).2 hZ
  have hDZ : (D : ℝ) ≤ Z := Nat.floor_le hZ₀.le
  have hDs : D ≤ m.sqrt := by simpa only [x,nat_floor_real_sqrt_eq_nat_sqrt] using Nat.floor_mono hzr
  have hse : sqrt x ≤ E := (le_div_iff₀ hZ₀).2
    ((mul_le_mul_of_nonneg_left hzr (sqrt_nonneg x)).trans_eq (mul_self_sqrt hx₀.le))
  have hde : (D : ℝ) ≤ E := (hDZ.trans hzr).trans hse
  have hme : x/(D : ℝ) ≤ 2*E := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (inv_floor_le_two_div hZ) hx₀.le).trans_eq (by dsimp only [E]; ring)
  have hπ₀ : 0 ≤ P := Nat.cast_nonneg _
  have hπ : P ≤ x := by
    change primePi m ≤ (m : ℝ)
    rw [primePi_eq_card_primesLE,Nat.floor_natCast,Nat.primesLE_eq_filter_Icc_one]
    exact_mod_cast (card_le_card (filter_subset Nat.Prime (Icc 1 m))).trans_eq
      (by simp only [Nat.card_Icc,Nat.add_sub_cancel_right])
  have hdensity : |P*S-P*primeSquarefreeDensity m| ≤ (2*J)*E := by
    rw [←mul_sub,abs_mul,abs_of_nonneg hπ₀,abs_sub_comm]
    apply (mul_le_mul hπ (HJ m hD) (abs_nonneg _) hx₀.le).trans
    rw [show x*(J/(D : ℝ))=J*(x/D) by ring]
    exact (mul_le_mul_of_nonneg_left hme hJ.le).trans_eq (by ring)
  have h₁ := abs_primeSquarefreeCount_sub_truncated hD hDs
  change |(primeSquarefreeCount m : ℝ)-F| ≤ x/D+m.sqrt at h₁
  have h₂ := HB hm hDZ
  change |F-P*S| ≤ B*x/Z+D at h₂
  rw [mul_div_assoc] at h₂ ⊢
  change |F-P*S| ≤ B*E+D at h₂
  change |(primeSquarefreeCount m : ℝ)-P*primeSquarefreeDensity m| ≤ (4+B+2*J)*E
  have ha := abs_sub_le (primeSquarefreeCount m : ℝ) F (P*primeSquarefreeDensity m)
  have hb := abs_sub_le F (P*S) (P*primeSquarefreeDensity m)
  have hn : (m.sqrt : ℝ) ≤ E := nat_sqrt_le_real_sqrt.trans hse
  linarith only [ha,hb,h₁,h₂,hdensity,hn,hme,hde]

/-- The number of representations by a prime and a positive squarefree
summand is asymptotic to (m/log m) times the prime product, along all
integers, including sequences with varying prime factors. -/
theorem primeSquarefreeCount_asymptotic :
    (fun m : ℕ => (primeSquarefreeCount m : ℝ)) ~[atTop]
      fun m : ℕ => ((m : ℝ)/log m)*∏' p : Nat.Primes, primeSquarefreeFactor m p := by
  simp_rw [(hasProd_primeSquarefreeDensity _).tprod_eq]
  obtain ⟨K,hK,HK⟩ := primeSquarefreeCount_log_error 2
  let A := reciprocalTotientMass
  have hA : 0 < A := zero_lt_one.trans_le one_le_reciprocalTotientMass
  let r (m : ℕ) := (primeSquarefreeCount m : ℝ)/(((m : ℝ)/log m)*primeSquarefreeDensity m)
  let p (m : ℕ) := primePi m*log m/m
  have hlog : Tendsto (fun m : ℕ => log m) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun m => r m-p m) atTop (𝓝 0) := by
    have hh : Tendsto (fun m : ℕ => K*A^2/log m) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
    apply squeeze_zero_norm' _ hh
    filter_upwards [HK,eventually_ge_atTop 3] with m hm hm₃
    let x : ℝ := m
    let L := log x
    let δ := primeSquarefreeDensity m
    have hx : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hm₃
    have hx₀ : 0 < x := by linarith
    have hL : 0 < L := log_pos (by linarith)
    have hmδ : (A^2)⁻¹ ≤ δ := inv_sq_mass_le_primeSquarefreeDensity m
    have hδ := (inv_pos.mpr (sq_pos_of_pos hA)).trans_le hmδ
    have hinv : δ⁻¹ ≤ A^2 := (inv_anti₀ (inv_pos.mpr (sq_pos_of_pos hA)) hmδ).trans_eq (inv_inv _)
    have he : r m-p m = ((primeSquarefreeCount m : ℝ)-primePi m*δ)*((L/x)*δ⁻¹) := by
      change _/(x/L*δ)-primePi m*L/x = _
      field_simp
    rw [Real.norm_eq_abs,he,abs_mul,abs_of_nonneg (mul_nonneg (div_nonneg hL.le hx₀.le) (inv_nonneg.mpr hδ.le))]
    apply (mul_le_mul hm (mul_le_mul_of_nonneg_left hinv (div_nonneg hL.le hx₀.le))
      (mul_nonneg (div_nonneg hL.le hx₀.le) (inv_nonneg.mpr hδ.le)) (by positivity)).trans_eq
    change K*x/L^2*(L/x*A^2) = K*A^2/L
    field_simp
  have hp : Tendsto p atTop (𝓝 1) := tendsto_primePi_mul_log_div_atTop.comp tendsto_natCast_atTop_atTop
  apply Asymptotics.isEquivalent_of_tendsto_one
  change Tendsto r atTop (𝓝 1)
  simpa only [Pi.add_apply,sub_add_cancel,zero_add] using hzero.add hp

end AnalyticNumberTheory.AdditiveNumberTheory
