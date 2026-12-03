import AnalyticNumberTheory.PrimeDistribution.ConductorTailPolynomialEnergy
import AnalyticNumberTheory.ExponentialSums.PrimeContourDecomposition
import AnalyticNumberTheory.ExponentialSums.PrimeContourPolynomialMeans
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # The large-conductor mean on the right-hand prime contour -/

noncomputable section
open Finset Complex Real
open scoped Classical ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletLFunctions AnalyticNumberTheory.ExponentialSums
open AnalyticNumberTheory.DivisorProblems
namespace AnalyticNumberTheory.PrimeDistribution

/-- With balanced cutoffs, Cauchy–Schwarz combines the harmonic energies
of the divisor and von Mangoldt coefficients into three logarithms. -/
theorem conductor_prime_tail_mean {Q R A X k : ℕ} (hQ : 1 ≤ Q) (hA : 1 ≤ A) (hX : 1 ≤ X)
    (hk : X ≤ 2^k) {s : ℂ} (hs : s.re=1) :
    conductorBlockMean Q R (fun p => ‖primeContourTailPart p.2 A A X s‖) ≤
      4*(k : ℝ)*(2*(R : ℝ)/A+1/(Q : ℝ))*(1+Real.log X)^3 := by
  let a (n : ℕ) := (vaughanTypeIICoeff A n : ℂ)
  let b (n : ℕ) := (Λ n : ℂ)
  let Y := X/A
  let E := (k : ℝ)*(2*(R : ℝ)/A+1/(Q : ℝ))
  let L := 1+Real.log X
  let F (p : (q : ℕ) × DirichletCharacter ℂ q) := ‖intervalCharacterPolynomial p.2 a A Y s‖
  let G (p : (q : ℕ) × DirichletCharacter ℂ q) := ‖intervalCharacterPolynomial p.2 b A X s‖
  have he : 0 ≤ E := by dsimp only [E]; positivity
  have hl : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have hl₀ := zero_le_one.trans hl
  have sub (Z : ℕ) (hZ : Z ≤ X) : Ioc A Z ⊆ Icc 1 X := fun n hn =>
    mem_Icc.mpr ⟨(Nat.zero_le A).trans_lt (mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hZ⟩
  have Hf : conductorBlockMean Q R (fun p => (F p)^2) ≤ E*L^4 := by
    apply (conductor_tail_polynomial_second a hQ hA ((Nat.div_le_self X A).trans hk) hs).trans
    apply mul_le_mul_of_nonneg_left _ he
    calc _ ≤ ∑ n ∈ Ioc A Y, (n.divisors.card : ℝ)^2/n := by
           apply sum_le_sum
           intro n _
           apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
           dsimp only [a]; rw [Complex.norm_real,Real.norm_eq_abs]
           exact pow_le_pow_left₀ (abs_nonneg _) (abs_vaughanTypeIICoeff_le_divisors A n) 2
         _ ≤ ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ)^2/n :=
           sum_le_sum_of_subset_of_nonneg (sub Y (Nat.div_le_self X A)) fun _ _ _ => by positivity
         _ ≤ _ := sum_card_divisors_pow_div_le 2 X
  have Hg : conductorBlockMean Q R (fun p => (G p)^2) ≤ E*(16*L^2) := by
    apply (conductor_tail_polynomial_second b hQ hA hk hs).trans
    apply mul_le_mul_of_nonneg_left _ he
    apply (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => ‖b n‖^2/n) (sub X le_rfl)
      fun _ _ _ => by positivity).trans
    apply (vonMangoldt_harmonic_energy hX).trans
    have hfour := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<4)
    calc _ ≤ L*(16*L) := mul_le_mul (by dsimp [L]; linarith) (by dsimp [L] at *; linarith only [hl,hfour])
           (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]) hl₀
         _ = _ := by ring
  change conductorBlockMean Q R (fun p => ‖intervalCharacterPolynomial p.2 a A Y s *
    intervalCharacterPolynomial p.2 b A X s‖) ≤ _
  simp_rw [norm_mul]
  apply (conductorBlockMean_mul_le Q R F G).trans
  apply (mul_le_mul (Real.sqrt_le_sqrt Hf) (Real.sqrt_le_sqrt Hg) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
  rw [← Real.sqrt_mul (by positivity : 0 ≤ E*L^4)]
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  dsimp only [L,E]; apply le_of_eq; ring

/-- For Q < q ≤ R ≤ 2Q and A = QD with 1 ≤ D ≤ Q the entire long
bilinear numerator costs at most 40 (1+log X)^4 / D at each height. -/
theorem conductor_prime_tail_dyadic {Q R D X : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q)
    (hR : R ≤ 2*Q) (hX : 1 ≤ X) {s : ℂ} (hs : s.re=1) :
    conductorBlockMean Q R (fun p => ‖primeContourTailPart p.2 (Q*D) (Q*D) X s‖) ≤
      40*(1+Real.log X)^4/D := by
  let k := Nat.log 2 X + 1
  let L := 1+Real.log X
  have hQ := hD.trans hDQ
  have hD₀ : (0 : ℝ)<D := Nat.cast_pos.mpr hD
  have hQ₀ : (0 : ℝ)<Q := Nat.cast_pos.mpr hQ
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hk : (k : ℝ) ≤ 2*L := by
    have h := Real.natLog_le_logb X 2
    rw [Real.logb, Nat.cast_ofNat] at h
    have h₂ : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hb := (le_div_iff₀ (Real.log_pos one_lt_two)).mp h
    dsimp [k,L]
    push_cast
    nlinarith only [hb,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X))]
  have hcost : 2*(R : ℝ)/((Q*D : ℕ) : ℝ)+1/(Q : ℝ) ≤ 5/(D : ℝ) := by
    rw [Nat.cast_mul]
    have hu : (R : ℝ) ≤ 2*(Q : ℝ) := by exact_mod_cast hR
    have hfour : 2*(R : ℝ)/(Q*D) ≤ 4/D := by
      apply (div_le_div_iff₀ (by positivity) hD₀).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hu hD₀.le]
    have hone := one_div_le_one_div_of_le hD₀ (Nat.cast_le.mpr hDQ)
    linarith only [hfour,hone,show (4:ℝ)/D+1/D=5/D by ring]
  apply (conductor_prime_tail_mean hQ (Nat.mul_pos hQ hD) hX
    (Nat.lt_pow_succ_log_self (by decide : 1<2) X).le hs).trans
  change 4*(k : ℝ)*(2*(R : ℝ)/((Q*D : ℕ) : ℝ)+1/(Q : ℝ))*L^3 ≤ _
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 4))
    hcost (by positivity) (by positivity)) (pow_nonneg hL 3)).trans_eq (by dsimp only [L];ring)

end AnalyticNumberTheory.PrimeDistribution
