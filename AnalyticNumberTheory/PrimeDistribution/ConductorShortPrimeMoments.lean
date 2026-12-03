import AnalyticNumberTheory.PrimeDistribution.ConductorPolynomialMeans
import AnalyticNumberTheory.PrimeDistribution.ConductorBlockMeans
import AnalyticNumberTheory.DirichletLFunctions.IntervalPerronProducts

/-! # Balanced short-polynomial moments for the prime contour -/

noncomputable section
open Complex Finset Real
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.DirichletLFunctions AnalyticNumberTheory.DirichletSeries
namespace AnalyticNumberTheory.PrimeDistribution

/-- The reciprocal-totient mass of a primitive dyadic conductor interval
is at most Q because each complete character group has cardinality φ(q). -/
theorem conductorBlockMean_one_le {Q R : ℕ} (hR : R ≤ 2*Q) :
    conductorBlockMean Q R (fun _ => 1) ≤ Q := by
  rw [conductorBlockMean_eq_sum]
  apply (sum_le_sum (g:=fun _ : ℕ => (1 : ℝ)) (fun q hq => ?_)).trans
  · simp only [sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one]
    exact_mod_cast (show R-Q ≤ Q by omega)
  · have hq₀ := (Nat.zero_le Q).trans_lt (mem_Ioc.mp hq).1
    haveI : NeZero q := ⟨hq₀.ne'⟩
    let S := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive)
    have hcard : (S.card : ℝ) ≤ q.totient := Nat.cast_le.mpr ((card_le_univ _).trans_eq (card_dirichletCharacter_eq_totient (q:=q)))
    have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq₀)
    change (q.totient : ℝ)⁻¹*(∑ _ ∈ S, (1 : ℝ)) ≤ 1
    simpa only [sum_const,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hφ.ne'] using
      mul_le_mul_of_nonneg_left hcard (inv_nonneg.mpr hφ.le)

/-- The conductor average is additive in its integrand. -/
theorem conductorBlockMean_add (Q R : ℕ) (f g : ((q : ℕ) × DirichletCharacter ℂ q) → ℝ) :
    conductorBlockMean Q R (fun p => f p+g p) = conductorBlockMean Q R f+conductorBlockMean Q R g := by
  simp only [conductorBlockMean,mul_add,sum_add_distrib]

/-- For A = QD with D ≤ Q ≤ X, the squared prime polynomial and the
second and fourth Möbius moments are bounded uniformly at every height.
Only the fourth moment incurs a factor D². -/
theorem conductor_short_prime_moments {Q R D X : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q)
    (hQX : Q ≤ X) (hR : R ≤ 2*Q) (t : ℝ) :
    let A := Q*D
    let L := 1+Real.log X
    let z := (1/2 : ℂ)+t*I
    let P := fun p : (q : ℕ) × DirichletCharacter ℂ q => ‖intervalCharacterPolynomial p.2 (fun n => (Λ n : ℂ)) 0 A z‖
    let M := fun p : (q : ℕ) × DirichletCharacter ℂ q => ‖intervalCharacterPolynomial p.2 (fun n => (μ n : ℂ)) 0 A z‖
    conductorBlockMean Q R (fun p => (P p)^2) ≤ 130*Q*L^2 ∧
    conductorBlockMean Q R (fun p => (M p)^2) ≤ 10*Q*L^2 ∧
    conductorBlockMean Q R (fun p => (M p)^4) ≤ 1280*Q*(D : ℝ)^2*L^4 := by
  intro A L z P M
  have hQ := hD.trans hDQ
  have hA : 1 ≤ A := Nat.mul_pos hQ hD
  have hQ₀ : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hD₁ := (Nat.one_le_cast.mpr hD : (1 : ℝ) ≤ D)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have hL₀ := zero_le_one.trans hL
  have hp : 0 < (A : ℝ) := Nat.cast_pos.mpr hA
  have hlog : Real.log (A : ℝ) ≤ 2*Real.log X := by
    dsimp only [A];rw [Nat.cast_mul,Real.log_mul hQ₀.ne' (Nat.cast_pos.mpr hD).ne']
    linarith only [Real.log_le_log hQ₀ (Nat.cast_le.mpr hQX),Real.log_le_log
      (Nat.cast_pos.mpr hD : (0 : ℝ)< D) (Nat.cast_le.mpr (hDQ.trans hQX))]
  have hr := (show (R : ℝ) ≤ 2*(Q : ℝ) by exact_mod_cast hR)
  have hcost : 2*(R : ℝ)+(A : ℝ)/Q ≤ 5*Q := by
    rw [show (A : ℝ)/Q=(D : ℝ) by dsimp only [A];push_cast;field_simp]
    linarith only [hr,(Nat.cast_le.mpr hDQ : (D : ℝ) ≤ Q)]
  have hf : 2*(R : ℝ)+(A : ℝ)^2/Q ≤ 5*Q*(D : ℝ)^2 := by
    rw [show (A : ℝ)^2/Q=(Q : ℝ)*(D : ℝ)^2 by dsimp only [A];push_cast;field_simp]
    have hd2 : (1 : ℝ) ≤ (D : ℝ)^2 := one_le_pow₀ hD₁
    nlinarith only [hr,mul_le_mul_of_nonneg_left hd2 hQ₀.le]
  have bounded (n : ℕ) (_ : n ∈ Icc 1 A) : ‖(μ n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
  have H₁ := mangoldt_conductor_polynomial_second (R:=R) hA hQ t
  have H₂ := bounded_conductor_polynomial_second (fun n => (μ n : ℂ)) (R:=R) hQ bounded t
  have H₄ := bounded_conductor_polynomial_fourth (fun n => (μ n : ℂ)) (R:=R) hA hQ bounded t
  simp only [conductorBlockMean_eq_sum,P,M,z,intervalCharacterPolynomial_zero]
  refine ⟨H₁.trans ?_,H₂.trans ?_,H₄.trans ?_⟩
  · have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<4)
    have hlog': Real.log A ≤ 2*L := by dsimp only [L]; linarith only [hlog]
    have hsum : Real.log A+Real.log 4+8 ≤ 13*L := by linarith only [h4,hL,hlog']
    apply (mul_le_mul hcost (mul_le_mul hlog' hsum (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ)≤4)]) (by positivity))
      (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ)≤4)]) (by positivity)).trans_eq
    ring
  · have hl : 1+Real.log A ≤ 2*L^2 := by
      have hx : 1+Real.log A ≤ 2*L := by dsimp only [L];linarith only [hlog]
      nlinarith only [hx,mul_le_mul_of_nonneg_left hL hL₀]
    exact (mul_le_mul hcost hl (by positivity) (by positivity)).trans_eq (by ring)
  · have hl : 1+Real.log ((A^2 : ℕ) : ℝ) ≤ 4*L := by
      rw [Nat.cast_pow,Real.log_pow];dsimp only [L];push_cast;linarith only [hlog]
    apply (mul_le_mul hf (pow_le_pow_left₀ (by positivity) hl 4) (by positivity) (by positivity)).trans_eq
    ring

end AnalyticNumberTheory.PrimeDistribution
