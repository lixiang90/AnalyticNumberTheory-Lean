import AnalyticNumberTheory.ExponentialSums.FactoredPrimeContour
import AnalyticNumberTheory.PrimeDistribution.ConductorSharpLFunctionMoments
import AnalyticNumberTheory.PrimeDistribution.ConductorShortPrimeMoments

/-! # Normalizing the critical prime numerator by its separate moments -/

noncomputable section
open Finset Complex Real
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.ExponentialSums AnalyticNumberTheory.DirichletLFunctions
namespace AnalyticNumberTheory.PrimeDistribution

/-- The critical prime numerator on the dependent family of all conductors.
The factorization uses the same two short polynomials as the arithmetic contour. -/
def familyPrimeRegular (p : (q : ℕ) × DirichletCharacter ℂ q) (A : ℕ) (s : ℂ) : ℂ :=
  let P := intervalCharacterPolynomial p.2 (fun n => (Λ n : ℂ)) 0 A s
  let M := intervalCharacterPolynomial p.2 (fun n => (μ n : ℂ)) 0 A s
  P+M*(-deriv (familyLFunction p) s)-M*P*familyLFunction p s

/-- At every positive level the dependent numerator is the regular part
of the exact two-line inversion formula. -/
theorem familyPrimeRegular_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (A : ℕ) :
    familyPrimeRegular ⟨q,χ⟩ A = primeContourRegularPart χ A A := by
  funext s
  rw [primeContourRegularPart_eq_factored]
  simp only [familyPrimeRegular,familyLFunction_eq_of_neZero]

private theorem normalized_products {P M V B S L : ℝ} (hp : 0 ≤ P) (hm : 0 ≤ M)
    (hv : 0 ≤ V) (hb : 0 ≤ B) (hS : 1 ≤ S) (hL : 1 ≤ L) :
    P+M*B+M*P*V ≤ S*L^3*(2+2*(P^2/L^2)+M^2/L^2+M^4/(S*L)^4+V^4/L^4+B^4/L^8) := by
  have hs := zero_lt_one.trans_le hS
  have hl := zero_lt_one.trans_le hL
  have first : P/L ≤ 1+(P/L)^2 := by nlinarith only [sq_nonneg (P/L-1),sq_nonneg (P/L)]
  have pair (m b : ℝ) : m*b ≤ m^2+1+b^4 := by
    nlinarith only [sq_nonneg (m-b),sq_nonneg (b^2-1),sq_nonneg m,sq_nonneg (b^2)]
  have triple (p m v : ℝ) : m*p*v ≤ p^2+m^4+v^4 := by
    nlinarith only [sq_nonneg (p-m*v),sq_nonneg (m^2-v^2),sq_nonneg p,sq_nonneg (m^2),sq_nonneg (v^2)]
  have hsl : L ≤ S*L^3 := by
    calc L ≤ L^3 := by simpa using pow_le_pow_right₀ hL (by decide : 1≤3)
         _ ≤ _ := le_mul_of_one_le_left (pow_nonneg hl.le _) hS
  have h₁ : P ≤ S*L^3*(1+(P/L)^2) := by
    calc P = L*(P/L) := by field_simp
         _ ≤ _ := mul_le_mul hsl first (div_nonneg hp hl.le) (by positivity)
  have h₂ : M*B ≤ S*L^3*((M/L)^2+1+(B/L^2)^4) := by
    calc M*B = L^3*((M/L)*(B/L^2)) := by field_simp
         _ ≤ _ := mul_le_mul (le_mul_of_one_le_left (pow_nonneg hl.le _) hS) (pair _ _)
           (by positivity) (by positivity)
  have h₃ : M*P*V ≤ S*L^3*((P/L)^2+(M/(S*L))^4+(V/L)^4) := by
    calc M*P*V = S*L^3*((M/(S*L))*(P/L)*(V/L)) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (triple _ _ _) (by positivity)
  apply (add_le_add (add_le_add h₁ h₂) h₃).trans_eq
  simp only [div_pow,←pow_mul]; ring

private theorem mean_div (Q R : ℕ) (f : ((q : ℕ) × DirichletCharacter ℂ q) → ℝ) (c : ℝ) :
    conductorBlockMean Q R (fun p => f p/c) = conductorBlockMean Q R f/c := by
  simp only [conductorBlockMean,←mul_div_assoc,sum_div]

/-- On a dyadic conductor interval the critical numerator reduces to two
fourth moments. The polynomial terms cost O(Q) after normalizing by the
four logarithms and the square root of the Vaughan parameter. -/
theorem conductor_regular_numerator_le {Q R D X : ℕ} (hD : 1 ≤ D) (hDQ : D ≤ Q)
    (hQX : Q ≤ X) (hR : R ≤ 2*Q) (t : ℝ) :
    let L := 1+Real.log X
    let z := (1/2 : ℂ)+t*I
    conductorBlockMean Q R (fun p => ‖familyPrimeRegular p (Q*D) z‖) ≤
      Real.sqrt D*L^3*(2000*Q+
        conductorBlockMean Q R (fun p => ‖familyLFunction p z‖^4)/L^4+
        conductorBlockMean Q R (fun p => ‖deriv (familyLFunction p) z‖^4)/L^8) := by
  intro L z
  let A := Q*D
  let P (p : (q : ℕ) × DirichletCharacter ℂ q) := intervalCharacterPolynomial p.2 (fun n => (Λ n : ℂ)) 0 A z
  let M (p : (q : ℕ) × DirichletCharacter ℂ q) := intervalCharacterPolynomial p.2 (fun n => (μ n : ℂ)) 0 A z
  let V (p : (q : ℕ) × DirichletCharacter ℂ q) := familyLFunction p z
  let B (p : (q : ℕ) × DirichletCharacter ℂ q) := deriv (familyLFunction p) z
  let S := Real.sqrt D
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have hS : 1 ≤ S := by dsimp only [S]; exact (Real.one_le_sqrt).mpr (Nat.one_le_cast.mpr hD)
  have hl := zero_lt_one.trans_le hL
  have hs := zero_lt_one.trans_le hS
  have hsup p : ‖familyPrimeRegular p A z‖ ≤ S*L^3*
      (2+2*(‖P p‖^2/L^2)+‖M p‖^2/L^2+‖M p‖^4/(S*L)^4+‖V p‖^4/L^4+‖B p‖^4/L^8) := by
    change ‖P p+M p*(-B p)-M p*P p*V p‖ ≤ _
    apply (norm_sub_le ..).trans
    apply (add_le_add (norm_add_le ..) (le_refl _)).trans
    simp only [norm_mul,norm_neg]
    exact normalized_products (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hS hL
  obtain ⟨hP,hM,hF⟩ := conductor_short_prime_moments hD hDQ hQX hR t
  have hP' : conductorBlockMean Q R (fun p => ‖P p‖^2)/L^2 ≤ 130*Q :=
    (div_le_iff₀ (pow_pos hl 2)).mpr hP
  have hM' : conductorBlockMean Q R (fun p => ‖M p‖^2)/L^2 ≤ 10*Q :=
    (div_le_iff₀ (pow_pos hl 2)).mpr hM
  have hS4 : S^4=(D : ℝ)^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg D)]
  have hF' : conductorBlockMean Q R (fun p => ‖M p‖^4)/(S*L)^4 ≤ 1280*Q := by
    apply (div_le_iff₀ (pow_pos (mul_pos hs hl) 4)).mpr
    rw [mul_pow,hS4];exact hF.trans_eq (by ring)
  have htwo : conductorBlockMean Q R (fun _ => 2) ≤ 2*Q := by
    have he := conductorBlockMean_const_mul Q R 2 (fun _ => 1)
    simp only [mul_one] at he
    rw [he]
    exact mul_le_mul_of_nonneg_left (conductorBlockMean_one_le hR) (by norm_num)
  apply (conductorBlockMean_mono (fun p _ => hsup p)).trans
  rw [conductorBlockMean_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [conductorBlockMean_add,conductorBlockMean_const_mul,mean_div]
  change _ ≤ 2000*Q+conductorBlockMean Q R (fun p => ‖V p‖^4)/L^4+
    conductorBlockMean Q R (fun p => ‖B p‖^4)/L^8
  linarith only [htwo,hP',hM',hF',Nat.cast_nonneg (α:=ℝ) Q]

end AnalyticNumberTheory.PrimeDistribution
