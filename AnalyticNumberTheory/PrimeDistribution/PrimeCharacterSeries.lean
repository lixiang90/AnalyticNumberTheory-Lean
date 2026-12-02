import AnalyticNumberTheory.PrimeDistribution.CharacterMertens
import AnalyticNumberTheory.DirichletSeries.BoundarySectors

/-! # Dirichlet series of a character restricted to primes

The ordinary and logarithmically weighted prime series of a nonprincipal
character converge on the line of real part one. Their partial sums converge
uniformly on the closed real ray starting at one.
-/

noncomputable section

open Filter Finset Asymptotics
open AnalyticNumberTheory.DirichletSeries AnalyticNumberTheory.DivisorProblems
open scoped Topology

namespace AnalyticNumberTheory.PrimeDistribution

/-- Coefficients of a real-weighted character supported on the primes. -/
def primeCharacterCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℕ → ℝ) (n : ℕ) : ℂ :=
  if n.Prime then χ n * (W n : ℂ) else 0

/-- Dirichlet polynomials of prime-supported coefficients are prime sums at complex exponents. -/
theorem dirichletPartialSum_primeCharacterCoeff {q : ℕ} (χ : DirichletCharacter ℂ q)
    (W : ℕ → ℝ) (s : ℂ) (N : ℕ) :
    dirichletPartialSum (primeCharacterCoeff χ W) s N =
      ∑ p ∈ Nat.primesLE N, χ p * (W p : ℂ) * (p : ℂ)^(-s) := by
  rw [dirichletPartialSum, Nat.primesLE_eq_filter_Icc_one, sum_filter]
  apply sum_congr rfl
  intro n hn
  have hn₀ : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
  by_cases hp : n.Prime <;>
    simp [LSeries.term_of_ne_zero hn₀, primeCharacterCoeff, hp, Complex.cpow_neg, div_eq_mul_inv]

/-- A logarithmic saving in all reduced classes gives convergence of a prime character series on Re(s)=1. -/
theorem dirichletConvergesAt_primeCharacterCoeff_of_centered {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (W : ℕ → ℝ)
    (h : ∀ a : ℕ, a.Coprime q → partialSum (centeredPrimeCoeff W q a) =O[atTop]
      (fun x : ℝ => x / Real.log x ^ 2)) {s : ℂ} (hs : s.re = 1) :
    DirichletConvergesAt (primeCharacterCoeff χ W) s := by
  have H := weightedPrimeCharacterSum_sub_isBigO hχ W
    (fun x => primeClassSum W x 1 0 / q.totient) (fun x => x / Real.log x ^ 2)
    (fun _ => 0) (fun a ha => by
      simpa only [add_zero, funext (fun x => partialSum_centeredPrimeCoeff W x q a.val)] using
        h a.val ((ZMod.isUnit_iff_coprime a.val q).mp (by simpa using ha)))
  simp only [Complex.ofReal_zero, mul_zero, sum_const_zero, sub_zero] at H
  obtain ⟨C,hC,hbound⟩ := isBigO_iff'.mp H
  apply dirichletConvergesAt_of_coeffPartialSum_log_sq hC _ hs
  filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with x hx hx₀
  have he : coeffPartialSum (primeCharacterCoeff χ W) ⌊x⌋₊ = weightedPrimeCharacterSum χ W x := by
    simp only [coeffPartialSum, primeCharacterCoeff, weightedPrimeCharacterSum,
      Nat.primesLE_eq_filter_Icc_one, sum_filter]
  simpa only [he, Real.norm_of_nonneg (div_nonneg hx₀ (sq_nonneg _)), mul_div_assoc] using hx

/-- The ordinary prime series of a nonprincipal character converges at every point of Re(s)=1. -/
theorem dirichletConvergesAt_primeCharacterCoeff {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s.re = 1) : DirichletConvergesAt (primeCharacterCoeff χ (fun _ => 1)) s :=
  dirichletConvergesAt_primeCharacterCoeff_of_centered hχ _ (fun _ ha => centeredPrimeCoeff_count_isBigO ha) hs

/-- Inserting a factor log p also preserves convergence on the boundary line. -/
theorem dirichletConvergesAt_primeCharacterCoeff_log {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : s.re = 1) :
    DirichletConvergesAt (primeCharacterCoeff χ (fun n => Real.log n)) s :=
  dirichletConvergesAt_primeCharacterCoeff_of_centered hχ _ (fun _ ha => centeredPrimeCoeff_log_isBigO ha) hs

/-- At one the ordinary value of the prime Dirichlet series is the character's Mertens constant. -/
theorem dirichletSum_primeCharacterCoeff_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    dirichletSum (primeCharacterCoeff χ (fun _ => 1)) 1 = characterPrimeMertensConstant χ := by
  apply tendsto_nhds_unique (dirichletConvergesAt_primeCharacterCoeff hχ (s := 1) rfl).tendsto
  have H := (tendsto_weightedPrimeCharacterSum_inv hχ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply H.congr
  intro N
  simp only [Function.comp_def, weightedPrimeCharacterSum, Nat.floor_natCast, dirichletPartialSum_primeCharacterCoeff,
    Complex.ofReal_one, mul_one, Complex.cpow_neg_one, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Uniform convergence of the prime character sum on the entire real ray σ ≥ 1. -/
theorem tendstoUniformlyOn_primeCharacterSum_realRay {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) :
    TendstoUniformlyOn (fun (N : ℕ) (σ : ℝ) => ∑ p ∈ Nat.primesLE N, χ p * (p : ℂ)^(-(σ : ℂ)))
      (fun σ : ℝ => dirichletSum (primeCharacterCoeff χ (fun _ => 1)) (σ : ℂ)) atTop (Set.Ici 1) := by
  simpa only [dirichletPartialSum_primeCharacterCoeff, Complex.ofReal_one, mul_one] using
    (dirichletConvergesAt_primeCharacterCoeff hχ (s := ((1 : ℝ) : ℂ)) rfl).tendstoUniformlyOn_dirichletPartialSum_realRay

/-- One constant bounds all logarithmically weighted prime sums for all cutoffs and all real σ ≥ 1. -/
theorem exists_bound_primeCharacterSum_log_realRay {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∃ B > (0 : ℝ), ∀ (σ : ℝ), 1 ≤ σ → ∀ N : ℕ,
      ‖∑ p ∈ Nat.primesLE N, χ p * (Real.log p : ℂ) * (p : ℂ)^(-(σ : ℂ))‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := (dirichletConvergesAt_primeCharacterCoeff_log hχ (s := ((1 : ℝ) : ℂ)) rfl).exists_bound
  refine ⟨B,hB,fun σ hσ N => ?_⟩
  simpa only [dirichletPartialSum_primeCharacterCoeff] using
    norm_dirichletPartialSum_le_on_realRay _ hσ h N

end AnalyticNumberTheory.PrimeDistribution
