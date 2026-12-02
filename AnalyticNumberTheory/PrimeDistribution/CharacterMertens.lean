import AnalyticNumberTheory.PrimeDistribution.MertensProgressions

/-! # Mertens sums of a nonprincipal Dirichlet character over the primes

A nonprincipal character cancels the common growth of prime sums in reduced
residue classes. Its reciprocal prime sum therefore converges, in increasing
prime order, to a finite linear combination of progression Mertens constants.
-/

noncomputable section

open Filter Finset Asymptotics
open scoped Topology

namespace AnalyticNumberTheory.PrimeDistribution

/-- A real-weighted character sum over primes up to a real cutoff. -/
def weightedPrimeCharacterSum {q : ℕ} (χ : DirichletCharacter ℂ q) (W : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, χ p * (W p : ℂ)

/-- Partition a weighted sum over the primes into residue classes. -/
theorem weightedPrimeCharacterSum_eq_sum_classes {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℕ → ℝ) (x : ℝ) :
    weightedPrimeCharacterSum χ W x = ∑ a : ZMod q, χ a * (primeClassSum W x q a.val : ℂ) := by
  classical
  symm
  simp only [weightedPrimeCharacterSum, primeClassSum, Nat.primesLE_eq_filter_Icc_one,
    sum_filter, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have he (a : ZMod q) : p ≡ a.val [MOD q] ↔ (p : ZMod q) = a := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  by_cases hp : p.Prime
  · simp only [hp, true_and, he, ite_true, apply_ite Complex.ofReal, Complex.ofReal_zero]
    simp [mul_ite]
  · simp [hp]

/-- A common main term disappears on taking a nonprincipal character sum. -/
theorem weightedPrimeCharacterSum_sub_isBigO {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (W : ℕ → ℝ) (M E : ℝ → ℝ) (C : ZMod q → ℝ)
    (h : ∀ a : ZMod q, IsUnit a →
      (fun x => primeClassSum W x q a.val - (M x + C a)) =O[atTop] E) :
    (fun x => weightedPrimeCharacterSum χ W x - ∑ a : ZMod q, χ a * (C a : ℂ)) =O[atTop] E := by
  let F (a : ZMod q) (x : ℝ) := χ a * ((primeClassSum W x q a.val - (M x + C a) : ℝ) : ℂ)
  have hF (a : ZMod q) (_ : a ∈ (univ : Finset (ZMod q))) : F a =O[atTop] E := by
    by_cases hu : IsUnit a
    · have hc : (fun x => ((primeClassSum W x q a.val - (M x + C a) : ℝ) : ℂ)) =O[atTop] E := by
        apply IsBigO.of_norm_left
        simpa only [Complex.norm_real] using (h a hu).norm_left
      exact hc.const_mul_left (χ a)
    · simpa [F, MulChar.map_nonunit χ hu] using (isBigO_zero E atTop (E' := ℂ))
  apply (IsBigO.sum (s := univ) hF).congr_left
  intro x
  simp only [Finset.sum_apply]
  simp only [F, Complex.ofReal_sub, Complex.ofReal_add, mul_sub, mul_add,
    sum_sub_distrib, sum_add_distrib, ← sum_mul, χ.sum_eq_zero_of_ne_one hχ, zero_mul, zero_add,
    weightedPrimeCharacterSum_eq_sum_classes]

/-- The logarithmically weighted reciprocal prime sums of a nonprincipal character are bounded. -/
theorem weightedPrimeCharacterSum_log_div_isBigO_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    weightedPrimeCharacterSum χ (fun n => Real.log n / n) =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  have h := weightedPrimeCharacterSum_sub_isBigO hχ (fun n => Real.log n / n)
    (fun x => Real.log x / q.totient) (fun _ => 1) (fun _ => 0) (fun a ha => by
      simpa only [add_zero] using mertens_first_progression
        ((ZMod.isUnit_iff_coprime a.val q).mp (by simpa using ha)))
  simpa using h

/-- The character-weighted mean of the Mertens constants of individual progressions. -/
def characterPrimeMertensConstant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a : ZMod q, χ a * (progressionMertensConstant q a.val : ℂ)

/-- The reciprocal prime sum for a nonprincipal character has an error of order 1/log x. -/
theorem weightedPrimeCharacterSum_inv_sub_isBigO {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) :
    (fun x => weightedPrimeCharacterSum χ (fun n => (n : ℝ)⁻¹) x - characterPrimeMertensConstant χ)
      =O[atTop] (fun x : ℝ => (Real.log x)⁻¹) :=
  weightedPrimeCharacterSum_sub_isBigO hχ _ (fun x => Real.log (Real.log x) / q.totient) _ _
    (fun a ha => mertens_second_progression ((ZMod.isUnit_iff_coprime a.val q).mp (by simpa using ha)))

/-- Convergence in increasing prime order of the reciprocal prime sum of any nonprincipal character. -/
theorem tendsto_weightedPrimeCharacterSum_inv {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) :
    Tendsto (weightedPrimeCharacterSum χ (fun n => (n : ℝ)⁻¹)) atTop (𝓝 (characterPrimeMertensConstant χ)) := by
  have h := ((weightedPrimeCharacterSum_inv_sub_isBigO hχ).trans_tendsto
    Real.tendsto_log_atTop.inv_tendsto_atTop).add_const (characterPrimeMertensConstant χ)
  simpa only [sub_add_cancel, zero_add] using h

end AnalyticNumberTheory.PrimeDistribution
