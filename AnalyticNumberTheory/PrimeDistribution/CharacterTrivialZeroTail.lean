import AnalyticNumberTheory.PrimeDistribution.CharacterTrivialZeroSeries

/-! # A uniform remainder after the strictly negative trivial zeros -/

noncomputable section

open Complex Finset
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

/-- The partial elementary correction approaches its limit from below. For x at least
two the error after N strictly negative trivial zeros is at most 2/x^N, for either parity. -/
theorem characterTrivialZeroTerm_sub_partial_bounds {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 2 ≤ x) (N : ℕ) :
    let S := ∑ n ∈ range N, x⁻¹^(characterTrivialZeroIndex χ n) / (characterTrivialZeroIndex χ n : ℝ)
    0 ≤ characterTrivialZeroTerm χ x - S ∧ characterTrivialZeroTerm χ x - S ≤ 2*(x^N)⁻¹ := by
  let m := characterTrivialZeroIndex χ
  let a (n : ℕ) := x⁻¹^(m n) / (m n : ℝ)
  have hx₀ : 0 < x := by linarith
  have hinv : x⁻¹ ≤ (1/2 : ℝ) := by simpa [one_div] using one_div_le_one_div_of_le zero_lt_two hx
  have hκ : parityExp χ ≤ 1 := by
    rcases χ.even_or_odd with he | ho
    · simp [parityExp_of_even he]
    · simp [parityExp_of_odd ho]
  have hm (n : ℕ) : n+1 ≤ m n := by dsimp [m, characterTrivialZeroIndex]; omega
  have hs : HasSum a (characterTrivialZeroTerm χ x) :=
    hasSum_characterTrivialZeroTerm χ (by linarith)
  have ht := (summable_nat_add_iff (f := a) N).mpr hs.summable
  have hg : HasSum (fun k : ℕ => (1/2 : ℝ)^k) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  have hterm (k : ℕ) : a (k+N) ≤ x⁻¹^N * (1/2 : ℝ)^k := by
    have h1 : 1 ≤ m (k+N) := by have := hm (k+N); omega
    calc
      _ ≤ x⁻¹^(m (k+N)) := div_le_self (by positivity) (by exact_mod_cast h1)
      _ ≤ x⁻¹^(k+N) := pow_le_pow_of_le_one (by positivity) (by linarith) (by have := hm (k+N); omega)
      _ = x⁻¹^N * x⁻¹^k := by rw [pow_add, mul_comm]
      _ ≤ x⁻¹^N * (1/2 : ℝ)^k := by gcongr
  have ht₀ : 0 ≤ ∑' k, a (k+N) := tsum_nonneg fun k => by dsimp [a]; positivity
  have htbound := (ht.tsum_le_tsum hterm (hg.mul_left (x⁻¹^N)).summable).trans_eq
    (hg.mul_left (x⁻¹^N)).tsum_eq
  have hsplit := (hs.summable.sum_add_tsum_nat_add N).trans hs.tsum_eq
  change 0 ≤ characterTrivialZeroTerm χ x - ∑ n ∈ range N, a n ∧
    characterTrivialZeroTerm χ x - ∑ n ∈ range N, a n ≤ 2*(x^N)⁻¹
  have he : characterTrivialZeroTerm χ x - ∑ n ∈ range N, a n = ∑' k, a (k+N) := by linarith only [hsplit]
  rw [he]
  exact ⟨ht₀, htbound.trans_eq (by rw [inv_pow, mul_comm])⟩

/-- The same tail estimate in the complex residue notation used by the rectangular
contour identity. -/
theorem norm_characterTrivialZeroTerm_sub_residues_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x : ℝ} (hx : 2 ≤ x) (N : ℕ) :
    ‖(characterTrivialZeroTerm χ x : ℂ) - ∑ n ∈ range N,
      -((x : ℂ)^(-(characterTrivialZeroIndex χ n : ℂ)) / (-(characterTrivialZeroIndex χ n : ℂ)))‖ ≤
      2*(x^N)⁻¹ := by
  have H := characterTrivialZeroTerm_sub_partial_bounds χ hx N
  have he : (∑ n ∈ range N, -((x : ℂ)^(-(characterTrivialZeroIndex χ n : ℂ)) /
      (-(characterTrivialZeroIndex χ n : ℂ)))) =
      ((∑ n ∈ range N, x⁻¹^(characterTrivialZeroIndex χ n) / (characterTrivialZeroIndex χ n : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro n _
    simp [Complex.cpow_neg, Complex.cpow_natCast, inv_pow, div_neg]
  rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg H.1]
  exact H.2

end AnalyticNumberTheory.PrimeDistribution
