import AnalyticNumberTheory.PrimeDistribution.DilatedProgressionWeights

/-! # A finite lower bound for concentrated weights in dilated progressions -/

noncomputable section
open Finset Real
open scoped Classical
namespace AnalyticNumberTheory.PrimeDistribution

/-- For a power-of-two dilation choose its double at odd moduli and
the reduced class of one at even moduli. -/
def doubleDilationClass (a q : ℕ) : ℕ := if Odd q then a*2 else 1

/-- The selected residue is reduced at every modulus when the dilation
is a power of two. -/
theorem doubleDilationClass_coprime (k q : ℕ) : (doubleDilationClass (2^k) q).Coprime q := by
  unfold doubleDilationClass
  split_ifs with h
  · exact (h.coprime_two_left.pow_left k).mul_left h.coprime_two_left
  · exact Nat.coprime_one_left _

/-- Summing over moduli up to D includes M odd moduli from 3 to 2M+1.
At a common endpoint and with a reduced class at every modulus, a weight
concentrated at a power of two contributes at least M a log(2)/2. -/
theorem concentrated_dilation_mean_lower (k M D : ℕ) (hD : 2*M+1 ≤ D) :
    let a : ℕ := 2^k
    (M : ℝ)*((a : ℝ)*log 2/2) ≤
      ∑ q ∈ Icc 1 D, weightedDilatedPsiError (singleDilationWeight a) a (2*(a : ℝ)) q (doubleDilationClass a q) := by
  intro a
  let f := fun q => weightedDilatedPsiError (singleDilationWeight a) a (2*(a : ℝ)) q (doubleDilationClass a q)
  let s := (range M).image (fun j => 2*j+3)
  have hs : s ⊆ Icc 1 D := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    have hj' := mem_range.mp hj
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hrow (j : ℕ) : (a : ℝ)*log 2/2 ≤ f (2*j+3) := by
    have hodd : Odd (2*j+3) := ⟨j+1,by omega⟩
    have hc : a.Coprime (2*j+3) := hodd.coprime_two_left.pow_left k
    have h := weightedDilatedPsiError_single_double (show 1≤a from Nat.one_le_two_pow) le_rfl hc (by omega)
    simpa only [f,doubleDilationClass,ite_eq_left hodd] using h
  have he : (∑ q ∈ s, f q) = ∑ j ∈ range M, f (2*j+3) :=
    sum_image (fun j _ k _ he => by omega)
  calc
    (M : ℝ)*((a : ℝ)*log 2/2) = ∑ _j ∈ range M, (a : ℝ)*log 2/2 := by simp
    _ ≤ ∑ j ∈ range M, f (2*j+3) := sum_le_sum fun j _ => hrow j
    _ = ∑ q ∈ s, f q := he.symm
    _ ≤ ∑ q ∈ Icc 1 D, f q := sum_le_sum_of_subset_of_nonneg hs fun q _ _ => abs_nonneg _

end AnalyticNumberTheory.PrimeDistribution
