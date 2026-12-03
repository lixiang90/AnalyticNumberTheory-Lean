import AnalyticNumberTheory.DivisorProblems.DirichletHyperbola
import AnalyticNumberTheory.PrimeDistribution.ProgressionCountingBounds

/-! # Counting representations by a prime and a squarefree integer -/

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open AnalyticNumberTheory.DivisorProblems AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.AdditiveNumberTheory

/-- The number of ordered representations m = p+s with prime p < m and squarefree s. -/
def primeSquarefreeCount (m : ℕ) : ℕ := (m.primesBelow.filter (fun p => Squarefree (m-p))).card

/-- Number of primes strictly below m in the residue class of m modulo q. -/
def strictPrimeClassCount (m q : ℕ) : ℝ := ((m.primesBelow.filter (fun p => p ≡ m [MOD q])).card : ℝ)

/-- The excluded endpoint contributes exactly one whenever m itself is prime. -/
theorem piAP_eq_strictPrimeClassCount (m q : ℕ) :
    piAP m q m = strictPrimeClassCount m q + (if m.Prime then 1 else 0) := by
  have hp : piAP m q m = ((m.primesLE.filter (fun p => p ≡ m [MOD q])).card : ℝ) := by
    simp only [piAP,primeCountingAP,Nat.floor_natCast,Nat.primesLE_eq_filter_Icc_one,filter_filter]
  rw [hp,Nat.primesLE,Nat.primesBelow_succ,strictPrimeClassCount]
  by_cases hm : m.Prime
  · have hnot : m ∉ m.primesBelow.filter (fun p => p ≡ m [MOD q]) :=
      fun h => (Nat.lt_irrefl m) (Nat.lt_of_mem_primesBelow (mem_filter.mp h).1)
    simp [hm,filter_insert,Nat.ModEq.refl, hnot]
  · simp [hm]

/-- Only one prime can belong to a non-reduced progression. -/
theorem strictPrimeClassCount_le_one_of_not_coprime {m q : ℕ} (h : ¬m.Coprime q) :
    strictPrimeClassCount m q ≤ 1 := by
  obtain ⟨l,hl,hlm,hlq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  change ((m.primesBelow.filter _).card : ℝ) ≤ 1
  exact_mod_cast (show (m.primesBelow.filter (fun p => p ≡ m [MOD q])).card ≤ 1 from by
    apply card_le_one.mpr
    intro a ha b hb
    have eq_l {p : ℕ} (hp : p ∈ m.primesBelow.filter (fun r => r ≡ m [MOD q])) : p = l := by
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have hd : l ∣ p := (he.dvd_iff hlq).mpr hlm
      exact (((Nat.dvd_prime (Nat.prime_of_mem_primesBelow hp)).mp hd).resolve_left hl.ne_one).symm
    exact (eq_l ha).trans (eq_l hb).symm)

/-- Möbius inversion for the squarefree indicator changes the representation
count into an exact sum over square moduli. The strict cutoff excludes s=0. -/
theorem primeSquarefreeCount_eq_sum (m : ℕ) :
    (primeSquarefreeCount m : ℝ) = ∑ d ∈ Icc 1 m.sqrt, (μ d : ℝ)*strictPrimeClassCount m (d^2) := by
  let P := m.primesBelow
  let D := Icc 1 m.sqrt
  have hμ (p : ℕ) : (if Squarefree (m-p) then (1 : ℝ) else 0)=(μ (m-p) : ℝ)^2 := by
    rw [← Int.cast_pow,moebius_sq]
    split <;> simp_all
  have hP : (primeSquarefreeCount m : ℝ) = ∑ p ∈ P, (μ (m-p) : ℝ)^2 := by
    calc
      _ = ∑ _p ∈ P with Squarefree (m-_p), (1 : ℝ) := by simp [P,primeSquarefreeCount]
      _ = _ := by rw [sum_filter]; exact sum_congr rfl (fun p _ => hμ p)
  have hrow (p : ℕ) (hp : p ∈ P) :
      (μ (m-p) : ℝ)^2 = ∑ d ∈ D, if p ≡ m [MOD d^2] then (μ d : ℝ) else 0 := by
    have hpm := Nat.lt_of_mem_primesBelow hp
    have hf : ((Icc 1 (m-p).sqrt).filter (fun d => d^2 ∣ m-p)) =
        D.filter (fun d => p ≡ m [MOD d^2]) := by
      ext d
      simp only [D,mem_filter,mem_Icc,Nat.modEq_iff_dvd' hpm.le]
      constructor
      · rintro ⟨⟨h₁,h₂⟩,hd⟩
        exact ⟨⟨h₁,h₂.trans (Nat.sqrt_le_sqrt (Nat.sub_le ..))⟩,hd⟩
      · rintro ⟨⟨h₁,_⟩,hd⟩
        exact ⟨⟨h₁,Nat.le_sqrt'.mpr (Nat.le_of_dvd (by omega) hd)⟩,hd⟩
    rw [moebius_sq_eq_sum_sq_dvd,hf,sum_filter]
  rw [hP,sum_congr rfl hrow,sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter]
  simp [P,strictPrimeClassCount,mul_comm]

end AnalyticNumberTheory.AdditiveNumberTheory
