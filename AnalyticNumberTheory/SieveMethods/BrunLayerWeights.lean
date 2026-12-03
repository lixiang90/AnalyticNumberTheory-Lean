import AnalyticNumberTheory.SieveMethods.RosserRemainder
import Mathlib.Data.List.TakeWhile

/-! # Brun's combinatorial weights with several prime cutoffs -/

noncomputable section

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace AnalyticNumberTheory.SieveMethods

/-- In a decreasing prime list, the primes at least w form its initial
segment. Its length is the number of selected primes in the upper window. -/
def brunLayerCount (w : ℝ) (L : List ℕ) : ℕ :=
  (L.takeWhile (fun p : ℕ => decide (w ≤ (p : ℝ)))).length

private theorem count_take (w : ℝ) (L : List ℕ) (j : ℕ) :
    brunLayerCount w (L.take j) = min j (brunLayerCount w L) := by
  induction L generalizing j with
  | nil => simp [brunLayerCount]
  | cons p L ih =>
    cases j with
    | zero => simp [brunLayerCount]
    | succ j =>
      by_cases hp : w ≤ (p : ℝ)
      · simpa [brunLayerCount, hp, Nat.succ_min_succ] using congrArg Nat.succ (ih j)
      · simp [brunLayerCount, hp]

private theorem count_le_length (w : ℝ) (L : List ℕ) : brunLayerCount w L ≤ L.length :=
  (List.takeWhile_prefix (fun p : ℕ => decide (w ≤ (p : ℝ))) (l := L)).length_le

/-- The truncated weight tests a separate capacity for each upper prime
window. Both the cutoffs and capacities can be chosen independently. -/
def brunLayerAdmissible {ι : Type*} (w : ι → ℝ) (cap : ι → ℕ) (L : List ℕ) : Prop :=
  ∀ i, brunLayerCount (w i) L ≤ cap i

/-- With even capacities the first violation is detected by an odd prefix.
Thus testing just the upper-sieve prefixes tests all the layer conditions. -/
theorem brunLayer_upper_prefix_iff {ι : Type*} (w : ι → ℝ) {cap : ι → ℕ}
    (hp : ∀ i, Even (cap i)) (L : List ℕ) :
    rosserCondPlus (brunLayerAdmissible w cap) L ↔ brunLayerAdmissible w cap L := by
  rw [(rosserCond_iff_prefixes L _).1]
  constructor
  · intro h i
    by_contra! hv
    have hj := h (cap i + 1) (hp i).add_one (hv.trans_le (count_le_length _ _)) i
    rw [count_take, min_eq_left hv] at hj
    omega
  · intro h j _ _ i
    exact (count_take (w i) L j) ▸ (min_le_right j _).trans (h i)

/-- With odd capacities a violation is first detected by a positive even
prefix, giving the lower-sieve version of the layer test. -/
theorem brunLayer_lower_prefix_iff {ι : Type*} (w : ι → ℝ) {cap : ι → ℕ}
    (hp : ∀ i, Odd (cap i)) (L : List ℕ) :
    rosserCondMinus (brunLayerAdmissible w cap) L ↔ brunLayerAdmissible w cap L := by
  rw [(rosserCond_iff_prefixes L _).2]
  constructor
  · intro h i
    by_contra! hv
    have h₂ : 2 ≤ cap i + 1 := by obtain ⟨k,hk⟩ := hp i; omega
    have hj := h (cap i + 1) (hp i).add_one h₂ (hv.trans_le (count_le_length _ _)) i
    rw [count_take, min_eq_left hv] at hj
    omega
  · intro h j _ _ _ i
    exact (count_take (w i) L j) ▸ (min_le_right j _).trans (h i)

/-- Brun's layered weight is the Möbius coefficient on divisors satisfying
all window capacities, and zero elsewhere. -/
def brunLayerWeight {ι : Type*} (w : ι → ℝ) (cap : ι → ℕ) (d : ℕ) : ℝ := by
  classical
  exact if brunLayerAdmissible w cap (descPrimeList d) then (μ d : ℝ) else 0

/-- Even layer capacities identify the Möbius weight with the upper prefix sieve. -/
theorem brunLayerWeight_eq_rosserPlus {ι : Type*} (w : ι → ℝ) {cap : ι → ℕ} (hp : ∀ i, Even (cap i)) :
    brunLayerWeight w cap = rosserWeightsPlus (brunLayerAdmissible w cap) := by
  classical
  funext d
  unfold brunLayerWeight rosserWeightsPlus
  by_cases hs : Squarefree d
  · by_cases ha : brunLayerAdmissible w cap (descPrimeList d)
    · rw [if_pos ha, if_pos ⟨hs, hs.ne_zero, (brunLayer_upper_prefix_iff w hp (descPrimeList d)).mpr ha⟩]
    · rw [if_neg ha, if_neg (fun h => ha ((brunLayer_upper_prefix_iff w hp (descPrimeList d)).mp h.2.2))]
  · have hn : ¬ (Squarefree d ∧ d ≠ 0 ∧ rosserCondPlus (brunLayerAdmissible w cap) (descPrimeList d)) := fun h => hs h.1
    rw [if_neg hn, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp

/-- Odd layer capacities identify the Möbius weight with the lower prefix sieve. -/
theorem brunLayerWeight_eq_rosserMinus {ι : Type*} (w : ι → ℝ) {cap : ι → ℕ} (hp : ∀ i, Odd (cap i)) :
    brunLayerWeight w cap = rosserWeightsMinus (brunLayerAdmissible w cap) := by
  classical
  funext d
  unfold brunLayerWeight rosserWeightsMinus
  by_cases hs : Squarefree d
  · by_cases ha : brunLayerAdmissible w cap (descPrimeList d)
    · rw [if_pos ha, if_pos ⟨hs, hs.ne_zero, (brunLayer_lower_prefix_iff w hp (descPrimeList d)).mpr ha⟩]
    · rw [if_neg ha, if_neg (fun h => ha ((brunLayer_lower_prefix_iff w hp (descPrimeList d)).mp h.2.2))]
  · have hn : ¬ (Squarefree d ∧ d ≠ 0 ∧ rosserCondMinus (brunLayerAdmissible w cap) (descPrimeList d)) := fun h => hs h.1
    rw [if_neg hn, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp

/-- Any system of even layer capacities gives upper sieve weights for
every positive integer, before choosing a sifted sequence or a density. -/
theorem brunLayerWeight_isUpper {ι : Type*} (w : ι → ℝ) {cap : ι → ℕ} (hp : ∀ i, Even (cap i)) :
    UpperSieveWeights (brunLayerWeight w cap) := by
  rw [brunLayerWeight_eq_rosserPlus w hp]
  exact rosserWeightsPlus_isUpperSieveWeights _

/-- Any system of odd layer capacities gives lower sieve weights. -/
theorem brunLayerWeight_isLower {ι : Type*} (w : ι → ℝ) {cap : ι → ℕ} (hp : ∀ i, Odd (cap i)) :
    LowerSieveWeights (brunLayerWeight w cap) := by
  rw [brunLayerWeight_eq_rosserMinus w hp]
  exact rosserWeightsMinus_isLowerSieveWeights _

/-- A first omitted divisor saturates one layer exactly. It contains
cap(i)+1 selected primes, every one at least the cutoff w(i). -/
theorem brunLayer_first_failure {ι : Type*} {w : ι → ℝ} {cap : ι → ℕ} {b : Bool}
    (hp : ∀ i, if b then Even (cap i) else Odd (cap i)) {L : List ℕ} {e : List ℕ × List ℕ}
    (he : e ∈ rosserFirstFailures L b (brunLayerAdmissible w cap)) :
    ∃ i, e.1.length = cap i + 1 ∧ ∀ p ∈ e.1, w i ≤ (p : ℝ) := by
  obtain ⟨_,_,_,hfail,hprev,_⟩ := rosserFirstFailures_spec he
  have ha : brunLayerAdmissible w cap e.1.dropLast := by
    cases b with
    | false => exact (brunLayer_lower_prefix_iff w (by simpa using hp) _).mp (by simpa using hprev)
    | true => exact (brunLayer_upper_prefix_iff w (by simpa using hp) _).mp (by simpa using hprev)
  change ¬∀ i, brunLayerCount (w i) e.1 ≤ cap i at hfail
  push Not at hfail
  obtain ⟨i, hi⟩ := hfail
  have hp' := ha i
  rw [List.dropLast_eq_take, count_take] at hp'
  have hlen := count_le_length (w i) e.1
  have heq : brunLayerCount (w i) e.1 = e.1.length := by omega
  refine ⟨i, by omega, ?_⟩
  have hall := (List.takeWhile_prefix (fun p : ℕ => decide (w i ≤ (p : ℝ))) (l := e.1)).eq_of_length heq
  intro p h
  rw [← hall] at h
  simpa using List.mem_takeWhile_imp h

end AnalyticNumberTheory.SieveMethods
