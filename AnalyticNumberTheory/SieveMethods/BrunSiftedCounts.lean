import AnalyticNumberTheory.SieveMethods.BrunGeometricSupport
import AnalyticNumberTheory.SieveMethods.BrunLayerRemainder
import AnalyticNumberTheory.SieveMethods.SieveDimensionWindows

/-! # Upper and lower Brun estimates for a finite sifted sequence -/

noncomputable section

open Finset Real
namespace AnalyticNumberTheory.SieveMethods
open Classical

/-- Relative Euler-product loss for geometric prime windows. Here H controls
the cost of moving one window left and a is the moment parameter. -/
def brunLayerLoss (a A H : ℝ) (r : ℕ) : ℝ :=
  A^(1+a)*H^(1+a)/a^(r+1)/(1-H^(1+a)/a^2)

/-- In dimension κ the geometric cuts with ratio q have growth factor
H = exp(−κ log q). This gives a main-term bound for the arithmetic sieve
without assumptions on densities at prime powers. -/
theorem brunLayer_model_remainder (s : SieveData) {z A κ q a : ℝ} (hz : 2 ≤ z)
    (hA : 0 < A) (hκ : 0 ≤ κ) (hq : 0 < q) (hq₁ : q < 1) (ha : 0 < a)
    (hconv : (Real.exp (κ * (-Real.log q)))^(1+a)/a^2 < 1)
    (hpz : ∀ p∈(s.prodPrimes z).primeFactors, (p : ℝ) ≤ z) (hd : s.hasDimensionAt z A κ)
    (r : ℕ) (b : Bool) (hpar : if b then Even r else Odd r) :
    rosserRemainder s.density (brunLayerAdmissible (brunGeometricCutoff z q) (fun i : ℕ => r+2*i)) b
      (descPrimeList (s.prodPrimes z)) ≤ s.eulerProd z * brunLayerLoss a A (Real.exp (κ*(-Real.log q))) r := by
  apply s.rosserRemainder_le_eulerProd_mul_of_dimension _ _ hpz hd
  intro L g hs hp _ hg hg₁ hdim
  apply brunLayer_geometric_remainder_le _ r b hpar L hs g hg hg₁ ha hA (Real.exp_pos _) _ hconv
  intro i
  let v := ((i+1 : ℕ) : ℝ) * (-Real.log q)
  have hv : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr (Real.log_nonpos hq.le hq₁.le))
  have he : Real.exp (-v) = q^(i+1) := by
    rw [show -v = ((i+1 : ℕ) : ℝ) * Real.log q by dsimp [v]; ring, Real.exp_nat_mul, Real.exp_log hq]
  have hd' := sieveWindowFactor_le_exp_of_dimension hz hA.le hκ hp hdim hv
  have hw : sieveWindowFactor L (fun p : ℕ => brunGeometricCutoff z q i ≤ (p : ℝ)) g =
      sieveWindowFactor L (fun p : ℕ => Real.log z * Real.exp (-v) ≤ Real.log p) g := by
    unfold sieveWindowFactor
    congr 1
    apply List.map_congr_left
    intro p hpl
    have hpp : 0 < (p : ℝ) := by exact_mod_cast (hp p hpl).pos
    simp only [brunGeometricCutoff,← Real.le_log_iff_exp_le hpp, he]
  rw [hw]
  exact hd'.trans_eq (by
    rw [show κ*v = ((i+1 : ℕ) : ℝ)*(κ*(-Real.log q)) by dsimp [v]; ring, Real.exp_nat_mul])

private theorem brun_level_error (s : SieveData) {z q : ℝ} (hz : 1 ≤ z) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hpz : ∀ p∈(s.prodPrimes z).primeFactors, (p : ℝ) ≤ z) (r : ℕ) :
    (∑ d∈(s.prodPrimes z).divisors, |brunLayerWeight (brunGeometricCutoff z q) (fun i : ℕ => r+2*i) d| * |s.rem d|) ≤
      ∑ d∈(s.prodPrimes z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ z^((r : ℝ)+2*q/(1-q))), |s.rem d| := by
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdiv := Nat.dvd_of_mem_divisors hd
  have hsq := (s.prodPrimes_squarefree z).squarefree_of_dvd hdiv
  by_cases hcap : brunLayerAdmissible (brunGeometricCutoff z q) (fun i : ℕ => r+2*i) (descPrimeList d)
  · have hlev := brunGeometric_divisor_le hz hq hq₁ hsq (fun p hp => hpz p
      (Nat.primeFactors_mono hdiv (s.prodPrimes_ne_zero z) (mem_descPrimeList_iff.mp hp))) hcap
    rw [if_pos hlev, brunLayerWeight, if_pos hcap]
    exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d))
  · rw [brunLayerWeight, if_neg hcap, abs_zero, zero_mul]
    split_ifs <;> positivity

/-- An upper bound E for the relative first-failure error gives a lower
bound for the arithmetic sifted count at the geometric divisor level. -/
theorem siftedCount_brun_lower_of_remainder (s : SieveData) {z q E : ℝ} (hz : 1 ≤ z)
    (hX : 0 ≤ s.X) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hpz : ∀ p∈(s.prodPrimes z).primeFactors, (p : ℝ) ≤ z) {r : ℕ} (hr : Odd r)
    (hmodel : rosserRemainder s.density
      (brunLayerAdmissible (brunGeometricCutoff z q) (fun i : ℕ => r+2*i)) false
      (descPrimeList (s.prodPrimes z)) ≤ s.eulerProd z*E) :
    s.X*s.eulerProd z*(1-E) -
      (∑ d∈(s.prodPrimes z).divisors.filter (fun d : ℕ => (d:ℝ) ≤ z^((r:ℝ)+2*q/(1-q))), |s.rem d|) ≤
      (siftedCount s.A s.prodPrimes z : ℝ) := by
  let w := brunGeometricCutoff z q
  let cap (i : ℕ) := r+2*i
  let C := brunLayerAdmissible w cap
  let W := brunLayerWeight w cap
  let L := descPrimeList (s.prodPrimes z)
  have herr := brun_level_error s hz hq hq₁ hpz r
  have hpar (i : ℕ) : Odd (cap i) := hr.add_even ⟨i,by omega⟩
  have hmain : (∑ d∈(s.prodPrimes z).divisors, W d * s.density d) =
      s.eulerProd z - rosserRemainder s.density C false L := by
    dsimp only [W]; rw [brunLayerWeight_eq_rosserMinus w hpar]
    simpa [C,L,sub_eq_add_neg] using rosser_main_term_eq s z C false
  have h := sieve_lower_le_siftedCount s z ((brunLayerWeight_isLower w hpar).on _)
  change s.X * (∑ d∈(s.prodPrimes z).divisors, W d * s.density d) - _ ≤ _ at h
  rw [hmain] at h
  apply le_trans _ h
  apply le_trans _ (sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub_left hmodel _) hX) herr)
  exact le_of_eq (by ring)

/-- Brun's upper and lower sieve at a power level. The parity of the initial
capacity chooses the sign. The loss is independent of z and the arithmetic
remainder is supported at d ≤ z^(r+2q/(1−q)). -/
theorem siftedCount_brun_geometric_bounds (s : SieveData) {z A κ q a : ℝ} (hz : 2 ≤ z)
    (hX : 0 ≤ s.X) (hA : 0 < A) (hκ : 0 ≤ κ) (hq : 0 < q) (hq₁ : q < 1) (ha : 0 < a)
    (hconv : (Real.exp (κ * (-Real.log q)))^(1+a)/a^2 < 1)
    (hpz : ∀ p∈(s.prodPrimes z).primeFactors, (p : ℝ) ≤ z) (hd : s.hasDimensionAt z A κ) (r : ℕ) :
    let E := brunLayerLoss a A (Real.exp (κ*(-Real.log q))) r
    let R := ∑ d∈(s.prodPrimes z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ z^((r : ℝ)+2*q/(1-q))), |s.rem d|
    (Even r → (siftedCount s.A s.prodPrimes z : ℝ) ≤ s.X*s.eulerProd z*(1+E)+R) ∧
    (Odd r → s.X*s.eulerProd z*(1-E)-R ≤ (siftedCount s.A s.prodPrimes z : ℝ)) := by
  let w := brunGeometricCutoff z q
  let cap (i : ℕ) := r+2*i
  let C := brunLayerAdmissible w cap
  let W := brunLayerWeight w cap
  let L := descPrimeList (s.prodPrimes z)
  let E := brunLayerLoss a A (Real.exp (κ*(-Real.log q))) r
  have herr := brun_level_error s (by linarith : 1 ≤ z) hq.le hq₁ hpz r
  have hmodel (b : Bool) (h : if b then Even r else Odd r) :=
    brunLayer_model_remainder s hz hA hκ hq hq₁ ha hconv hpz hd r b h
  constructor
  · intro hr
    have hpar (i : ℕ) : Even (cap i) := hr.add ⟨i,by omega⟩
    have hmain : (∑ d∈(s.prodPrimes z).divisors, W d * s.density d) =
        s.eulerProd z + rosserRemainder s.density C true L := by
      dsimp only [W]; rw [brunLayerWeight_eq_rosserPlus w hpar]
      simpa [C,L] using rosser_main_term_eq s z C true
    have h := siftedCount_le_sieve_upper s z ((brunLayerWeight_isUpper w hpar).on _)
    change _ ≤ s.X * (∑ d∈(s.prodPrimes z).divisors, W d * s.density d) + _ at h
    rw [hmain] at h
    apply h.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right (hmodel true (by simpa using hr)) _) hX) herr).trans_eq
    ring
  · intro hr
    exact siftedCount_brun_lower_of_remainder s (by linarith) hX hq.le hq₁ hpz hr
      (hmodel false (by simpa using hr))

end AnalyticNumberTheory.SieveMethods
