import AnalyticNumberTheory.SieveMethods.BrunEvenLayers
import AnalyticNumberTheory.SieveMethods.BrunSiftedCounts
import AnalyticNumberTheory.SieveMethods.TwoResidueWindowBounds

/-! # A uniform lower sieve with two excluded classes -/

noncomputable section
open Finset Filter Real
namespace AnalyticNumberTheory.SieveMethods
open Classical

/-- Sieving fewer classes at the same primes can only increase the
proportion in the Euler product. -/
theorem binarySieveProduct_le_eulerProd (s : SieveData) (z : ℝ)
    (hpz : ∀ p∈(s.prodPrimes z).primeFactors, (p:ℝ) ≤ z)
    (hω : ∀ p : ℕ, p.Prime → s.omega p ≤ twinOmega p) :
    binarySieveProduct z ≤ s.eulerProd z := by
  have hsub : (s.prodPrimes z).primeFactors ⊆ primeFinset z := fun p hp =>
    mem_primeFinset_iff.mpr ⟨Nat.prime_of_mem_primeFactors hp,hpz p hp⟩
  have hpos {p : ℕ} (hp : p.Prime) : 0 ≤ 1-twinOmega p/(p:ℝ) :=
    sub_nonneg.mpr ((twinSieveData 0).density_lt_one_of_prime hp).le
  unfold binarySieveProduct SieveData.eulerProd
  apply (Finset.prod_le_prod_of_subset_of_le_one₀ hsub
    (fun _ hp => hpos (mem_primeFinset_iff.mp hp).1) (fun _ hp _ => sub_le_self _
      ((twinSieveData 0).density_nonneg_of_prime (mem_primeFinset_iff.mp hp).1))).trans
  exact Finset.prod_le_prod₀ (fun _ hp => hpos (Nat.prime_of_mem_primeFactors hp)) fun p hp =>
    sub_le_sub_left (div_le_div_of_nonneg_right (hω p (Nat.prime_of_mem_primeFactors hp)) (Nat.cast_nonneg p)) _

/-- At all sufficiently large cutoffs, the same relative lower bound
works for every finite sequence with at most two forbidden classes
at odd primes and at most one at two. -/
theorem eventually_brun_lower_two_residues {q u : ℝ} (hq : 0 < q) (hq₁ : q < 1)
    (hu : 0 ≤ u) (hqu : Real.exp (-u) < q) (hconv : u^2*Real.exp (2+2*u) < 1) :
    ∀ᶠ z : ℝ in atTop, ∀ s : SieveData, 0 ≤ s.X →
      (∀ p∈(s.prodPrimes z).primeFactors, (p:ℝ) ≤ z) →
      (∀ p : ℕ, p.Prime → s.omega p ≤ twinOmega p) →
      s.X*s.eulerProd z*(1-2*u^2*Real.exp (2*u)/(1-u^2*Real.exp (2+2*u))) -
        (∑ d∈(s.prodPrimes z).divisors.filter (fun d : ℕ => (d:ℝ) ≤ z^((1:ℝ)+2*q/(1-q))), |s.rem d|) ≤
        (siftedCount s.A s.prodPrimes z : ℝ) := by
  filter_upwards [eventually_two_residue_layer_bounds hq hq₁.le hqu,eventually_ge_atTop (1:ℝ)]
    with z hwin hz
  intro s hX hpz hω
  let L := descPrimeList (s.prodPrimes z)
  let g := fun p : ℕ => max 0 (s.density p)
  have hp (p : ℕ) (h : p∈L) : p.Prime := Nat.prime_of_mem_primeFactors (mem_descPrimeList_iff.mp h)
  have hgeq (p : ℕ) (h : p∈L) : g p = s.density p := max_eq_right (s.density_nonneg_of_prime (hp p h))
  have hbounds := hwin L (descPrimeList_nodup _) (fun p h =>
    mem_primeFinset_iff.mpr ⟨hp p h,hpz p (mem_descPrimeList_iff.mp h)⟩) g (fun p h =>
    (hgeq p h).trans_le (div_le_div_of_nonneg_right (hω p (hp p h)) (Nat.cast_nonneg p)))
  have hmodel := brun_lower_remainder_even_layers (brunGeometricCutoff z q) hu hconv L
    (descPrimeList_pairwise_gt _) g (fun _ => le_max_left ..)
    (fun p h => (hgeq p h).trans_lt (s.density_lt_one_of_prime (hp p h)))
    (fun i => (hbounds i).1) (fun i => (hbounds i).2)
  rw [rosserRemainder_congr _ _ L hgeq,
    show L.map (fun p => 1-g p) = L.map (fun p => 1-s.density p) from
      List.map_congr_left (fun p h => by rw [hgeq p h])] at hmodel
  have hV : (L.map (fun p => 1-s.density p)).prod = s.eulerProd z :=
    prod_map_descPrimeList _ _
  rw [hV] at hmodel
  simpa only [Nat.cast_one] using siftedCount_brun_lower_of_remainder s hz hX hq.le hq₁ hpz
    (r := 1) (by decide) hmodel

/-- There are absolute positive constants c, β with β < 8 such that
every two-residue sieve retains at least c X/(log z)² up to the sum
of the absolute arithmetic remainders through z^β. -/
theorem exists_brun_lower_two_residues :
    ∃ c β : ℝ, 0 < c ∧ 0 < β ∧ β < 8 ∧
    ∀ᶠ z : ℝ in atTop, ∀ s : SieveData, 0 ≤ s.X →
      (∀ p∈(s.prodPrimes z).primeFactors, (p:ℝ) ≤ z) →
      (∀ p : ℕ, p.Prime → s.omega p ≤ twinOmega p) →
      c*s.X/(Real.log z)^2 -
        (∑ d∈(s.prodPrimes z).divisors.filter (fun d : ℕ => (d:ℝ) ≤ z^β), |s.rem d|) ≤
        (siftedCount s.A s.prodPrimes z : ℝ) := by
  let q : ℝ := 777/1000
  let u : ℝ := 253/1000
  let B := 1-2*u^2*Real.exp (2*u)/(1-u^2*Real.exp (2+2*u))
  let C := (Real.exp (-Real.eulerMascheroniConstant))^2*(2*twinPrimeEulerConstant)
  obtain ⟨hqu,hβ,hconv,hB⟩ := brun_seven_factor_parameters
  have hB₀ : 0 < B := sub_pos.mpr hB
  have hC : 0 < C := by have := twinPrimeEulerConstant_pos; dsimp [C]; positivity
  refine ⟨C/2*B,1+2*q/(1-q),by positivity,by norm_num [q],hβ,?_⟩
  have hlow := eventually_brun_lower_two_residues (q := q) (u := u)
    (by norm_num [q]) (by norm_num [q]) (by norm_num [u]) hqu hconv
  filter_upwards [hlow,eventually_gt_atTop (1:ℝ),
    tendsto_log_sq_mul_binarySieveProduct.eventually_const_lt (show C/2 < C by linarith)]
    with z hz hz₁ hP
  intro s hX hpz hω
  apply le_trans _ (hz s hX hpz hω)
  refine sub_le_sub ?_ le_rfl
  have hprod := binarySieveProduct_le_eulerProd s z hpz hω
  have hlog := Real.log_pos hz₁
  rw [div_le_iff₀ (by positivity : 0 < (Real.log z)^2)]
  have hm := hP.le.trans (mul_le_mul_of_nonneg_left hprod (sq_nonneg _))
  change C/2*B*s.X ≤ s.X*s.eulerProd z*B*(Real.log z)^2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hB₀.le) hX).trans_eq (by ring)

end AnalyticNumberTheory.SieveMethods
