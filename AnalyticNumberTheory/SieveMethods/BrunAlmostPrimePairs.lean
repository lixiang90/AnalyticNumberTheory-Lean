import AnalyticNumberTheory.SieveMethods.BrunEighthRoot
import AnalyticNumberTheory.SieveMethods.GoldbachBrunData
import AnalyticNumberTheory.SieveMethods.RoughFactorPairs

/-! # Brun's two almost-prime problems with seven factors -/

noncomputable section
open Filter Finset Real
namespace AnalyticNumberTheory.SieveMethods

/-- A common positive constant works for both n + (2N−n) = 2N and
(n+2)−n = 2. In each case at least cN/log²(2N) choices of 2 ≤ n ≤ N
have at most seven prime factors in each entry, counted with multiplicity. -/
theorem brun_seven_factor_pair_counts :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c*N/(Real.log (2*N))^2 ≤ (almostPrimePairStarts N 7 (fun n => 2*N-n)).card ∧
      c*N/(Real.log (2*N))^2 ≤ (almostPrimePairStarts N 7 (fun n => n+2)).card := by
  obtain ⟨c,hc,H⟩ := exists_brun_eighth_root_lower
  refine ⟨c,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop (3:ℕ)] with N h hN
  let z := (2*(N:ℝ))^((8:ℝ)⁻¹)
  have hz : 1 ≤ z := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ 2*N by omega)) (by norm_num)
  have hpow : z^8 = 2*(N:ℝ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
      (by positivity : 0 ≤ 2*(N:ℝ)) (by norm_num : (8:ℕ) ≠ 0)
  have transfer (F : ℕ → ℕ) (hF : ∀ n ∈ Icc 2 N, 2 ≤ F n ∧ F n < 2*N)
      (hS : 1+c*N/(Real.log (2*N))^2 ≤
        (siftedCount ((Icc 1 N).image (fun n => n*F n)) primeProd z : ℝ)) :
      c*N/(Real.log (2*N))^2 ≤ (almostPrimePairStarts N 7 F).card := by
    have hc' := siftedCount_le_almostPrimePairStarts_add_one N 7 F hz (by
      intro n hn
      obtain ⟨hlo,hhi⟩ := hF n hn
      have hnN := (mem_Icc.mp hn).2
      rw [show 7+1=8 by rfl,hpow]
      exact ⟨hlo,by exact_mod_cast (show n < 2*N by omega),by exact_mod_cast hhi⟩)
    have hcard := hS.trans (Nat.cast_le (α := ℝ) |>.mpr hc')
    rw [Nat.cast_add,Nat.cast_one] at hcard
    linarith only [hcard]
  constructor
  · apply transfer (fun n => 2*N-n) (fun n hn => by have := mem_Icc.mp hn; omega)
    exact h (goldbachBrunData N) rfl rfl (fun _ hp => goldbachOmega_le_twinOmega_prime N hp)
      (fun _ hd => abs_goldbachBrunData_rem_le_two_pow N hd)
  · apply transfer (fun n => n+2) (fun n hn => by have := mem_Icc.mp hn; omega)
    have ht := h (twinSieveData N) (by simp [twinSieveData]) rfl (fun _ _ => le_rfl)
      (fun _ hd => abs_twinSieveData_rem_le N hd)
    simpa only [twinSieveData,Nat.floor_natCast,z] using ht

/-- Every sufficiently large even integer is the sum of two integers
greater than one, each a product of at most seven primes. -/
theorem eventually_even_sum_two_seven_factor_numbers :
    ∀ᶠ m : ℕ in atTop, Even m → ∃ a b : ℕ, a+b=m ∧ 2 ≤ a ∧ 2 ≤ b ∧
      a.primeFactorsList.length ≤ 7 ∧ b.primeFactorsList.length ≤ 7 := by
  obtain ⟨c,hc,H⟩ := brun_seven_factor_pair_counts
  obtain ⟨K,hK⟩ := eventually_atTop.mp H
  filter_upwards [eventually_ge_atTop (2*K+4)] with m hm
  rintro ⟨N,rfl⟩
  have hn : 2 ≤ N := by omega
  have hlog := Real.log_pos (show (1:ℝ)<2*N by exact_mod_cast (show 1<2*N by omega))
  have hn₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpos := (show 0 < c*N/(Real.log (2*N))^2 by positivity).trans_le (hK N (by omega)).1
  obtain ⟨n,hn'⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨hn'',hF,h₁,h₂⟩ := Finset.mem_filter.mp hn'
  have hbound := mem_Icc.mp hn''
  exact ⟨n,2*N-n,by omega,hbound.1,hF,h₁,h₂⟩

/-- Infinitely many pairs of integers exceeding one and differing by
two have at most seven prime factors on either side. -/
theorem infinite_seven_factor_pairs_gap_two :
    Set.Infinite {n : ℕ | 2 ≤ n ∧ n.primeFactorsList.length ≤ 7 ∧ (n+2).primeFactorsList.length ≤ 7} := by
  obtain ⟨c,hc,H⟩ := brun_seven_factor_pair_counts
  intro hfin
  let M := hfin.toFinset.card
  have hlim : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (by positivity : 0 < c/(2*((M:ℝ)+1)))
  obtain ⟨N,h,hlog,hN⟩ := (H.and ((hlim.eventually hsmall).and
    (hlim.eventually_gt_atTop 1))).exists
  have hpos := Real.log_pos hN
  have hl : (Real.log (2*N))^2 ≤ c/(2*((M:ℝ)+1))*(2*N) := by
    simpa only [Real.rpow_ofNat,Real.rpow_one,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*(N:ℝ))] using hlog
  have hbound : (M:ℝ)+1 ≤ c*N/(Real.log (2*N))^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hpos)]
    apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (M:ℝ)+1)).trans_eq
    field_simp
  have hcard : (almostPrimePairStarts N 7 (fun n => n+2)).card ≤ M := by
    refine Finset.card_le_card fun n hn => ?_
    obtain ⟨hmem,_,ha,hb⟩ := Finset.mem_filter.mp hn
    exact hfin.mem_toFinset.mpr ⟨(mem_Icc.mp hmem).1,ha,hb⟩
  have hfalse := hbound.trans (h.2.trans (Nat.cast_le.mpr hcard))
  linarith

end AnalyticNumberTheory.SieveMethods
