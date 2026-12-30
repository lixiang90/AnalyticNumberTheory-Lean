import AnalyticNumberTheory.SieveMethods.CombinatorialSieve

/-! # Counting prime factors of the two members of a sifted pair -/

noncomputable section
open Finset
namespace AnalyticNumberTheory.SieveMethods

/-- A positive integer less than z^k with no prime divisor up to z
has fewer than k prime factors, counted with multiplicity. -/
theorem primeFactorsList_length_lt_of_coprime_primeProd {m k : ℕ} {z : ℝ}
    (hm : m ≠ 0) (hz : 1 ≤ z) (hsize : (m:ℝ) < z^k) (hc : m.Coprime (primeProd z)) :
    m.primeFactorsList.length < k := by
  have hlarge (p : ℕ) (hp : p ∈ m.primeFactorsList) : z ≤ (p:ℝ) := by
    have hpr := Nat.prime_of_mem_primeFactorsList hp
    apply le_of_not_ge
    intro h
    exact Nat.not_coprime_of_dvd_of_dvd hpr.one_lt (Nat.dvd_of_mem_primeFactorsList hp)
      ((prime_dvd_primeProd_iff hpr).mpr h) hc
  have hprod := List.prod_map_le_prod_map₀ (s := m.primeFactorsList)
    (fun _ => z) (fun p : ℕ => (p:ℝ)) (fun _ _ => zero_le_one.trans hz) hlarge
  have h₁ : z^m.primeFactorsList.length ≤ (m:ℝ) := by
    simpa only [List.map_const',List.prod_replicate,← Nat.cast_list_prod,Nat.prod_primeFactorsList hm] using hprod
  exact lt_of_not_ge fun h => (pow_le_pow_right₀ hz h).not_gt (h₁.trans_lt hsize)

/-- First entries n in [2,N] for which both n and F(n) exceed one and
each has at most r prime factors, with repetitions counted. -/
def almostPrimePairStarts (N r : ℕ) (F : ℕ → ℕ) : Finset ℕ :=
  (Icc 2 N).filter fun n => 2 ≤ F n ∧ n.primeFactorsList.length ≤ r ∧ (F n).primeFactorsList.length ≤ r

/-- A lower estimate on sifted products yields at least as many
almost-prime pairs, with a loss of at most one for the endpoint n=1.
No injectivity assumption on the product map is needed. -/
theorem siftedCount_le_almostPrimePairStarts_add_one (N r : ℕ) (F : ℕ → ℕ) {z : ℝ} (hz : 1 ≤ z)
    (hsize : ∀ n ∈ Icc 2 N, 2 ≤ F n ∧ (n:ℝ) < z^(r+1) ∧ (F n:ℝ) < z^(r+1)) :
    siftedCount ((Icc 1 N).image (fun n => n*F n)) primeProd z ≤
      (almostPrimePairStarts N r F).card + 1 := by
  let A := almostPrimePairStarts N r F
  let f := fun n => n*F n
  have hsub : (((Icc 1 N).image f).filter (fun n => n.Coprime (primeProd z))) ⊆
      insert (f 1) (A.image f) := by
    intro m hm
    obtain ⟨him,hcop⟩ := mem_filter.mp hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp him
    rcases eq_or_ne n 1 with rfl|hne
    · exact mem_insert_self ..
    have hn' : n ∈ Icc 2 N := mem_Icc.mpr (by have := mem_Icc.mp hn; omega)
    obtain ⟨hF,h₁,h₂⟩ := hsize n hn'
    obtain ⟨hc₁,hc₂⟩ := Nat.coprime_mul_iff_left.mp hcop
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨n,mem_filter.mpr ⟨hn',hF,
      Nat.le_of_lt_succ (primeFactorsList_length_lt_of_coprime_primeProd
        (by have := mem_Icc.mp hn; omega) hz h₁ hc₁),
      Nat.le_of_lt_succ (primeFactorsList_length_lt_of_coprime_primeProd (by omega) hz h₂ hc₂)⟩,rfl⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le ..).trans
    (Nat.add_le_add_right Finset.card_image_le 1))

end AnalyticNumberTheory.SieveMethods
