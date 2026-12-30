import AnalyticNumberTheory.SieveMethods.CombinatorialSieve
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Harmonic sums after sieving and a finite Mertens bound -/

noncomputable section
open Finset
namespace AnalyticNumberTheory.SieveMethods

/-- The sum of 1/n for positive n ≤ N coprime to D. -/
def siftedHarmonic (N D : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime D), (n : ℝ)⁻¹

/-- Sieving out the multiples of p removes at most 1/p of the harmonic
weight, even if p is already among the factors of D. -/
theorem siftedHarmonic_mul_prime_le (N D : ℕ) {p : ℕ} (hp : p.Prime) :
    (1 - (p:ℝ)⁻¹) * siftedHarmonic N D ≤ siftedHarmonic N (p*D) := by
  let S := (Icc 1 N).filter (fun n => n.Coprime D)
  have hsub : S.filter (fun n => p ∣ n) ⊆ S.image (fun n => p*n) := by
    intro n hn
    obtain ⟨hn,k,rfl⟩ := mem_filter.mp hn
    obtain ⟨hk,hc⟩ := mem_filter.mp hn
    obtain ⟨hpos,hle⟩ := mem_Icc.mp hk
    have hd : k ∣ p*k := dvd_mul_left _ _
    refine mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,hc.coprime_dvd_left hd⟩,rfl⟩
    · by_contra! h
      have : k = 0 := by omega
      simp [this] at hpos
    · exact (Nat.le_of_dvd hpos hd).trans hle
  have hm : (∑ n ∈ S.filter (fun n => p ∣ n), (n:ℝ)⁻¹) ≤ (p:ℝ)⁻¹ * siftedHarmonic N D := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)).trans ?_
    rw [sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    unfold siftedHarmonic
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl (fun n _ => by rw [Nat.cast_mul,mul_inv]))
  have he : S.filter (fun n => ¬p ∣ n) =
      (Icc 1 N).filter (fun n => n.Coprime (p*D)) := by
    ext n
    simp only [S,mem_filter,Nat.coprime_mul_iff_right,← hp.coprime_iff_not_dvd]
    rw [@Nat.coprime_comm p n]
    tauto
  have ht : (∑ n ∈ S.filter (fun n => p ∣ n), (n:ℝ)⁻¹) +
      siftedHarmonic N (p*D) = siftedHarmonic N D := by
    have h := sum_filter_add_sum_filter_not S (fun n => p ∣ n) (fun n => (n:ℝ)⁻¹)
    rw [he] at h
    exact h
  linarith only [hm,ht]

/-- A harmonic sum over survivors is bounded below by the original
harmonic sum times the product of the local survival factors. -/
theorem harmonic_mul_prod_le_siftedHarmonic (N : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (harmonic N:ℝ) * (∏ p ∈ P, (1 - (p:ℝ)⁻¹)) ≤ siftedHarmonic N (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty =>
    simp [siftedHarmonic,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv]
  | @insert p P hp ih =>
    have hpr := hP p (mem_insert_self _ _)
    have hp' : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
    have h0 : 0 ≤ 1 - (p:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp'.le)
    rw [prod_insert hp,prod_insert hp,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (ih fun q hq => hP q (mem_insert_of_mem hq)) h0).trans
      (siftedHarmonic_mul_prime_le _ _ hpr)

/-- The finite Euler product through z is at most 1/log z. This uses
only a harmonic sum and sieving by one prime at a time. -/
theorem prime_survival_prod_le_inv_log {z : ℝ} (hz : 1 < z) :
    (∏ p ∈ primeFinset z, (1 - (p:ℝ)⁻¹)) ≤ (Real.log z)⁻¹ := by
  have hz₀ : 0 < z := by linarith
  have hz₁ : 1 ≤ ⌊z⌋₊ := (Nat.le_floor_iff hz₀.le).mpr (by simpa using hz.le)
  have he : (Icc 1 ⌊z⌋₊).filter (fun n => n.Coprime (primeProd z)) = {1} := by
    ext n
    rw [mem_filter,mem_singleton,mem_Icc]
    constructor
    · rintro ⟨⟨hn,hnz⟩,hc⟩
      by_contra hn1
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn1
      apply hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hd)
      exact (prime_dvd_primeProd_iff hp).mpr ((Nat.le_floor_iff hz₀.le).mp
        ((Nat.le_of_dvd hn hd).trans hnz))
    · rintro rfl
      simp [hz₁]
  have H := harmonic_mul_prod_le_siftedHarmonic ⌊z⌋₊ (primeFinset z)
    (fun _ hp => (mem_primeFinset_iff.mp hp).1)
  change _ ≤ siftedHarmonic _ (primeProd z) at H
  rw [siftedHarmonic,he,sum_singleton,Nat.cast_one,inv_one] at H
  have hl : Real.log z ≤ (harmonic ⌊z⌋₊:ℝ) := by
    apply le_trans _ (log_add_one_le_harmonic _)
    apply Real.log_le_log hz₀
    simpa using (Nat.lt_floor_add_one z).le
  rw [← one_div,le_div_iff₀ (Real.log_pos hz),mul_comm]
  refine (mul_le_mul_of_nonneg_right hl (prod_nonneg fun p hp => ?_)).trans H
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast
    (mem_primeFinset_iff.mp hp).1.one_lt.le))

end AnalyticNumberTheory.SieveMethods
