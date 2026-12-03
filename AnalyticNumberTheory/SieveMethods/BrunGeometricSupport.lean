import AnalyticNumberTheory.SieveMethods.BrunLayerWeights
import Mathlib.Data.List.Induction

/-! # The size of divisors in Brun's geometric layers -/

noncomputable section

open Real
namespace AnalyticNumberTheory.SieveMethods

/-- The successive cuts have logarithms q log z, q² log z, and so on. -/
def brunGeometricCutoff (z q : ℝ) (i : ℕ) : ℝ := Real.exp (Real.log z * q ^ (i+1))

private theorem below_cut_of_rank {L : List ℕ} (hs : L.Pairwise (· > ·)) (w : ℝ)
    (j : ℕ) (hj : j < L.length) (hc : brunLayerCount w L ≤ j) : (L[j] : ℝ) < w := by
  induction L generalizing j with
  | nil => simp at hj
  | cons p L ih =>
    have hpair := List.pairwise_cons.mp hs
    by_cases hp : w ≤ (p : ℝ)
    · cases j with
      | zero => simp [brunLayerCount, hp] at hc
      | succ j =>
        exact ih hpair.2 j (by simpa using hj) (by simpa [brunLayerCount,hp] using hc)
    · cases j with
      | zero => exact lt_of_not_ge hp
      | succ j =>
        have hj' : j < L.length := by simpa using hj
        have hlt : L[j] < p := hpair.1 _ (List.getElem_mem (by simpa using hj))
        exact (show (L[j] : ℝ) < p by exact_mod_cast hlt).trans (lt_of_not_ge hp)

private theorem paired_log_sum (L : List ℕ) {q A : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (hA : 0 ≤ A)
    (H : ∀ (j : ℕ) (hj : j < L.length), Real.log (L[j] : ℝ) ≤ A * q ^ (j / 2)) :
    (L.map (fun p : ℕ => Real.log (p : ℝ))).sum ≤ 2*A/(1-q) := by
  induction L using List.twoStepInduction generalizing A with
  | nil => simp; positivity
  | singleton p =>
    have h := H 0 (by simp)
    simp at h ⊢
    apply h.trans
    rw [le_div_iff₀ (sub_pos.mpr hq₁)]
    nlinarith [mul_nonneg hA hq]
  | cons_cons p r L ih _ =>
    have hp := H 0 (by simp)
    have hr := H 1 (by simp)
    simp at hp hr
    have htail := ih (A := A*q) (mul_nonneg hA hq) (fun j hj => by
      have h := H (j+2) (by simp; omega)
      simpa [show (j+2)/2 = j/2+1 by omega, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h)
    simp only [List.map_cons,List.sum_cons]
    apply (add_le_add hp (add_le_add hr htail)).trans
    field_simp [sub_pos.mpr hq₁]
    <;> ring_nf
    <;> linarith

private theorem initial_log_sum (L : List ℕ) (A : ℝ) (H : ∀ p∈L, Real.log (p : ℝ) ≤ A) :
    (L.map (fun p : ℕ => Real.log (p : ℝ))).sum ≤ (L.length : ℝ) * A := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h := add_le_add (H p (by simp)) (ih (fun t ht => H t (by simp [ht])))
    simpa [add_mul, add_comm, add_left_comm, add_assoc] using h

private theorem log_list_product (L : List ℕ) (hp : ∀ p∈L, 0 < p) :
    Real.log (L.prod : ℝ) = (L.map (fun p : ℕ => Real.log (p : ℝ))).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (hp p (by simp)).ne'
    have hL : (L.prod : ℝ) ≠ 0 := by
      exact_mod_cast (show L.prod ≠ 0 from List.prod_ne_zero (fun h => (hp 0 (by simp [h])).false))
    simp only [List.prod_cons, Nat.cast_mul, Real.log_mul hp' hL, List.map_cons, List.sum_cons]
    rw [ih (fun t ht => hp t (by simp [ht]))]

/-- If the i-th layer admits at most r+2i primes, the sieving divisor is
bounded by z^(r+2q/(1−q)). The exponent is independent of how many
small-prime layers are used. -/
theorem brunGeometric_divisor_le {z q : ℝ} {r d : ℕ} (hz : 1 ≤ z) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hd : Squarefree d) (hprime : ∀ p ∈ descPrimeList d, (p : ℝ) ≤ z)
    (hcap : brunLayerAdmissible (brunGeometricCutoff z q) (fun i : ℕ => r+2*i) (descPrimeList d)) :
    (d : ℝ) ≤ z ^ ((r : ℝ) + 2*q/(1-q)) := by
  let L := descPrimeList d
  let A := Real.log z
  have hA : 0 ≤ A := Real.log_nonneg hz
  have hp (p : ℕ) (h : p ∈ L) : 0 < p := (prime_of_mem_descPrimeList h).pos
  have hhead := initial_log_sum (L.take r) A (fun p h => Real.log_le_log (by exact_mod_cast hp p (List.mem_of_mem_take h))
    (hprime p (List.mem_of_mem_take h)))
  have hhead' : ((L.take r).map (fun p : ℕ => Real.log (p : ℝ))).sum ≤ (r : ℝ)*A := hhead.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show (L.take r).length ≤ r by simp)) hA)
  have ht := paired_log_sum (L.drop r) hq hq₁ (mul_nonneg hA hq) (fun j hj => by
    have hlen : r+j < L.length := by simp at hj; omega
    let i := j/2
    have hc := hcap i
    have hr := below_cut_of_rank (descPrimeList_pairwise_gt d) (brunGeometricCutoff z q i) (r+j) hlen
      (hc.trans (by dsimp [i]; omega))
    have hpos : 0 < (L[r+j] : ℝ) := by exact_mod_cast hp _ (List.getElem_mem hlen)
    have hlog := ((Real.log_lt_iff_lt_exp hpos).mpr hr).le
    simpa [L, i, brunGeometricCutoff, A, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hlog)
  have hprod : L.prod = d := prod_descPrimeList_of_squarefree hd
  have hlogd : Real.log (d : ℝ) ≤ ((r : ℝ)+2*q/(1-q))*A := by
    rw [← hprod, log_list_product L hp, ← List.take_append_drop r L, List.map_append, List.sum_append]
    exact (add_le_add hhead' ht).trans_eq (by ring)
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hz)]
  exact (Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero)).mp (by simpa [A,mul_comm] using hlogd)

end AnalyticNumberTheory.SieveMethods
