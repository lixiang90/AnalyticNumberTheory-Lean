import AnalyticNumberTheory.SieveMethods.BrunFactorialRemainder
import AnalyticNumberTheory.AnalyticTools.FactorialExponentialBound

/-! # The even first-failure series for Brun's lower sieve -/

noncomputable section

open Finset Real
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.SieveMethods
open Classical

private theorem even_term_le {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (2*u*(n : ℝ))*(2*u*(n : ℝ))^(2*n)/((2*n).factorial : ℝ) ≤
      2*Real.exp (-2)*(u^2 * Real.exp (2+2*u))^n := by
  have h := pow_self_div_factorial_le_two_exp (n := 2*n) (by omega)
  calc
    _ = ((2*n : ℕ) : ℝ)^(2*n)/((2*n).factorial : ℝ) * (u^2)^n * Real.exp (2*u*(n : ℝ)) := by
      rw [show 2*u*(n : ℝ) = ((2*n : ℕ) : ℝ)*u by push_cast; ring, mul_pow,pow_mul u]
      ring
    _ ≤ 2*Real.exp (((2*n : ℕ) : ℝ)-2)*(u^2)^n * Real.exp (2*u*(n : ℝ)) := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      push_cast
      have he : Real.exp (2*(n : ℝ)-2) * Real.exp (2*u*n) = Real.exp (-2) * Real.exp ((n : ℝ)*(2+2*u)) := by
        rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
      linear_combination 2*(u^2)^n*he

/-- At first capacity one the first rejected lengths are 2,4,6,....
If layer n has density mass at most 2un and reciprocal product at most
exp(2un), the relative loss is at most 2u²exp(2u)/(1−u²exp(2+2u)). -/
theorem brun_lower_remainder_even_layers (w : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hconv : u^2*Real.exp (2+2*u) < 1) (L : List ℕ) (hs : L.Pairwise (· > ·))
    (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) (hg₁ : ∀ p∈L, g p < 1)
    (hprod : ∀ i : ℕ, sieveWindowFactor L (fun p => w i ≤ (p : ℝ)) g ≤ Real.exp (2*u*((i+1 : ℕ) : ℝ)))
    (hmass : ∀ i : ℕ, sieveWindowMass L (fun p => w i ≤ (p : ℝ)) g ≤ 2*u*((i+1 : ℕ) : ℝ)) :
    rosserRemainder g (brunLayerAdmissible w (fun i : ℕ => 1+2*i)) false L ≤
      (L.map (fun p => 1-g p)).prod * (2*u^2*Real.exp (2*u)/(1-u^2*Real.exp (2+2*u))) := by
  let N := L.length+1
  let Q := u^2*Real.exp (2+2*u)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hV : 0 ≤ (L.map (fun p => 1-g p)).prod := List.prod_nonneg (by
    intro x hx; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx; exact sub_nonneg.mpr (hg₁ p hp).le)
  have h := brunLayer_remainder_le_factorials (range N) w (fun i : ℕ => 1+2*i) false
    (fun i => by simp) (fun i j h => by dsimp at h; omega) L hs
    (fun i hi => Finset.mem_range.mpr (by dsimp [N]; omega)) g hg hg₁
    (fun i => Real.exp (2*u*((i+1 : ℕ) : ℝ))) (fun i => 2*u*((i+1 : ℕ) : ℝ))
    (fun i _ => hprod i) (fun i _ => hmass i)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hV
  have hf (i : ℕ) : Real.exp (2*u*((i+1 : ℕ) : ℝ))*(2*u*((i+1 : ℕ) : ℝ))^(1+2*i+1) /
      ((1+2*i+1).factorial : ℝ) ≤ (2*Real.exp (-2)*Q)*Q^i := by
    rw [show 1+2*i+1=2*(i+1) by omega]
    exact (even_term_le hu (Nat.le_add_left 1 i)).trans_eq (by dsimp [Q]; rw [pow_succ]; ring)
  have hsum : ∑ i∈range N, Q^i ≤ 1/(1-Q) := by
    rw [le_div_iff₀ (sub_pos.mpr hconv)]
    have hh := geom_sum_mul Q N
    linarith [pow_nonneg hQ N]
  apply (Finset.sum_le_sum (fun i _ => hf i)).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*Real.exp (-2)*Q)).trans_eq
  have he : Real.exp (-2) * Real.exp (2+2*u) = Real.exp (2*u) := by rw [←Real.exp_add]; congr 1; ring
  dsimp only [Q]
  rw [← he]; ring

/-- The rational parameters q=777/1000 and u=253/1000 admit a genuine
dimension-two lower bound and keep the divisor-support exponent below
eight. The strict inequalities leave room for the prime-product error. -/
theorem brun_seven_factor_parameters :
    Real.exp (-(253/1000 : ℝ)) < 777/1000 ∧
      1 + 2*(777/1000 : ℝ)/(1-777/1000) < 8 ∧
      (253/1000 : ℝ)^2*Real.exp (2+2*(253/1000)) < 1 ∧
      2*(253/1000 : ℝ)^2*Real.exp (2*(253/1000))/(1-(253/1000 : ℝ)^2*Real.exp (2+2*(253/1000))) < 1 := by
  let u : ℝ := 253/1000
  have hlow := Real.sum_le_exp_of_nonneg (x := u) (by norm_num [u]) 5
  norm_num [Finset.sum_range_succ, Nat.factorial_succ,u] at hlow
  have hupp := Real.exp_bound' (x := 2*u) (by norm_num [u]) (by norm_num [u]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ,u] at hupp
  have htwo : Real.exp 2 < (27183/10000 : ℝ)^2 := by
    rw [show (2 : ℝ)=1+1 by norm_num, Real.exp_add, ← sq]
    gcongr
    linarith [Real.exp_one_lt_d9]
  have he : Real.exp (2+2*u) = Real.exp 2 * Real.exp (2*u) := Real.exp_add ..
  have hstar : u^2*(Real.exp (2+2*u)+2*Real.exp (2*u)) < 1 := by
    rw [he]
    have hob : Real.exp (2*u) ≤ 1659/1000 := by dsimp [u]; norm_num at hupp ⊢; linarith
    have hp := mul_le_mul htwo.le hob (Real.exp_pos _).le (by positivity)
    dsimp [u] at hp hob ⊢
    nlinarith only [hp,hob]
  have hconv : u^2 * Real.exp (2+2*u) < 1 := by nlinarith [mul_nonneg (sq_nonneg u) (Real.exp_pos (2*u)).le]
  refine ⟨?_,by norm_num,hconv,?_⟩
  · rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : 0 < (777/1000 : ℝ))]
    norm_num at hlow ⊢
    linarith
  · change 2*u^2*Real.exp (2*u)/(1-u^2*Real.exp (2+2*u)) < 1
    rw [div_lt_one (sub_pos.mpr hconv)]
    linarith only [hstar,show u^2*(Real.exp (2+2*u)+2*Real.exp (2*u))=u^2*Real.exp (2+2*u)+2*u^2*Real.exp (2*u) by ring]

end AnalyticNumberTheory.SieveMethods
