import AnalyticNumberTheory.SieveMethods.PureBrunErrors

/-! # Choosing the parity of the pure Brun sieve at an arbitrary order -/

noncomputable section
open Finset Real
namespace AnalyticNumberTheory.SieveMethods

/-- At any positive order k with log(1/V) ≤ k+1, two adjacent truncations
bound the absolute sieve error by the k-th exponential term and the
arithmetic error through order k. Either parity of k is allowed. -/
theorem brun_pure_abs_sub_le_of_order (s : SieveData) (z : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hL : Real.log ((s.eulerProd z)⁻¹) ≤ (k:ℝ)+1) :
    |(siftedCount s.A s.prodPrimes z : ℝ)-s.X*s.eulerProd z| ≤
      |s.X| * Real.log ((s.eulerProd z)⁻¹)^k/(k.factorial:ℝ) +
      ∑ d∈(s.prodPrimes z).divisors with d.primeFactors.card ≤ k, |s.rem d| := by
  rcases Nat.even_or_odd k with he|ho
  · obtain ⟨m,hm⟩ := he
    rw [show k = 2*m by omega] at hL ⊢
    push_cast at hL
    exact brun_pure_abs_sub_le s z (by omega) hL
  obtain ⟨m,rfl⟩ := ho
  let L := Real.log ((s.eulerProd z)⁻¹)
  have hL₀ : 0 ≤ L := by
    dsimp [L]
    rw [Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos (s.eulerProd_pos z).le (s.eulerProd_le_one z))
  have hratio : |s.X| * L^(2*m+2)/((2*m+2).factorial:ℝ) ≤
      |s.X| * L^(2*m+1)/((2*m+1).factorial:ℝ) := by
    let k := 2*m+1
    change |s.X| * L^(k+1)/((k+1).factorial:ℝ) ≤ |s.X| * L^k/(k.factorial:ℝ)
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hp : 0 < (k.factorial:ℝ) := by positivity
    calc
      _ = (|s.X| * L^k/(k.factorial:ℝ)) * (L/((k:ℝ)+1)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hL)
  have hsub : (∑ d∈(s.prodPrimes z).divisors with d.primeFactors.card ≤ 2*m, |s.rem d|) ≤
      ∑ d∈(s.prodPrimes z).divisors with d.primeFactors.card ≤ 2*m+1, |s.rem d| := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => abs_nonneg _)
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1,(mem_filter.mp hd).2.trans (Nat.le_succ _)⟩
  dsimp only [L] at hratio
  rw [abs_le]
  exact ⟨by linarith only [brun_pure_lower s z m,hratio],
    by linarith only [brun_pure_upper s z m,hsub]⟩

/-- If log(1/V) ≤ λk with λ > 0, the relative main-term cost of
order k is at most (λ exp(1+λ))^k. -/
theorem brun_pure_relative_error_le (s : SieveData) (z : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {u : ℝ} (hu : 0 < u) (hL : Real.log ((s.eulerProd z)⁻¹) ≤ u*k) :
    |s.X| * Real.log ((s.eulerProd z)⁻¹)^k/(k.factorial:ℝ) ≤
      |s.X| * s.eulerProd z*(u*Real.exp (1+u))^k := by
  have hk₀ : (0:ℝ)<k := by exact_mod_cast (show 0 < k by omega)
  have hL₀ : 0 ≤ Real.log ((s.eulerProd z)⁻¹) := by
    rw [Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos (s.eulerProd_pos z).le (s.eulerProd_le_one z))
  have h₁ : Real.exp 1*Real.log ((s.eulerProd z)⁻¹)/(k:ℝ) ≤ Real.exp 1*u := by
    rw [div_le_iff₀ hk₀,mul_assoc]
    exact mul_le_mul_of_nonneg_left hL (Real.exp_pos _).le
  have hV := s.eulerProd_pos z
  have h₂ : 1 ≤ s.eulerProd z*(Real.exp u)^k := by
    have h := Real.exp_le_exp.mpr hL
    rw [Real.exp_log (inv_pos.mpr hV),mul_comm u,Real.exp_nat_mul] at h
    exact (inv_le_iff_one_le_mul₀' hV).mp h
  calc
    _ ≤ _ := (brun_pure_factorial_le_exp_bound s z hk).1
    _ ≤ |s.X| * (Real.exp 1*u)^k := by gcongr
    _ ≤ |s.X| * (Real.exp 1*u)^k*(s.eulerProd z*(Real.exp u)^k) :=
      le_mul_of_one_le_right (by positivity) h₂
    _ = _ := by rw [Real.exp_add]; simp only [mul_pow]; ring

/-- A finite pure sieve estimate in terms of the singleton masses.
It applies at every permitted truncation order and requires no
limit hypothesis on the family of sieves. -/
theorem brun_pure_order_bound (s : SieveData) (z : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) (hL : Real.log ((s.eulerProd z)⁻¹) ≤ u*k)
    (hr : ∀ d ∈ (s.prodPrimes z).divisors, |s.rem d| ≤ s.omega d) :
    |(siftedCount s.A s.prodPrimes z : ℝ)-s.X*s.eulerProd z| ≤
      |s.X| * s.eulerProd z*(u*Real.exp (1+u))^k + (1+∑ p∈(s.prodPrimes z).primeFactors,s.omega p)^k := by
  have hL' : Real.log ((s.eulerProd z)⁻¹) ≤ (k:ℝ)+1 :=
    hL.trans ((mul_le_of_le_one_left (Nat.cast_nonneg _) hu₁).trans (by linarith))
  exact (brun_pure_abs_sub_le_of_order s z hk hL').trans
    (add_le_add (brun_pure_relative_error_le s z hk hu hL) (sum_abs_pure_brun_rem_le s z k hr))

end AnalyticNumberTheory.SieveMethods
