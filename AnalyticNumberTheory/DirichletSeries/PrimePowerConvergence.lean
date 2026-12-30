import AnalyticNumberTheory.DirichletSeries.EulerProductConvergence
import AnalyticNumberTheory.DirichletSeries.EulerProduct

/-! # Absolute convergence from the nonconstant terms of the Euler factors -/

noncomputable section
open Complex Nat
open scoped LSeries.notation
namespace AnalyticNumberTheory.DirichletSeries

/-- The sum of the absolute values of the positive-power terms of the
local Euler series. It is used together with convergence of that local series. -/
def primePowerMass (f : ℕ → ℂ) (s : ℂ) (p : ℕ) : ℝ :=
  ∑' k : ℕ, ‖LSeries.term f s (p^(k+1))‖

variable {f : ℕ → ℂ} {s : ℂ}

/-- Extract the positive powers of all primes from an absolutely convergent series. -/
theorem summable_primePowerTerms (hs : LSeriesSummable f s) :
    Summable (fun q : Nat.Primes × ℕ => ‖LSeries.term f s ((q.1:ℕ)^(q.2+1))‖) := by
  have hu : Summable (fun n => ‖LSeries.term f s n‖) := summable_norm_iff.mpr hs
  have hv := (hu.subtype (fun n => IsPrimePow n)).comp_injective Nat.Primes.prodNatEquiv.injective
  convert hv using 1
  funext q
  rcases q with ⟨p,k⟩
  simp only [Function.comp_apply,Nat.Primes.prodNatEquiv_apply]

/-- The total mass in the local factors, with each constant term omitted, is summable. -/
theorem summable_primePowerMass (hs : LSeriesSummable f s) :
    Summable (fun p : Nat.Primes => primePowerMass f s p) :=
  (summable_primePowerTerms hs).prod

/-- An individual Euler factor converges absolutely, including its constant term. -/
theorem summable_localTerms (hs : LSeriesSummable f s) {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => ‖LSeries.term f s (p^k)‖) :=
  (summable_nat_add_iff 1).mp ((summable_primePowerTerms hs).prod_factor ⟨p,hp⟩)

/-- Taking norms of Dirichlet terms preserves coprime multiplicativity. -/
theorem norm_term_coprime_mul (hm : ∀ {m n : ℕ}, m.Coprime n → f (m*n) = f m * f n)
    (s : ℂ) {m n : ℕ} (h : m.Coprime n) :
    ‖LSeries.term f s (m*n)‖ = ‖LSeries.term f s m‖ * ‖LSeries.term f s n‖ := by
  by_cases hm₀ : m = 0
  · simp [hm₀]
  by_cases hn₀ : n = 0
  · simp [hn₀]
  simp only [LSeries.norm_term_eq,ite_eq_right hm₀,ite_eq_right hn₀,
    ite_eq_right (mul_ne_zero hm₀ hn₀),hm h,norm_mul,Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

/-- For a multiplicative sequence the positive prime powers already detect
absolute convergence. Products of powers of distinct primes need no extra test. -/
theorem summable_of_primePowerTerms (h₁ : f 1 = 1)
    (hm : ∀ {m n : ℕ}, m.Coprime n → f (m*n) = f m * f n)
    (hs : Summable (fun q : Nat.Primes × ℕ => ‖LSeries.term f s ((q.1:ℕ)^(q.2+1))‖)) :
    LSeriesSummable f s := by
  let b := {p : ℕ | p.Prime}.indicator (primePowerMass f s)
  have hb : Summable b := summable_subtype_iff_indicator.mp hs.prod
  have hb₀ (p : ℕ) : 0 ≤ b p :=
    Set.indicator_nonneg (fun _ _ => tsum_nonneg fun _ => norm_nonneg _) _
  have ht : Summable (fun n => |‖LSeries.term f s n‖|) := by
    apply summable_of_local_euler_bounds (by simp) (by simp [h₁])
      (fun h => norm_term_coprime_mul hm s h) b hb₀ hb
    intro p hp
    simp only [abs_of_nonneg (norm_nonneg _)]
    have hl : Summable (fun k : ℕ => ‖LSeries.term f s (p^k)‖) :=
      (summable_nat_add_iff 1).mp (hs.prod_factor ⟨p,hp⟩)
    refine ⟨hl,?_⟩
    rw [hl.tsum_eq_zero_add,show b p = primePowerMass f s p from Set.indicator_of_mem hp _]
    simp [primePowerMass,h₁]
  simp only [abs_of_nonneg (norm_nonneg _)] at ht
  exact ht.of_norm

/-- Exact absolute convergence criterion for multiplicative arithmetic functions
in terms of the single double sum over prime powers. -/
theorem summable_iff_primePowerTerms {a : ArithmeticFunction ℂ} (ha : a.IsMultiplicative) :
    LSeriesSummable ↗a s ↔
      Summable (fun q : Nat.Primes × ℕ => ‖LSeries.term ↗a s ((q.1:ℕ)^(q.2+1))‖) :=
  ⟨summable_primePowerTerms,summable_of_primePowerTerms ha.1 ha.2⟩

/-- Equivalently, require absolute convergence of every local Euler factor
and summability over the primes of the resulting nonconstant masses. -/
theorem summable_iff_localTerms_and_primePowerMass {a : ArithmeticFunction ℂ}
    (ha : a.IsMultiplicative) :
    LSeriesSummable ↗a s ↔ (∀ p : Nat.Primes, Summable
        (fun k : ℕ => ‖LSeries.term ↗a s ((p:ℕ)^k)‖)) ∧
      Summable (fun p : Nat.Primes => primePowerMass ↗a s p) := by
  rw [summable_iff_primePowerTerms ha,summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  refine and_congr ?_ Iff.rfl
  exact forall_congr' fun p => summable_nat_add_iff
    (f := fun k : ℕ => ‖LSeries.term ↗a s ((p:ℕ)^k)‖) 1

end AnalyticNumberTheory.DirichletSeries
