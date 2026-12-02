import AnalyticNumberTheory.DirichletLFunctions.LevelEulerZeroOrders

/-! # The zero of a principal Dirichlet L-function at the origin

Each distinct prime dividing the level gives one simple zero. The
product of the local slopes and ζ(0) gives the first nonzero coefficient.
-/

noncomputable section

open Complex Filter Finset
open scoped Topology Classical
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.DirichletLFunctions

/-- The principal L-function modulo q has order ω(q) at zero, including order zero at level one. -/
theorem analyticOrderAt_principalLFunction_zero (q : ℕ) [NeZero q] :
    analyticOrderAt (1 : DirichletCharacter ℂ q).LFunction 0 = (q.primeFactors.card : ℕ∞) := by
  have h := analyticOrderAt_LFunction_changeLevel (one_dvd q) (1 : DirichletCharacter ℂ 1)
    (s := 0) (.inr zero_ne_one)
  have hz : analyticOrderAt riemannZeta 0 = 0 := analyticOrderAt_eq_zero.mpr
    (.inr (by rw [riemannZeta_zero]; norm_num))
  have hset : levelEulerZeroPrimes (1 : DirichletCharacter ℂ 1) q 0 = q.primeFactors := by
    apply filter_true_of_mem
    intro p _
    rw [Complex.cpow_zero, Subsingleton.elim (p : ZMod 1) 1, map_one]
  simpa only [DirichletCharacter.changeLevel_one, DirichletCharacter.LFunction_modOne_eq,
    hset, hz, zero_add] using h

/-- After removing s^ω(q), the limit at zero is −(1/2) times the product of log p over the distinct prime divisors of q. -/
theorem tendsto_principalLFunction_div_origin (q : ℕ) [NeZero q] :
    Tendsto (fun s : ℂ => (1 : DirichletCharacter ℂ q).LFunction s/s^q.primeFactors.card)
      (𝓝[≠] 0) (𝓝 ((-1/2 : ℂ)*∏ p ∈ q.primeFactors, (Real.log p : ℂ))) := by
  have hlocal (p : ℕ) (hp : p ∈ q.primeFactors) :
      Tendsto (fun s : ℂ => localEulerFactor p 1 s/s) (𝓝[≠] 0) (𝓝 (Real.log p : ℂ)) := by
    have he : localEulerFactor p 1 0 = 0 := by simp [localEulerFactor]
    have hd := hasDerivAt_localEulerFactor_at_zero (Nat.prime_of_mem_primeFactors hp).one_lt he
    exact (hasDerivAt_iff_tendsto_slope.mp hd).congr fun s => by
      simp [slope_def_module, smul_eq_mul, he, div_eq_mul_inv, mul_comm]
  have hζ := (differentiableAt_riemannZeta zero_ne_one).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [riemannZeta_zero] at hζ
  have hprod := tendsto_finsetProd q.primeFactors hlocal
  apply (hζ.mul hprod).congr'
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (zero_ne_one : (0 : ℂ) ≠ 1))] with s (hs : s ≠ 1)
  rw [LFunction_one_eq_mul_riemannZeta hs]
  simp only [Pi.mul_apply, localEulerFactor, one_mul, Finset.prod_div_distrib, Finset.prod_const]
  ring

example : analyticOrderAt (1 : DirichletCharacter ℂ 6).LFunction 0 = 2 := by
  rw [analyticOrderAt_principalLFunction_zero]
  have : (6 : ℕ).primeFactors.card = 2 := by
    rw [show (6 : ℕ)=2*3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    decide
  rw [this]
  rfl

end AnalyticNumberTheory.DirichletLFunctions
