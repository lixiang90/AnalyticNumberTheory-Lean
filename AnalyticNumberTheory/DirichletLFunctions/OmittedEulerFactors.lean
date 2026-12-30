import AnalyticNumberTheory.DirichletLFunctions.Characters
import AnalyticNumberTheory.DirichletLFunctions.FunctionalEquation
import AnalyticNumberTheory.DirichletSeries.EulerProduct

/-! # Euler products with primes dividing the modulus omitted -/

noncomputable section
open AnalyticNumberTheory.DirichletSeries
namespace AnalyticNumberTheory.DirichletLFunctions

/-- The L-function of the primitive character inducing χ. -/
def inducingLFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ→ℂ :=
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  χ.primitiveCharacter.LFunction

/-- Inducing a primitive character to a higher level leaves its underlying L-function unchanged. -/
theorem inducingLFunction_changeLevel {q d : ℕ} [NeZero q] [NeZero d] (hd : d∣q)
    {ψ : DirichletCharacter ℂ d} (hψ : ψ.IsPrimitive) :
    inducingLFunction (ψ.changeLevel hd)=ψ.LFunction := by
  let χ := ψ.changeLevel hd
  have hc : χ.conductor=d := conductor_changeLevel_of_isPrimitive hd hψ
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hψ' : χ.primitiveCharacter.changeLevel (dvd_of_eq hc)=ψ := by
    apply DirichletCharacter.changeLevel_injective hd
    rw [←DirichletCharacter.changeLevel_trans,χ.changeLevel_primitiveCharacter]
  have tr {l m : ℕ} [NeZero l] [NeZero m] (hm : l=m) (α : DirichletCharacter ℂ l) :
      (α.changeLevel (dvd_of_eq hm)).LFunction=α.LFunction := by
    subst m
    rw [DirichletCharacter.changeLevel_self]
  change χ.primitiveCharacter.LFunction=ψ.LFunction
  rw [←tr hc χ.primitiveCharacter,hψ']

variable {q : ℕ} {s : ℂ}

/-- At primes dividing the modulus the character vanishes, and at all
other primes it agrees with the inducing primitive character. -/
theorem character_prime_by_level (χ : DirichletCharacter ℂ q) (p : Nat.Primes) :
    χ p = if p.val ∣ q then 0 else χ.primitiveCharacter p := by
  rw [induced_factorization_nat,principalChar_apply_nat]
  by_cases hp : p.val ∣ q <;> simp [p.prop.coprime_iff_not_dvd,hp]

private theorem omit_primes_dvd {g : Nat.Primes → ℂ} {a : ℂ}
    (h : HasProd g a) (he : ∀ p : Nat.Primes, p.val ∣ q → g p = 1) :
    HasProd (fun p : {p : Nat.Primes // ¬ p.val ∣ q} => g p.val) a := by
  have hs : Function.mulSupport g ⊆ {p : Nat.Primes | ¬ p.val ∣ q} :=
    fun p hp hd => hp (he p hd)
  exact (hasProd_subtype_iff_of_mulSupport_subset hs).mpr h

variable [NeZero q]

/-- Removing the factors at primes dividing q from the full product for
L(s,χ) leaves exactly the factors for the inducing character away from q. -/
theorem LFunction_eulerProduct_away (χ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    HasProd (fun p : {p : Nat.Primes // ¬ p.val ∣ q} =>
      (1 - χ.primitiveCharacter p.val * (p.val : ℂ)^(-s))⁻¹) (χ.LFunction s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h := omit_primes_dvd (q := q) (dirichletLSeries_eulerProduct_hasProd χ hs)
    (fun p hp => by simp [character_prime_by_level χ p,hp])
  simpa only [fun p : {p : Nat.Primes // ¬ p.val ∣ q} =>
    (character_prime_by_level χ p.val).trans (ite_eq_right p.property)] using h

/-- The reciprocal product over the same set of primes, without inversion
of each individual factor. -/
theorem inv_LFunction_eulerProduct_away (χ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    HasProd (fun p : {p : Nat.Primes // ¬ p.val ∣ q} =>
      1 - χ.primitiveCharacter p.val * (p.val : ℂ)^(-s)) (χ.LFunction s)⁻¹ := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h := omit_primes_dvd (q := q) (inv_dirichletLSeries_eulerProduct_hasProd χ hs)
    (fun p hp => by simp [character_prime_by_level χ p,hp])
  simpa only [fun p : {p : Nat.Primes // ¬ p.val ∣ q} =>
    (character_prime_by_level χ p.val).trans (ite_eq_right p.property)] using h

/-- For the principal character, omitting primes dividing q from the zeta
Euler product gives its L-function. -/
theorem principal_eulerProduct_away (q : ℕ) [NeZero q] (hs : 1 < s.re) :
    HasProd (fun p : {p : Nat.Primes // ¬ p.val ∣ q} =>
      (1 - (p.val : ℂ)^(-s))⁻¹) ((principalChar q).LFunction s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ hs]
  have h := omit_primes_dvd (q := q) (dirichletLSeries_eulerProduct_hasProd (principalChar q) hs)
    (fun p hp => by simp [principalChar_apply_nat,p.prop.coprime_iff_not_dvd,hp])
  have he (p : {p : Nat.Primes // ¬ p.val ∣ q}) : principalChar q p.val = 1 := by
    rw [principalChar_apply_nat,ite_eq_left (p.val.prop.coprime_iff_not_dvd.mpr p.property)]
  simpa only [he,one_mul] using h

/-- The exact finite correction when passing from the primitive character
to its induction modulo q. This identity also holds outside absolute convergence. -/
theorem LFunction_eq_primitive_mul_level_factors (χ : DirichletCharacter ℂ q)
    (h : χ ≠ 1 ∨ s ≠ 1) :
    χ.LFunction s = inducingLFunction χ s *
      ∏ p ∈ q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ)^(-s)) := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have he : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := h.imp_left fun hn he =>
    hn (χ.changeLevel_primitiveCharacter.symm.trans
      ((DirichletCharacter.changeLevel_eq_one_iff χ.conductor_dvd_level).mpr he))
  have hh := LFunction_changeLevel_eq χ.conductor_dvd_level χ.primitiveCharacter he
  rw [χ.changeLevel_primitiveCharacter] at hh
  exact hh

/-- Only primes dividing the modulus but not the conductor contribute.
Raising the exponent of an existing conductor prime has no effect. -/
theorem LFunction_eq_primitive_mul_new_primes (χ : DirichletCharacter ℂ q)
    (h : χ ≠ 1 ∨ s ≠ 1) :
    χ.LFunction s = inducingLFunction χ s *
      ∏ p ∈ q.primeFactors \ χ.conductor.primeFactors,
        (1 - χ.primitiveCharacter p * (p : ℂ)^(-s)) := by
  rw [LFunction_eq_primitive_mul_level_factors χ h]
  congr 1
  symm
  apply Finset.prod_subset Finset.sdiff_subset
  intro p hp hnew
  have hpc : p ∈ χ.conductor.primeFactors := by
    by_contra hpc
    exact hnew (Finset.mem_sdiff.mpr ⟨hp,hpc⟩)
  have hzero : χ.primitiveCharacter p = 0 := by
    rw [← Int.cast_natCast p,χ.primitiveCharacter.apply_eq_zero_iff]
    exact mt Nat.isCoprime_iff_coprime.mp
      (fun hc => (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp hc
        (Nat.dvd_of_mem_primeFactors hpc))
  rw [hzero,zero_mul,sub_zero]

end AnalyticNumberTheory.DirichletLFunctions
