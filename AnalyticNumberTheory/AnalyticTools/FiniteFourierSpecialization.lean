module

public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Group.AddChar
import Mathlib.Tactic

/-! # Additive-character evaluation of a group algebra

Specializing the coefficient ring and sending a group basis element to an
additive character turns convolution into multiplication. On a finite group
the specialization is a finite Fourier sum.
-/

public noncomputable section

open Finset

namespace AnalyticNumberTheory.AnalyticTools

variable {G R S : Type*} [AddCommMonoid G] [CommSemiring R] [CommSemiring S]

/-- The ring homomorphism evaluating group basis vectors at an additive character. -/
@[expose]
def finiteFourierEval (φ : R →+* S) (ψ : AddChar G S) : AddMonoidAlgebra R G →+* S :=
  AddMonoidAlgebra.liftNCRingHom φ ψ.toMonoidHom (fun _ _ => Commute.all ..)

/-- A single group basis vector acquires its character value. -/
theorem finiteFourierEval_single (φ : R →+* S) (ψ : AddChar G S) (g : G) (r : R) :
    finiteFourierEval φ ψ (AddMonoidAlgebra.single g r) = φ r * ψ g := by
  simp [finiteFourierEval]

/-- Multiplication under convolution becomes ordinary multiplication upon character evaluation. -/
theorem finiteFourierEval_mul (φ : R →+* S) (ψ : AddChar G S) (f g : AddMonoidAlgebra R G) :
    finiteFourierEval φ ψ (f*g) = finiteFourierEval φ ψ f * finiteFourierEval φ ψ g :=
  map_mul ..

/-- On a finite group the specialization sums the coefficients against the character. -/
theorem finiteFourierEval_eq_sum [Fintype G] (φ : R →+* S) (ψ : AddChar G S) (f : AddMonoidAlgebra R G) :
    finiteFourierEval φ ψ f = ∑ g : G, φ (f.coeff g) * ψ g := by
  classical
  have h : (∑ g : G, AddMonoidAlgebra.single g (f.coeff g)) = f := by
    calc
      _ = f.coeff.sum AddMonoidAlgebra.single :=
        (Finsupp.sum_fintype f.coeff AddMonoidAlgebra.single (fun g => AddMonoidAlgebra.single_zero g)).symm
      _ = f := AddMonoidAlgebra.sum_coeff_single f
  conv_lhs => rw [← h]
  simp only [map_sum, finiteFourierEval_single]

/-- Fourier specialization sends products of formal linear factors to corresponding character products. -/
theorem finiteFourierEval_prod_sub {T U : Type*} [CommRing T] [CommRing U] (φ : T →+* U)
    (ψ : AddChar G U) (t : Finset G) (x : T) :
    finiteFourierEval φ ψ (∏ g ∈ t, (AddMonoidAlgebra.single 0 x - AddMonoidAlgebra.single g 1)) =
      ∏ g ∈ t, (φ x - ψ g) := by
  simp only [map_prod, map_sub, finiteFourierEval_single, AddChar.map_zero_eq_one, map_one, mul_one, one_mul]

end AnalyticNumberTheory.AnalyticTools
