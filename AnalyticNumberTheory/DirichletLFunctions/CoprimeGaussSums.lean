import AnalyticNumberTheory.DirichletLFunctions.CoprimeCharacterFactors
import AnalyticNumberTheory.DirichletLFunctions.GaussSums

/-! # Gauss sums of products at coprime levels

The parametrization t = nx + my splits the additive phase. For arbitrary
periodic coefficients this yields a rescaled product of Fourier coefficients.
For Dirichlet characters the rescalings contribute precisely χ(n)ψ(m).
-/

noncomputable section

open Finset
open scoped Classical

namespace AnalyticNumberTheory.DirichletLFunctions

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- A complete Fourier sum on a product of coprime moduli splits into two
complete sums. The local arguments are multiplied by the complementary modulus. -/
theorem fourierSum_coprime_rescaled (h : m.Coprime n) (f : ZMod m → ℂ) (g : ZMod n → ℂ) (a : ℤ) :
    ∑ t : ZMod (m*n), f (t.val:ZMod m) * g (t.val:ZMod n) * ZMod.stdAddChar ((a:ZMod (m*n))*t) =
      (∑ x : ZMod m, f ((n:ZMod m)*x) * ZMod.stdAddChar ((a:ZMod m)*x)) *
      (∑ y : ZMod n, g ((m:ZMod n)*y) * ZMod.stdAddChar ((a:ZMod n)*y)) := by
  let C (z : ZMod m × ZMod n) : ZMod (m*n) := ((n*z.1.val + m*z.2.val : ℕ) : ZMod (m*n))
  have hm (z : ZMod m × ZMod n) : ((C z).val : ZMod m) = (n:ZMod m)*z.1 := by
    rw [ZMod.natCast_val]
    change ZMod.castHom (Nat.dvd_mul_right m n) (ZMod m) ((n*z.1.val + m*z.2.val : ℕ) : ZMod (m*n)) = _
    rw [map_natCast]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_mul, add_zero]
  have hn (z : ZMod m × ZMod n) : ((C z).val : ZMod n) = (m:ZMod n)*z.2 := by
    rw [ZMod.natCast_val]
    change ZMod.castHom (Nat.dvd_mul_left n m) (ZMod n) ((n*z.1.val + m*z.2.val : ℕ) : ZMod (m*n)) = _
    rw [map_natCast]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_mul, zero_add]
  have hC : Function.Injective C := by
    intro x y he
    apply Prod.ext
    · apply ((ZMod.isUnit_iff_coprime n m).mpr h.symm).mul_right_inj.mp
      rw [← hm, ← hm, he]
    · apply ((ZMod.isUnit_iff_coprime m n).mpr h).mul_right_inj.mp
      rw [← hn, ← hn, he]
  let E := Equiv.ofBijective C ((Fintype.bijective_iff_injective_and_card C).mpr
    ⟨hC, by simp [Fintype.card_prod, ZMod.card]⟩)
  have hphase (x : ZMod m) (y : ZMod n) :
      ZMod.stdAddChar ((a:ZMod (m*n))*C (x,y)) =
        ZMod.stdAddChar ((a:ZMod m)*x) * ZMod.stdAddChar ((a:ZMod n)*y) := by
    have h₁ : ((a * ((n*x.val+m*y.val:ℕ):ℤ) : ℤ) : ZMod (m*n)) = (a:ZMod (m*n))*C (x,y) := by
      simp only [C, Int.cast_mul, Int.cast_natCast]
    have h₂ : ((a * (x.val:ℤ) : ℤ) : ZMod m) = (a:ZMod m)*x := by simp
    have h₃ : ((a * (y.val:ℤ) : ℤ) : ZMod n) = (a:ZMod n)*y := by simp
    rw [← h₁, ← h₂, ← h₃, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
      ZMod.stdAddChar_coe, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [show (m:ℂ) ≠ 0 by exact_mod_cast NeZero.ne m, show (n:ℂ) ≠ 0 by exact_mod_cast NeZero.ne n]
  let W (t : ZMod (m*n)) := f (t.val:ZMod m) * g (t.val:ZMod n) * ZMod.stdAddChar ((a:ZMod (m*n))*t)
  change (∑ t, W t) = _
  rw [← E.sum_comp W, Fintype.sum_prod_type, Fintype.sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change f ((C (x,y)).val:ZMod m) * g ((C (x,y)).val:ZMod n) * ZMod.stdAddChar ((a:ZMod (m*n))*C (x,y)) = _
  rw [hm, hn, hphase]
  ring

/-- Gauss sums at coprime moduli factor with twists χ(n) and ψ(m), at every
integer frequency and for arbitrary local characters. -/
theorem gaussSum_characterProduct (h : m.Coprime n) (χ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ n) (a : ℤ) :
    gaussSum (characterProduct ℂ m n (χ,ψ)) a =
      χ n * ψ m * gaussSum χ a * gaussSum ψ a := by
  have hterm (t : ZMod (m*n)) : characterProduct ℂ m n (χ,ψ) t = χ (t.val:ZMod m)*ψ (t.val:ZMod n) := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val t] using characterProduct_int χ ψ (t.val:ℤ)
  simp only [gaussSum, _root_.gaussSum, AddChar.mulShift_apply]
  simp_rw [hterm]
  rw [fourierSum_coprime_rescaled h]
  simp only [map_mul, mul_assoc, ← mul_sum]
  ring

/-- The norms of Gauss sums multiply at coprime levels, including zero values. -/
theorem norm_gaussSum_characterProduct (h : m.Coprime n) (χ : DirichletCharacter ℂ m)
    (ψ : DirichletCharacter ℂ n) (a : ℤ) :
    ‖gaussSum (characterProduct ℂ m n (χ,ψ)) a‖ = ‖gaussSum χ a‖ * ‖gaussSum ψ a‖ := by
  rw [gaussSum_characterProduct h]
  simp only [norm_mul, norm_char_eq_one_of_coprime χ h.symm, norm_char_eq_one_of_coprime ψ h, one_mul]

end AnalyticNumberTheory.DirichletLFunctions
