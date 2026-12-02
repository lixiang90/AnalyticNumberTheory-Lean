import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! # Cyclic convolution and its Fourier transform

The unnormalized additive convolution on ZMod q has as Fourier
transform the pointwise product of the unnormalized transforms.
-/

noncomputable section

open Finset

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

/-- Additive convolution of two complex arrays on the residue ring, with counting measure. -/
def cyclicConvolution (F G : ZMod q → ℂ) (x : ZMod q) : ℂ :=
  ∑ a, F a * G (x-a)

/-- Changing variables a ↦ x−a interchanges the two factors of a cyclic convolution. -/
theorem cyclicConvolution_comm (F G : ZMod q → ℂ) (x : ZMod q) :
    cyclicConvolution F G x = cyclicConvolution G F x := by
  have h := Equiv.sum_comp ((Equiv.neg (ZMod q)).trans (Equiv.addLeft x)) (fun a => G a * F (x-a))
  change (∑ a, G (x + -a) * F (x-(x + -a))) = _ at h
  unfold cyclicConvolution
  rw [← h]
  refine sum_congr rfl fun a _ => ?_
  rw [← sub_eq_add_neg, sub_sub_cancel]
  exact mul_comm ..

/-- The finite Fourier transform of a cyclic convolution is the product of the two transforms. -/
theorem dft_cyclicConvolution (F G : ZMod q → ℂ) (k : ZMod q) :
    ZMod.dft (cyclicConvolution F G) k = ZMod.dft F k * ZMod.dft G k := by
  have ht (a : ZMod q) : (∑ x, ZMod.stdAddChar (-(x*k))*(F a*G (x-a))) =
      (ZMod.stdAddChar (-(a*k))*F a)*ZMod.dft G k := by
    have h := Equiv.sum_comp (Equiv.addLeft a) (fun x => ZMod.stdAddChar (-(x*k))*(F a*G (x-a)))
    change (∑ b, ZMod.stdAddChar (-((a+b)*k))*(F a*G (a+b-a))) = _ at h
    rw [← h, ZMod.dft_apply, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [show a+b-a = b by ring, show -((a+b)*k) = -(a*k) + -(b*k) by ring,
      AddChar.map_add_eq_mul, smul_eq_mul]
    ring
  calc
    _ = ∑ x, ∑ a, ZMod.stdAddChar (-(x*k))*(F a*G (x-a)) := by
      simp only [ZMod.dft_apply, cyclicConvolution, smul_eq_mul, mul_sum]
    _ = ∑ a, ∑ x, ZMod.stdAddChar (-(x*k))*(F a*G (x-a)) := sum_comm
    _ = ∑ a, (ZMod.stdAddChar (-(a*k))*F a)*ZMod.dft G k := sum_congr rfl fun a _ => ht a
    _ = _ := by rw [← sum_mul, ZMod.dft_apply F]; simp only [smul_eq_mul]

end AnalyticNumberTheory.AnalyticTools
