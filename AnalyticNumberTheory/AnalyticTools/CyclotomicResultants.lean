import AnalyticNumberTheory.AnalyticTools.CyclotomicChordProducts
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Resultants and the size of integral polynomials on primitive roots -/

noncomputable section

open Finset Polynomial
open scoped Polynomial

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

/-- The product of the values of an integral polynomial at all primitive
complex q-th roots is the integral resultant with the cyclotomic polynomial. -/
theorem cyclotomic_resultant_eq_prod (P : ℤ[X]) :
    ((resultant (cyclotomic q ℤ) P : ℤ) : ℂ) =
      ∏ z ∈ primitiveRoots q ℂ, (P.map (Int.castRingHom ℂ)).eval z := by
  let ι := Int.castRingHom ℂ
  have he := resultant_map_map (cyclotomic q ℤ) P (cyclotomic q ℤ).natDegree P.natDegree ι
  have hf := resultant_eq_prod_eval (cyclotomic q ℂ) (P.map ι) P.natDegree natDegree_map_le
    (IsAlgClosed.splits _)
  rw [map_cyclotomic] at he
  simp only [natDegree_cyclotomic] at hf he ⊢
  rw [(cyclotomic.monic q ℂ).leadingCoeff, one_pow, one_mul, cyclotomic.roots_eq_primitiveRoots_val] at hf
  exact he.symm.trans hf

/-- If an integral polynomial vanishes at no primitive q-th root, at least
one reduced residue exponent gives a value of complex norm at least one. -/
theorem exists_unit_one_le_norm_cyclotomic_eval (P : ℤ[X])
    (h : ∀ u : (ZMod q)ˣ, (P.map (Int.castRingHom ℂ)).eval (ZMod.stdAddChar (u : ZMod q)) ≠ 0) :
    ∃ u : (ZMod q)ˣ, 1 ≤ ‖(P.map (Int.castRingHom ℂ)).eval (ZMod.stdAddChar (u : ZMod q))‖ := by
  classical
  let F := (P.map (Int.castRingHom ℂ)).eval
  let S := primitiveRoots q ℂ
  have hp := isPrimitiveRoot_stdAddChar_one q
  have hrep (z : ℂ) (hz : z ∈ S) : ∃ u : (ZMod q)ˣ, ZMod.stdAddChar (u : ZMod q) = z := by
    have hζ := (mem_primitiveRoots (NeZero.pos q)).mp hz
    obtain ⟨k, hk, he⟩ := hp.eq_pow_of_pow_eq_one hζ.pow_eq_one
    have hc := (hp.pow_iff_coprime (NeZero.pos q) k).mp (he ▸ hζ)
    refine ⟨ZMod.unitOfCoprime k hc, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ← he]
    simpa only [nsmul_eq_mul, mul_one] using ZMod.stdAddChar.map_nsmul_eq_pow k (1 : ZMod q)
  have hn (z : ℂ) (hz : z ∈ S) : F z ≠ 0 := by obtain ⟨u,rfl⟩ := hrep z hz; exact h u
  let N := resultant (cyclotomic q ℤ) P
  have hN : (N : ℂ) = ∏ z ∈ S, F z := cyclotomic_resultant_eq_prod P
  have hne : N ≠ 0 := fun h0 => (prod_ne_zero_iff.mpr hn) (by rw [← hN, h0, Int.cast_zero])
  have hone : 1 ≤ ‖(N : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |N| by have := abs_pos.mpr hne; omega)
  rw [hN, norm_prod] at hone
  by_contra! hb
  have hlt (z : ℂ) (hz : z ∈ S) : ‖F z‖ < 1 := by obtain ⟨u,rfl⟩ := hrep z hz; exact hb u
  have hnon : S.Nonempty := ⟨_,(mem_primitiveRoots (NeZero.pos q)).mpr hp⟩
  have H := Finset.prod_lt_prod_of_nonempty₀ (fun z hz => norm_pos_iff.mpr (hn z hz)) hlt hnon
  exact (not_lt_of_ge hone) (by simpa using H)

end AnalyticNumberTheory.AnalyticTools
