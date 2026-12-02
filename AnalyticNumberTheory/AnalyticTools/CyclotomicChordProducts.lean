module

public import AnalyticNumberTheory.AnalyticTools.CyclotomicLogarithms
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Tactic

/-! # Finite products of chords and sines

The product of the nonzero chords from 1 to the standard q-th roots of
unity is q. Taking absolute values gives the finite sine product.
-/

public noncomputable section

open Complex Finset

namespace AnalyticNumberTheory.AnalyticTools

variable {q : ℕ} [NeZero q]

/-- The standard character evaluated at one is a primitive root of order q. -/
theorem isPrimitiveRoot_stdAddChar_one (q : ℕ) [NeZero q] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod q)) q := by
  have h := ZMod.stdAddChar_coe (N := q) (1 : ℤ)
  simp only [Int.cast_one, mul_one] at h
  rw [h]
  exact Complex.isPrimitiveRoot_exp q (NeZero.ne q)

/-- All nontrivial q-th roots together give a chord product of q,
with the empty product convention when q = 1. -/
theorem prod_one_sub_stdAddChar (q : ℕ) [NeZero q] :
    ∏ n ∈ Ico 1 q, (1 - ZMod.stdAddChar (n : ZMod q)) = (q : ℂ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  have hp (k : ℕ) : ZMod.stdAddChar (k : ZMod (m+1)) =
      ZMod.stdAddChar (1 : ZMod (m+1)) ^ k := by
    simpa only [nsmul_eq_mul, mul_one] using ZMod.stdAddChar.map_nsmul_eq_pow k (1 : ZMod (m+1))
  rw [prod_Ico_eq_prod_range]
  simp_rw [hp]
  simpa only [Nat.succ_sub_one, Nat.add_comm 1, Nat.cast_add_one] using
    (isPrimitiveRoot_stdAddChar_one (m+1)).prod_one_sub_pow_eq_order

/-- The sine attached to a nonzero representative below the modulus is positive. -/
theorem sin_pi_mul_div_pos {n : ℕ} (hn : n ∈ Ico 1 q) : 0 < Real.sin (Real.pi * n / q) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  obtain ⟨hn1, hnq⟩ := mem_Ico.mp hn
  apply Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hn1)) hq)
  exact (div_lt_iff₀ hq).mpr (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hnq) Real.pi_pos)

/-- A nontrivial root in its standard positive range has chord length 2 sin(πn/q). -/
theorem norm_one_sub_stdAddChar_nat {n : ℕ} (hn : n ∈ Ico 1 q) :
    ‖1 - ZMod.stdAddChar (n : ZMod q)‖ = 2 * Real.sin (Real.pi * n / q) := by
  obtain ⟨hn1, hnq⟩ := mem_Ico.mp hn
  have ha : (n : ZMod q) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff n q).not.mpr (Nat.not_dvd_of_pos_of_lt hn1 hnq)
  have hne : ZMod.stdAddChar (n : ZMod q) ≠ 1 := fun h =>
    ha (ZMod.injective_stdAddChar (h.trans ZMod.stdAddChar.map_zero_eq_one.symm))
  have h := congrArg Complex.re (log_one_sub_stdAddChar ha)
  simp only [Complex.log_re, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero,
    cyclotomicHalfAngle, ZMod.val_natCast_of_lt hnq] at h
  exact Real.log_injOn_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
    (mul_pos (by norm_num) (sin_pi_mul_div_pos (mem_Ico.mpr ⟨hn1, hnq⟩))) h

/-- The finite sine product over a complete set of nonzero representatives. -/
theorem prod_two_sin_pi_mul_div (q : ℕ) [NeZero q] :
    (∏ n ∈ Ico 1 q, 2 * Real.sin (Real.pi * n / q)) = (q : ℝ) := by
  have h := congrArg norm (prod_one_sub_stdAddChar q)
  rw [norm_prod] at h
  calc
    _ = ∏ n ∈ Ico 1 q, ‖1 - ZMod.stdAddChar (n : ZMod q)‖ :=
      prod_congr rfl fun _ hn => (norm_one_sub_stdAddChar_nat hn).symm
    _ = _ := by simpa using h

end AnalyticNumberTheory.AnalyticTools
