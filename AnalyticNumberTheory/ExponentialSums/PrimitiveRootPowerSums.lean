import AnalyticNumberTheory.AnalyticTools.CyclotomicChordProducts
import AnalyticNumberTheory.DirichletLFunctions.GaussFrequencyReduction

/-! # Sums of unit powers of a root of unity

Raising a primitive d-th root to every reduced residue exponent gives
a sum of μ(d). At a multiple q of d each reduced exponent occurs
φ(q)/φ(d) times.
-/

noncomputable section

open Finset AnalyticNumberTheory.AnalyticTools AnalyticNumberTheory.DirichletLFunctions
open scoped Classical ArithmeticFunction.Moebius

namespace AnalyticNumberTheory.ExponentialSums

/-- Powers with exponents running through the units parametrize all primitive roots of the same
order, allowing a weight in any additive commutative monoid. -/
theorem sum_primitiveRoots_eq_sum_unit_powers {R A : Type*} [CommRing R] [IsDomain R]
    [AddCommMonoid A] {d : ℕ} [NeZero d] {ζ : R} (hζ : IsPrimitiveRoot ζ d) (F : R → A) :
    (∑ a ∈ primitiveRoots d R, F a) = ∑ u : (ZMod d)ˣ, F (ζ^(u : ZMod d).val) := by
  symm
  refine sum_bij (fun u _ => ζ^(u : ZMod d).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    exact (mem_primitiveRoots (NeZero.pos d)).mpr (hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u))
  · intro u _ v _ he
    exact Units.ext (ZMod.val_injective d (hζ.pow_inj (u : ZMod d).val_lt (v : ZMod d).val_lt he))
  · intro a ha
    have h := (mem_primitiveRoots (NeZero.pos d)).mp ha
    obtain ⟨k, hk, he⟩ := hζ.eq_pow_of_pow_eq_one h.pow_eq_one
    have hc := (hζ.pow_iff_coprime (NeZero.pos d) k).mp (he ▸ h)
    exact ⟨ZMod.unitOfCoprime k hc, mem_univ _, by simpa only [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hk] using he⟩

/-- The sum of the reduced powers of any primitive d-th root of unity equals μ(d). -/
theorem sum_unit_powers_of_primitiveRoot {d : ℕ} [NeZero d] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ d) :
    (∑ u : (ZMod d)ˣ, ξ^(u : ZMod d).val) = (μ d : ℂ) := by
  have hz := isPrimitiveRoot_stdAddChar_one d
  obtain ⟨k, _, hk⟩ := hz.eq_pow_of_pow_eq_one hξ.pow_eq_one
  have hcop := (hz.pow_iff_coprime (NeZero.pos d) k).mp (hk ▸ hξ)
  let v := ZMod.unitOfCoprime k hcop
  have hterm (u : (ZMod d)ˣ) : ξ^(u : ZMod d).val = ZMod.stdAddChar ((v*u : (ZMod d)ˣ) : ZMod d) := by
    rw [← hk, ← pow_mul]
    symm
    simpa only [v, Units.val_mul, ZMod.coe_unitOfCoprime, nsmul_eq_mul, Nat.cast_mul,
      ZMod.natCast_zmod_val, mul_one] using ZMod.stdAddChar.map_nsmul_eq_pow (k*(u : ZMod d).val) (1 : ZMod d)
  calc
    _ = ∑ u : (ZMod d)ˣ, ZMod.stdAddChar ((v*u : (ZMod d)ˣ) : ZMod d) := sum_congr rfl (fun u _ => hterm u)
    _ = ∑ u : (ZMod d)ˣ, ZMod.stdAddChar (u : ZMod d) := Equiv.sum_comp (Equiv.mulLeft v) (fun u : (ZMod d)ˣ => ZMod.stdAddChar (u : ZMod d))
    _ = DirichletLFunctions.gaussSum (1 : DirichletCharacter ℂ d) 1 := by simp [gaussSum_eq_sum_units]
    _ = _ := gaussSum_principal_one d

/-- At a multiple q of the exact order d, the reduced powers sum to φ(q) μ(d)/φ(d). -/
theorem sum_unit_powers_of_order_dvd {q d : ℕ} [NeZero q] [NeZero d] (hd : d ∣ q)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ d) :
    (∑ u : (ZMod q)ˣ, ξ^(u : ZMod q).val) = (q.totient : ℂ) * ((μ d : ℂ)/d.totient) := by
  have he (u : (ZMod q)ˣ) : ξ^(u : ZMod q).val = ξ^(ZMod.unitsMap hd u : ZMod d).val := by
    have hv : (ZMod.unitsMap hd u : ZMod d).val = (u : ZMod q).val % d := by
      rw [ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast]
    rw [hv, hξ.eq_orderOf, pow_mod_orderOf]
  calc
    _ = ∑ u : (ZMod q)ˣ, ξ^(ZMod.unitsMap hd u : ZMod d).val := sum_congr rfl (fun u _ => he u)
    _ = (q.totient : ℂ)/d.totient * ∑ v : (ZMod d)ˣ, ξ^(v : ZMod d).val :=
      sum_units_comp_reduction hd (fun v => ξ^(v : ZMod d).val)
    _ = _ := by rw [sum_unit_powers_of_primitiveRoot hξ]; ring

end AnalyticNumberTheory.ExponentialSums
