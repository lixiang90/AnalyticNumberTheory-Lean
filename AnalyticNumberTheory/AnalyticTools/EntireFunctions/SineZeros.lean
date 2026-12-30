import AnalyticNumberTheory.AnalyticTools.EntireFunctions.SineOrder
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.SequenceExponent
import AnalyticNumberTheory.AnalyticTools.EntireFunctions.ZeroEnumeration

/-! # The sequence of nonzero sine zeros -/

noncomputable section
open Complex Set
namespace AnalyticNumberTheory.AnalyticTools.EntireFunctions

private def signedIndex (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n/2+1:ℕ):ℤ) else -((n/2+1:ℕ):ℤ)

/-- The sequence π, −π, 2π, −2π, … with the zero at the origin excluded. -/
def sineZero (n : ℕ) : ℂ := (signedIndex n:ℂ) * Real.pi

/-- Consecutive pairs in the enumeration have opposite signs. -/
theorem sineZero_pair (n : ℕ) :
    sineZero (2*n) = ((n+1:ℕ):ℂ) * Real.pi ∧
    sineZero (2*n+1) = -(((n+1:ℕ):ℂ) * Real.pi) := by
  have h : signedIndex (2*n) = ((n+1:ℕ):ℤ) := by unfold signedIndex; split <;> omega
  have h' : signedIndex (2*n+1) = -((n+1:ℕ):ℤ) := by unfold signedIndex; split <;> omega
  simp only [sineZero,h,h',Int.cast_natCast,Int.cast_neg,neg_mul,and_self]

/-- Distinct indices in this enumeration give distinct simple zeros. -/
theorem sineZero_injective : Function.Injective sineZero := by
  intro m n h
  have he : signedIndex m = signedIndex n :=
    Int.cast_inj (α := ℂ) |>.mp (mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) h)
  unfold signedIndex at he
  split_ifs at he <;> omega

private theorem sineZero_ne (n : ℕ) : sineZero n ≠ 0 := by
  have hn : signedIndex n ≠ 0 := by unfold signedIndex; split <;> omega
  exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (ofReal_ne_zero.mpr Real.pi_ne_zero)

/-- The inverse powers of the sine zeros are summable exactly above one. -/
theorem summable_sineZero_iff (σ : ℝ) :
    Summable (fun n => ‖sineZero n‖ ^ (-σ)) ↔ 1 < σ := by
  let f (n : ℕ) := ‖sineZero n‖ ^ (-σ)
  have he : Summable (fun n => f (2*n)) ↔ 1 < σ := by
    have h : (fun n => f (2*n)) = fun n : ℕ => ((n+1:ℕ):ℝ)^(-σ) * Real.pi^(-σ) := by
      funext n
      unfold f
      rw [(sineZero_pair n).1,norm_mul,norm_natCast,Complex.norm_of_nonneg Real.pi_pos.le,
        Real.mul_rpow (by positivity) Real.pi_pos.le]
    rw [h, summable_mul_right_iff (Real.rpow_pos_of_pos Real.pi_pos (-σ)).ne',
      summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^(-σ)) 1, Real.summable_nat_rpow,
      neg_lt_neg_iff]
  change Summable f ↔ _
  refine ⟨fun h => he.mp (h.comp_injective (i := fun n => 2*n) (by intro a b h; dsimp at h; omega)),
    fun h => (he.mpr h).even_add_odd ?_⟩
  exact (he.mpr h).congr (fun n => by
    simp only [f,(sineZero_pair n).1,(sineZero_pair n).2,norm_neg])

private theorem sineZero_finite : HasFiniteConvergenceExponent sineZero :=
  ⟨2,zero_lt_two,(summable_sineZero_iff 2).mpr one_lt_two⟩

/-- The listed points give all nonzero zeros of sine with their analytic multiplicities. -/
theorem sineZero_enumerates : EnumeratesNonzeroZeros sin sineZero := by
  refine ⟨sineZero_ne,finite_norm_le_of_convergenceExponent sineZero_ne sineZero_finite,?_⟩
  intro z hz
  rw [analyticOrderNatAt,analyticOrderAt_sin]
  split
  · next h =>
    obtain ⟨k,rfl⟩ := h
    have hk : k ≠ 0 := by intro h; simp [h] at hz
    have hi : ∃ n, signedIndex n = k := by
      rcases lt_or_gt_of_ne hk with h | h
      · exact ⟨2*((-k).toNat-1)+1,by unfold signedIndex; split <;> omega⟩
      · exact ⟨2*(k.toNat-1),by unfold signedIndex; split <;> omega⟩
    obtain ⟨n,hn⟩ := hi
    have he : sineZero n = k * (Real.pi:ℂ) := by rw [sineZero,hn]
    rw [← he, ENat.toNat_one, ncard_eq_one]
    exact ⟨n, by ext i; simp [sineZero_injective.eq_iff]⟩
  · next h =>
    have he : {n | sineZero n = z} = ∅ :=
      eq_empty_of_forall_notMem fun n hn => h ⟨signedIndex n,Eq.symm hn⟩
    simp [he]

/-- The convergence exponent of the nonzero sine zeros equals the order of sine. -/
theorem convergenceExponent_sineZero : convergenceExponent sineZero = 1 :=
  convergenceExponent_eq_of_threshold zero_le_one
    (fun σ h => (summable_sineZero_iff σ).mpr h)
    (fun σ _ h hs => h.not_gt ((summable_sineZero_iff σ).mp hs))

/-- Divergence at exponent one forces genus one before pairing. -/
theorem canonicalGenus_sineZero : canonicalGenus sineZero = 1 := by
  apply (canonicalGenus_at_integer sineZero_ne sineZero_finite 0
    (by simpa using convergenceExponent_sineZero)).2.mpr
  rw [summable_sineZero_iff]
  norm_num

end AnalyticNumberTheory.AnalyticTools.EntireFunctions
