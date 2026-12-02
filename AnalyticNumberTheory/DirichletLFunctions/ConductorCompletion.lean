import AnalyticNumberTheory.DirichletLFunctions.PrimitiveZeroEnumeration

/-! # The conductor-normalized completed Dirichlet L-function -/

noncomputable section

open Complex Real Set
open scoped ComplexConjugate
open AnalyticNumberTheory.AnalyticTools.EntireFunctions

namespace AnalyticNumberTheory.DirichletLFunctions

variable {q : ℕ} [NeZero q]

/-- The completed L-function multiplied by the conductor weight q^((s+κ)/2), where κ is the parity.
For a primitive character its functional equation has a constant root number. -/
def characterXi (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (q:ℂ)^((s+(parityExp χ:ℂ))/2)*χ.completedLFunction s

private theorem qpow_ne (q : ℕ) [NeZero q] (w : ℂ) : (q:ℂ)^w ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))

/-- The conductor-normalized functional equation relates χ at 1−s to its conjugate at s. -/
theorem characterXi_one_sub {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (s : ℂ) :
    characterXi χ (1-s) = χ.rootNumber*characterXi (star χ) s := by
  rw [characterXi,characterXi,parityExp_star,completedLFunction_one_sub_primitive hp]
  have he : (q:ℂ)^((1-s+(parityExp χ:ℂ))/2)*(q:ℂ)^(s-1/2)=(q:ℂ)^((s+(parityExp χ:ℂ))/2) := by
    rw [←Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]
    congr 1; ring
  linear_combination χ.rootNumber*(star χ).completedLFunction s*he

/-- Complex conjugation exchanges the character and its conjugate, including the conductor factor. -/
theorem characterXi_star_conj {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) (s : ℂ) :
    characterXi (star χ) (conj s)=conj (characterXi χ s) := by
  rw [characterXi,characterXi,completedLFunction_star_conj hn,parityExp_star,map_mul]
  have harg : (q:ℂ).arg ≠ Real.pi := by
    rw [←Complex.ofReal_natCast,Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg q)]
    exact Real.pi_ne_zero.symm
  have he := Complex.cpow_conj (q:ℂ) ((s+(parityExp χ:ℂ))/2) harg
  simp only [map_div₀,map_add,map_ofNat,map_natCast] at he
  exact congrArg (fun z : ℂ => z*conj (χ.completedLFunction s)) he

/-- The value at zero is a root number times the reflected L-value at one and an explicit parity factor. -/
theorem characterXi_zero {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    characterXi χ 0 = χ.rootNumber*(q:ℂ)^((1+(parityExp χ:ℂ))/2) *
      Complex.Gammaℝ (1+(parityExp χ:ℂ))*(star χ).LFunction 1 := by
  calc characterXi χ 0 = χ.rootNumber*characterXi (star χ) 1 := by simpa using characterXi_one_sub hp 1
       _ = _ := by
         rw [characterXi,parityExp_star,
           completedLFunction_eq_mul_gammaFactor (star χ) (Or.inr (by omega)) (gammaFactor_ne_zero_of_re_pos _ (by simp)),
           gammaFactor_eq_Gammaℝ,parityExp_star]
         ring

/-- Passing to the symmetric completion shifts the logarithmic derivative by half the logarithm of q. -/
theorem logDeriv_characterXi {χ : DirichletCharacter ℂ q} (hn : χ ≠ 1) {s : ℂ}
    (hs : χ.completedLFunction s ≠ 0) :
    logDeriv (characterXi χ) s = (Real.log (q:ℝ):ℂ)/2 + logDeriv χ.completedLFunction s := by
  let P (z : ℂ) := (q:ℂ)^((z+(parityExp χ:ℂ))/2)
  have hd := (((hasDerivAt_id s).add_const (parityExp χ:ℂ)).div_const (2:ℂ)).const_cpow (c := (q:ℂ))
    (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  have hd' : HasDerivAt P (P s*((Real.log (q:ℝ):ℂ)/2)) s := by
    apply hd.congr_deriv
    rw [show Complex.log (q:ℂ)=((Real.log (q:ℝ):ℝ):ℂ) from (Complex.ofReal_log (Nat.cast_nonneg q)).symm]
    dsimp [P]; ring
  have hP : P s ≠ 0 := qpow_ne q _
  have hpval : logDeriv P s=(Real.log (q:ℝ):ℂ)/2 := by
    rw [logDeriv_apply,hd'.deriv,mul_div_cancel_left₀ _ hP]
  exact (logDeriv_mul (f:=P) (g:=χ.completedLFunction) s hP hs hd'.differentiableAt
    (differentiable_completedLFunction_of_ne_one hn s)).trans (congrArg (·+logDeriv χ.completedLFunction s) hpval)

/-- The Hadamard product of the conductor-normalized completion has constants ξ(0) and
ξ'(0)/ξ(0), and its logarithmic derivative is a sum centered at zero. -/
theorem exists_characterXi_hadamard {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (hq : 2 ≤ q) :
    ∃ Z : PrimitiveZeroEnumeration χ,
      (∀ s : ℂ, characterXi χ s = characterXi χ 0*Complex.exp (logDeriv (characterXi χ) 0*s)*
        canonicalProduct Z.zero 1 s) ∧ ∀ s : ℂ, characterXi χ s ≠ 0 →
        logDeriv (characterXi χ) s = logDeriv (characterXi χ) 0 + ∑' n, centeredPole (Z.zero n) s := by
  obtain ⟨Z,H,HL⟩ := exists_normalized_primitiveLFunction_hadamard hp hq
  have hn := isPrimitive_ne_one hp hq
  have h0 := completedLFunction_ne_zero_of_re_nonpos_of_isPrimitive hp hq (s := 0) (by simp)
  refine ⟨Z,fun s => ?_,fun s hs => ?_⟩
  · rw [logDeriv_characterXi hn h0,characterXi,characterXi,H s]
    have he : (q:ℂ)^((s+(parityExp χ:ℂ))/2) =
        (q:ℂ)^((0+(parityExp χ:ℂ))/2)*Complex.exp (((Real.log (q:ℝ):ℂ)/2)*s) := by
      rw [show (s+(parityExp χ:ℂ))/2=(0+(parityExp χ:ℂ))/2+s/2 by ring,Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q)),
        show Complex.log (q:ℂ)=((Real.log (q:ℝ):ℝ):ℂ) from (Complex.ofReal_log (Nat.cast_nonneg q)).symm]
      congr 1; ring
    rw [he,add_mul,Complex.exp_add]; ring
  · have hh : χ.completedLFunction s ≠ 0 := fun h => hs (by simp [characterXi,h])
    rw [logDeriv_characterXi hn h0,logDeriv_characterXi hn hh,HL s hh,add_assoc]

end AnalyticNumberTheory.DirichletLFunctions
