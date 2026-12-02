import AnalyticNumberTheory.DirichletLFunctions.ExceptionalHadamardConstant

/-! # Hadamard constants in families of primitive characters -/

noncomputable section

open Complex Real Set
namespace AnalyticNumberTheory.DirichletLFunctions

/-- For nonreal primitive characters the whole complex Hadamard constant
has size at most an absolute constant times the square of the modulus logarithm. -/
theorem norm_hadamard_constant_nonreal :
    ∃ C : ℝ, 0<C ∧ ∀ {q : ℕ} [NeZero q], 3≤q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → ¬IsReal χ → ‖logDeriv (characterXi χ) 0‖≤C*(Real.log q)^2 := by
  obtain ⟨_,C,_,hC,H⟩ := hadamard_constant_exceptional_dichotomy
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hp hn
  rcases H hq hp with ⟨_,h⟩|⟨_,_,_,hr,_⟩
  · exact h
  · exact (hn hr).elim

/-- Up to a common conductor bound Q, at most one character has to be
excluded to bound every primitive Hadamard constant by
C log² q + K log(Q+2). The exceptional index is shared by the whole family. -/
theorem hadamard_constant_page_family :
    ∃ C K : ℝ, 0<C ∧ 0<K ∧ ∀ Q : ℝ, 3≤Q →
      ∃ exc : Σ q : ℕ, DirichletCharacter ℂ q,
        ∀ {q : ℕ} [NeZero q], 3≤q → (q:ℝ)≤Q → ∀ {χ : DirichletCharacter ℂ q},
          χ.IsPrimitive → (⟨q,χ⟩ : Σ m : ℕ, DirichletCharacter ℂ m)≠exc →
            ‖logDeriv (characterXi χ) 0‖ ≤ C*(Real.log q)^2+K*Real.log (Q+2) := by
  obtain ⟨_,C,_,hC,H⟩ := hadamard_constant_exceptional_dichotomy
  obtain ⟨a,_,ha,_,HP⟩ := page_theorem
  refine ⟨C,a⁻¹,hC,inv_pos.mpr ha,?_⟩
  intro Q hQ
  obtain ⟨exc,HE⟩ := HP Q (by linarith)
  refine ⟨exc,?_⟩
  intro q _ hq hqQ χ hp hne
  have hL : 0<Real.log (Q+2) := Real.log_pos (by linarith)
  rcases H hq hp with ⟨_,h⟩|⟨β,_,hβ,hr,hz,_,hB,_⟩
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr ha.le) hL.le))
  have hzero := (HE (by omega : 2≤q) hqQ hp hr (isPrimitive_ne_one hp (by omega)) hne).1
  have hgap : a/Real.log (Q+2) ≤ 1-β := by
    by_contra! hh
    exact hzero β ⟨by linarith,hβ.le⟩ hz
  have hpol : ‖(1-(β:ℂ))⁻¹‖ ≤ a⁻¹*Real.log (Q+2) := by
    rw [norm_inv,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_of_nonneg (sub_pos.mpr hβ).le]
    apply (inv_anti₀ (div_pos ha hL) hgap).trans_eq
    rw [inv_div,div_eq_inv_mul]
  let B := logDeriv (characterXi χ) 0
  let P := (1-(β:ℂ))⁻¹
  have htri := norm_sub_le (B+P) P
  rw [add_sub_cancel_right] at htri
  exact htri.trans (add_le_add hB hpol)

end AnalyticNumberTheory.DirichletLFunctions
