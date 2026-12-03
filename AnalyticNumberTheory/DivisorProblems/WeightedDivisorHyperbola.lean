module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Reindexing arbitrary weights below a divisor hyperbola -/

public section
open Finset
namespace AnalyticNumberTheory.DivisorProblems

/-- A weight depending on both factors can be summed by product or by first factor.
The two parameterizations run over exactly the same positive lattice points. -/
theorem sum_divisor_pairs_eq_sum_hyperbola {R : Type*} [AddCommMonoid R]
    (f : ℕ → ℕ → R) (N : ℕ) :
    (∑ n ∈ Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, f p.1 p.2) =
      ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N/d), f d m := by
  classical
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => (⟨p.2.1, p.2.2⟩ : Σ _d : ℕ, ℕ))
    (fun q _ => (⟨q.1*q.2, (q.1,q.2)⟩ : Σ _n : ℕ, ℕ × ℕ)) ?_ ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨n,d,m⟩ hp
    obtain ⟨hn,hdm⟩ := mem_sigma.mp hp
    obtain ⟨he,hne⟩ := Nat.mem_divisorsAntidiagonal.mp hdm
    have hd := Nat.pos_of_ne_zero (left_ne_zero_of_mul (he ▸ hne))
    have hm := Nat.pos_of_ne_zero (right_ne_zero_of_mul (he ▸ hne))
    have hnN : d*m ≤ N := he ▸ (mem_Icc.mp hn).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,(Nat.le_mul_of_pos_right _ hm).trans hnN⟩,
      mem_Icc.mpr ⟨hm,(Nat.le_div_iff_mul_le hd).2 (by simpa [Nat.mul_comm] using hnN)⟩⟩
  · rintro ⟨d,m⟩ hp
    obtain ⟨hd,hm⟩ := mem_sigma.mp hp
    obtain ⟨hd₁,_⟩ := mem_Icc.mp hd
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
    have h₁ := Nat.mul_pos hd₁ hm₁
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨h₁,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd₁).1 hm₂⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,h₁.ne'⟩⟩
  · rintro ⟨n,d,m⟩ hp
    have he := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hp).2).1
    dsimp at he ⊢
    rw [he]

end AnalyticNumberTheory.DivisorProblems
