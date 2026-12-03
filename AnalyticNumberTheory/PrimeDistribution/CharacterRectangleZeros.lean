import AnalyticNumberTheory.PrimeDistribution.CharacterTrivialZeroSeries

/-! # All nonzero zeros within a primitive character Perron rectangle -/

noncomputable section

open Complex Finset
open scoped Classical
open AnalyticNumberTheory.DirichletLFunctions

namespace AnalyticNumberTheory.PrimeDistribution

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The left edge −2N−1/2 lies strictly between the N-th and the next nonzero
trivial zero of either parity. -/
def characterPerronLeftEdge (N : ℕ) : ℝ := -(2*(N : ℝ)+1/2)

/-- The nonzero zeros enclosed between the left half-integer and real part two. -/
def characterRectangleZeros (χ : DirichletCharacter ℂ q) (N : ℕ) (T : ℝ) : Finset ℂ :=
  criticalStripZeroFinset χ (-T) T ∪ (range N).image (fun n => -(characterTrivialZeroIndex χ n : ℂ))

private theorem index_bounds (χ : DirichletCharacter ℂ q) (n : ℕ) :
    2*n+1 ≤ characterTrivialZeroIndex χ n ∧ characterTrivialZeroIndex χ n ≤ 2*n+2 := by
  have h := parityExp_le_one χ
  unfold characterTrivialZeroIndex
  omega

private theorem index_injective (χ : DirichletCharacter ℂ q) :
    Function.Injective (fun n => -(characterTrivialZeroIndex χ n : ℂ)) := by
  intro n m he
  have he' : characterTrivialZeroIndex χ n = characterTrivialZeroIndex χ m :=
    Nat.cast_inj.mp (neg_inj.mp he)
  have hn := index_bounds χ n
  have hm := index_bounds χ m
  omega

private theorem trivial_location (n : ℕ) {N : ℕ} :
    characterPerronLeftEdge N ≤ -(characterTrivialZeroIndex χ n : ℝ) ↔ n < N := by
  obtain ⟨ha,hb⟩ := index_bounds χ n
  constructor
  · intro he
    by_contra! hn
    have h : (2*N+1 : ℕ) ≤ characterTrivialZeroIndex χ n := by omega
    have h' : 2*(N : ℝ)+1 ≤ characterTrivialZeroIndex χ n := by exact_mod_cast h
    dsimp [characterPerronLeftEdge] at he
    linarith
  · intro hn
    have h : characterTrivialZeroIndex χ n ≤ 2*N := by omega
    have h' : (characterTrivialZeroIndex χ n : ℝ) ≤ 2*N := by exact_mod_cast h
    dsimp [characterPerronLeftEdge]; linarith

private theorem nonzero_zero_iff (hp : χ.IsPrimitive) (hq : 2 ≤ q) {z : ℂ} (hz : z ≠ 0) :
    χ.LFunction z = 0 ↔ (∃ n : ℕ, z = -(characterTrivialZeroIndex χ n : ℂ)) ∨ z ∈ CriticalStripZerosL χ := by
  rw [isPrimitive_LFunction_eq_zero_iff hp hq]
  apply or_congr_left
  rcases χ.even_or_odd with he|ho
  · have hk := parityExp_of_even he
    simp only [characterTrivialZeroIndex,hk,Nat.sub_zero,Nat.cast_zero,add_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add_one]
    constructor
    · rintro ⟨n,hn⟩
      cases n with
      | zero => exact (hz (by simpa using hn)).elim
      | succ n => exact ⟨n,by simpa using hn⟩
    · rintro ⟨n,hn⟩
      exact ⟨n+1,by simpa using hn⟩
  · have hk := parityExp_of_odd ho
    have h (n : ℕ) : 2*(n+1)-1 = 2*n+1 := by omega
    simp [characterTrivialZeroIndex,hk,h]

/-- A point belongs to the full nonzero zero set exactly when it is a zero inside the
closed height window and the two vertical sides. This includes multiplicities through
the analytic order of the original L-function in weighted sums. -/
theorem mem_characterRectangleZeros_iff (hp : χ.IsPrimitive) (hq : 2 ≤ q) {N : ℕ} {T : ℝ}
    (hT : 0 ≤ T) {z : ℂ} : z ∈ characterRectangleZeros χ N T ↔
      χ.LFunction z=0 ∧ z≠0 ∧ characterPerronLeftEdge N ≤ z.re ∧ z.re≤2 ∧ |z.im|≤T := by
  have ha : characterPerronLeftEdge N < 0 := by dsimp [characterPerronLeftEdge]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  rw [characterRectangleZeros,mem_union]
  constructor
  · rintro (hz|hz)
    · obtain ⟨hl,hr,hb,ht,hL⟩ := (mem_criticalStripZeroFinset χ).mp hz
      exact ⟨hL,fun he => by simp [he] at hl,ha.le.trans hl.le,by linarith,abs_le.mpr ⟨hb,ht⟩⟩
    · obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
      have hi : 0 < characterTrivialZeroIndex χ n := by have := (index_bounds χ n).1; omega
      have hne : -(characterTrivialZeroIndex χ n : ℂ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hi.ne')
      refine ⟨(nonzero_zero_iff hp hq hne).mpr (.inl ⟨n,rfl⟩),hne,?_,?_,?_⟩
      · simpa using (trivial_location (χ:=χ) n).mpr (mem_range.mp hn)
      · simp; linarith [Nat.cast_nonneg (α:=ℝ) (characterTrivialZeroIndex χ n)]
      · simpa using hT
  · rintro ⟨hL,hn,hl,_,ht⟩
    rcases (nonzero_zero_iff hp hq hn).mp hL with ⟨n,rfl⟩|hs
    · exact .inr (mem_image.mpr ⟨n,mem_range.mpr ((trivial_location (χ:=χ) n).mp (by simpa using hl)),rfl⟩)
    · exact .inl ((mem_criticalStripZeroFinset χ).mpr ⟨hs.1,hs.2.1,(abs_le.mp ht).1,(abs_le.mp ht).2,hs.2.2⟩)

/-- Heights avoiding strip zeros put every listed zero strictly inside the rectangle;
the half-integer left edge cannot contain a trivial zero. -/
theorem characterRectangleZeros_mem_interior {N : ℕ} {T : ℝ} (hT : 0 < T)
    (havoid : ∀ z ∈ criticalStripZeroFinset χ (-T) T, |z.im| ≠ T)
    {z : ℂ} (hz : z ∈ characterRectangleZeros χ N T) :
    z.re ∈ Set.Ioo (characterPerronLeftEdge N) 2 ∧ z.im ∈ Set.Ioo (-T) T := by
  rcases mem_union.mp hz with hs|ht
  · obtain ⟨hl,hr,hb,hu,_⟩ := (mem_criticalStripZeroFinset χ).mp hs
    have h := (abs_le.mpr ⟨hb,hu⟩).lt_of_ne (havoid z hs)
    exact ⟨⟨by dsimp [characterPerronLeftEdge]; linarith [Nat.cast_nonneg (α:=ℝ) N],by linarith⟩,abs_lt.mp h⟩
  · obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    have hn' := mem_range.mp hn
    have hi : characterTrivialZeroIndex χ n ≤ 2*N := by have := (index_bounds χ n).2; omega
    have hl : (characterTrivialZeroIndex χ n : ℝ) ≤ 2*N := by exact_mod_cast hi
    simp only [neg_re,natCast_re,neg_im,natCast_im,neg_zero,Set.mem_Ioo]
    dsimp [characterPerronLeftEdge]
    exact ⟨⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) (characterTrivialZeroIndex χ n)]⟩,
      neg_lt_zero.mpr hT,hT⟩

/-- Splitting a sum with analytic multiplicities counts strip zeros with their actual orders
and each strictly negative trivial zero exactly once. -/
theorem sum_characterRectangleZeros (hp : χ.IsPrimitive) (hq : 2 ≤ q) (N : ℕ) (T : ℝ) (w : ℂ → ℂ) :
    (∑ z ∈ characterRectangleZeros χ N T,(analyticOrderNatAt χ.LFunction z : ℂ)*w z) =
      (∑ z ∈ criticalStripZeroFinset χ (-T) T,(analyticOrderNatAt χ.LFunction z : ℂ)*w z) +
      ∑ n ∈ range N, w (-(characterTrivialZeroIndex χ n : ℂ)) := by
  have hd : Disjoint (criticalStripZeroFinset χ (-T) T)
      ((range N).image (fun n => -(characterTrivialZeroIndex χ n : ℂ))) := by
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨n,_,rfl⟩ := mem_image.mp ht
    have h := ((mem_criticalStripZeroFinset χ).mp hz).1
    simp at h
    exact (Nat.cast_nonneg (α:=ℝ) _).not_gt h
  rw [characterRectangleZeros,sum_union hd,sum_image (fun _ _ _ _ h => index_injective χ h)]
  congr 1
  apply sum_congr rfl
  intro n _
  simp [analyticOrderNatAt,analyticOrderAt_neg_characterTrivialZeroIndex hp hq n]

end AnalyticNumberTheory.PrimeDistribution
