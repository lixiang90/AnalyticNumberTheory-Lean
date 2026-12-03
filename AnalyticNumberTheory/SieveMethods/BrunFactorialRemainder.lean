import AnalyticNumberTheory.AnalyticTools.ElementarySymmetricBounds
import AnalyticNumberTheory.SieveMethods.BrunLayerRemainder

/-! # Factorial savings in the remainder of Brun's layered sieve -/

noncomputable section

open Finset Real
open AnalyticNumberTheory.AnalyticTools
namespace AnalyticNumberTheory.SieveMethods
open Classical

/-- Total local density of the primes in a window. -/
def sieveWindowMass (L : List ℕ) (W : ℕ → Prop) (g : ℕ → ℝ) : ℝ :=
  (L.map (fun p => if W p then g p else 0)).sum

/-- The k selected primes of a first failure cost at most the k-th power
of the window mass divided by k!. The loss D accounts only for the
Euler factors above the last selected prime. -/
theorem rosser_slice_window_factorial (L : List ℕ) (hs : L.Pairwise (· > ·)) (C : List ℕ → Prop) (b : Bool)
    (W : ℕ → Prop) (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) (hg₁ : ∀ p∈L, g p < 1)
    {k : ℕ} {D : ℝ} (hD : sieveWindowFactor L W g ≤ D)
    (hup : ∀ p∈L, ∀ q∈L, p≤q → W p → W q)
    (hwin : ∀ e∈rosserFirstFailures L b C, e.1.length=k → ∀ p∈e.1, W p) :
    rosserRemainderSlice g C b L k ≤
      (L.map (fun p => 1-g p)).prod * D * (sieveWindowMass L W g)^k / (k.factorial : ℝ) := by
  let h (p : ℕ) := if W p then g p else 0
  have h₀ (p : ℕ) : 0 ≤ h p := by dsimp [h]; split_ifs <;> simp [hg]
  let F (l : List ℕ) := if l.length=k then (l.map h).prod else 0
  have hF (l : List ℕ) : 0 ≤ F l := by
    dsimp [F]; split_ifs
    · apply List.prod_nonneg; intro x hx; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx; exact h₀ p
    · exact le_rfl
  have heq : ((rosserFirstFailures L b C).map (fun e =>
      if e.1.length=k ∧ ∀p∈e.1, W p then (e.1.map g).prod else 0)) =
      (rosserFirstFailures L b C).map (fun e => F e.1) := by
    apply List.map_congr_left
    intro e he
    by_cases hl : e.1.length=k
    · have hw := hwin e he hl
      have hm : e.1.map h = e.1.map g := List.map_congr_left (fun p hp => by simp [h, hw p hp])
      dsimp only [F]; rw [if_pos ⟨hl,hw⟩, if_pos hl, hm]
    · simp [F,hl]
  have htotal := rosser_failure_sum_le_sublists L C b F hF
  have hbound := sublistProductSum_le_pow_div_factorial L h (fun p _ => h₀ p) k
  rw [sublistProductSum_eq_sum_if_length] at hbound
  have hw := rosser_slice_le_window_selections L hs C b W g hg hg₁ hD hup hwin
  rw [heq] at hw
  have hV : 0 ≤ (L.map (fun p => 1-g p)).prod := List.prod_nonneg (by
    intro x hx; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx; exact sub_nonneg.mpr (hg₁ p hp).le)
  have hD₀ : 0 ≤ D := le_trans (by
    unfold sieveWindowFactor; apply List.prod_nonneg; intro x hx; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    split_ifs <;> first | exact inv_nonneg.mpr (sub_nonneg.mpr (hg₁ p hp).le) | exact zero_le_one) hD
  exact hw.trans ((mul_le_mul_of_nonneg_left (htotal.trans hbound) (mul_nonneg hV hD₀)).trans_eq (by
    dsimp only [sieveWindowMass,h]; ring))

/-- Brun's first-failure decomposition with a factorial in every layer.
The products and sums may use any independent upper bounds Dᵢ and Bᵢ. -/
theorem brunLayer_remainder_le_factorials {ι : Type*} (I : Finset ι) (w : ι → ℝ) (cap : ι → ℕ)
    (b : Bool) (hp : ∀ i, if b then Even (cap i) else Odd (cap i)) (hinj : Function.Injective cap)
    (L : List ℕ) (hs : L.Pairwise (· > ·)) (hI : ∀ i, cap i+1 ≤ L.length → i∈I)
    (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) (hg₁ : ∀ p∈L, g p < 1) (D B : ι → ℝ)
    (hD : ∀ i∈I, sieveWindowFactor L (fun p => w i ≤ (p : ℝ)) g ≤ D i)
    (hB : ∀ i∈I, sieveWindowMass L (fun p => w i ≤ (p : ℝ)) g ≤ B i) :
    rosserRemainder g (brunLayerAdmissible w cap) b L ≤
      (L.map (fun p => 1-g p)).prod *
        ∑ i∈I, D i * (B i)^(cap i+1) / ((cap i+1).factorial : ℝ) := by
  let C := brunLayerAdmissible w cap
  let V := (L.map (fun p => 1-g p)).prod
  rw [brunLayer_remainder_eq_sum_slices I w cap b hp hinj L hI, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  let W (p : ℕ) := w i ≤ (p : ℝ)
  have hw (e : List ℕ × List ℕ) (he : e∈rosserFirstFailures L b C) (hlen : e.1.length=cap i+1) :
      ∀ p∈e.1, W p := by
    obtain ⟨j,hj,hwin⟩ := brunLayer_first_failure hp he
    have hji : j=i := hinj (by omega)
    simpa [W,hji] using hwin
  have h := rosser_slice_window_factorial L hs C b W g hg hg₁ (hD i hi)
    (fun p _ q _ hpq hwp => le_trans hwp (by exact_mod_cast hpq)) hw
  have hV : 0 ≤ V := List.prod_nonneg (by intro x hx; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx; exact sub_nonneg.mpr (hg₁ p hp).le)
  have hZ : 0 ≤ D i := le_trans (by
    unfold sieveWindowFactor; apply List.prod_nonneg; intro x hx; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    split_ifs <;> first | exact inv_nonneg.mpr (sub_nonneg.mpr (hg₁ p hp).le) | exact zero_le_one) (hD i hi)
  have hM : 0 ≤ sieveWindowMass L W g := List.sum_nonneg (by
    intro x hx; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx; split_ifs <;> simp [hg])
  apply h.trans
  change V * D i * _ / _ ≤ V * _
  calc
    _ ≤ V * D i * (B i)^(cap i+1) / ((cap i+1).factorial : ℝ) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM (hB i hi) _) (mul_nonneg hV hZ)) (by positivity)
    _ = _ := by ring

end AnalyticNumberTheory.SieveMethods
