import AnalyticNumberTheory.SieveMethods.BrunLayerWeights
import AnalyticNumberTheory.SieveMethods.RosserFactorBounds

/-! # The loss of the Euler product in Brun's layered sieve -/

noncomputable section

open Finset Real
namespace AnalyticNumberTheory.SieveMethods
open Classical

private theorem sum_by_layer {ι α : Type*} (I : Finset ι) (k : ι → ℕ) (hk : Function.Injective k)
    (v : α → ℝ) (size : α → ℕ) (L : List α) (hL : ∀ e∈L, ∃ i∈I, size e = k i) :
    (L.map v).sum = ∑ i∈I, (L.map (fun e => if size e = k i then v e else 0)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    obtain ⟨i,hi,hsize⟩ := hL e (by simp)
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp [hsize]
      · intro j _ hji
        exact if_neg (fun h => hji (hk (h.symm.trans hsize)))
      · exact fun hn => (hn hi).elim
    · exact ih (fun x hx => hL x (by simp [hx]))

/-- The exact decomposition by first excluded layer for distinct
capacities, before taking any upper bound on its contribution. -/
theorem brunLayer_remainder_eq_sum_slices {ι : Type*} (I : Finset ι) (w : ι → ℝ) (cap : ι → ℕ)
    (b : Bool) (hp : ∀ i, if b then Even (cap i) else Odd (cap i)) (hinj : Function.Injective cap)
    (L : List ℕ) (hI : ∀ i, cap i + 1 ≤ L.length → i ∈ I) (g : ℕ → ℝ) :
    rosserRemainder g (brunLayerAdmissible w cap) b L =
      ∑ i∈I, rosserRemainderSlice g (brunLayerAdmissible w cap) b L (cap i+1) := by
  let E := rosserFirstFailures L b (brunLayerAdmissible w cap)
  have hfail {e : List ℕ × List ℕ} (he : e∈E) := brunLayer_first_failure hp he
  refine sum_by_layer I (fun i => cap i + 1) (fun _ _ he => hinj (Nat.succ.inj he))
    (fun e : List ℕ × List ℕ => (e.1.map g).prod * (e.2.map (fun p => 1-g p)).prod) (fun e => e.1.length) E ?_
  intro e he
  obtain ⟨i, hlen, _⟩ := hfail he
  exact ⟨i, hI i (hlen ▸ (rosserFirstFailures_spec he).1.length_le), hlen⟩

/-- The relative main-term loss is bounded layer by layer. The i-th
moment parameter may be chosen separately. Only layers whose first
excluded length can occur in the given finite prime list are needed. -/
theorem brunLayer_remainder_le {ι : Type*} (I : Finset ι) (w : ι → ℝ) (cap : ι → ℕ)
    (b : Bool) (hp : ∀ i, if b then Even (cap i) else Odd (cap i)) (hinj : Function.Injective cap)
    (L : List ℕ) (hL : L.Pairwise (· > ·)) (hI : ∀ i, cap i + 1 ≤ L.length → i ∈ I)
    (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) (hg₁ : ∀ p∈L, g p < 1)
    (a D : ι → ℝ) (ha : ∀ i∈I, 0 < a i)
    (hD : ∀ i∈I, sieveWindowFactor L (fun p => w i ≤ (p : ℝ)) g ≤ D i) :
    rosserRemainder g (brunLayerAdmissible w cap) b L ≤
      (L.map (fun p => 1-g p)).prod * ∑ i∈I, D i * Real.exp (a i * Real.log (D i)) / (a i)^(cap i+1) := by
  let C := brunLayerAdmissible w cap
  let E := rosserFirstFailures L b C
  have hfail {e : List ℕ × List ℕ} (he : e∈E) := brunLayer_first_failure hp he
  have hsplit := brunLayer_remainder_eq_sum_slices I w cap b hp hinj L hI g
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hw (e : List ℕ × List ℕ) (he : e∈E) (hlen : e.1.length = cap i+1) :
      ∀ p∈e.1, w i ≤ (p : ℝ) := by
    obtain ⟨j,hj,hw⟩ := hfail he
    have hji : j = i := hinj (by omega)
    simpa [hji] using hw
  apply (rosser_slice_window_bound L hL C b (fun p => w i ≤ (p : ℝ)) g hg hg₁ (ha i hi) (hD i hi)
    (fun p _ q _ hpq hwp => hwp.trans (by exact_mod_cast hpq)) hw).trans_eq
  ring

/-- With capacities r, r+2, ... and window products at most D H^(i+1),
the Brun loss is bounded by a single convergent geometric series. Increasing
r by two multiplies the bound by a⁻² with all other quantities fixed. -/
theorem brunLayer_geometric_remainder_le (w : ℕ → ℝ) (r : ℕ) (b : Bool)
    (hp : if b then Even r else Odd r) (L : List ℕ) (hL : L.Pairwise (· > ·))
    (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) (hg₁ : ∀ p∈L, g p < 1)
    {a D H : ℝ} (ha : 0 < a) (hD : 0 < D) (hH : 0 < H)
    (hw : ∀ i : ℕ, sieveWindowFactor L (fun p => w i ≤ (p : ℝ)) g ≤ D * H^(i+1))
    (hq : H ^ (1+a) / a^2 < 1) :
    rosserRemainder g (brunLayerAdmissible w (fun i : ℕ => r+2*i)) b L ≤
      (L.map (fun p => 1-g p)).prod *
        (D^(1+a) * H^(1+a) / a^(r+1) / (1-H^(1+a)/a^2)) := by
  let V := (L.map (fun p => 1-g p)).prod
  have hV : 0 ≤ V := by
    apply List.prod_nonneg
    intro x hx; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact (sub_pos.mpr (hg₁ p hp)).le
  let Q := H^(1+a)/a^2
  let K := D^(1+a)*H^(1+a)/a^(r+1)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpar (i : ℕ) : if b then Even (r+2*i) else Odd (r+2*i) := by
    cases b <;> simp at hp ⊢
    · exact hp.add_even ⟨i,by omega⟩
    · exact hp.add ⟨i,by omega⟩
  let N := L.length+1
  have h := brunLayer_remainder_le (range N) w (fun i : ℕ => r+2*i) b hpar (fun i j h => by dsimp at h; omega)
    L hL (fun i hi => Finset.mem_range.mpr (by dsimp [N]; omega)) g hg hg₁ (fun _ => a)
    (fun i => D * H^(i+1)) (fun _ _ => ha) (fun i _ => hw i)
  have hterm (i : ℕ) : D * H^(i+1) * Real.exp (a*Real.log (D*H^(i+1))) / a^(r+2*i+1) = K*Q^i := by
    have hDH : 0 < D*H^(i+1) := by positivity
    rw [show a*Real.log (D*H^(i+1)) = Real.log (D*H^(i+1))*a by ring, ← Real.rpow_def_of_pos hDH,
      ← Real.rpow_one_add' hDH.le (by linarith), Real.mul_rpow hD.le (pow_pos hH _).le]
    have hpow : (H^(i+1))^(1+a) = (H^(1+a))^(i+1) := by
      rw [← Real.rpow_natCast_mul hH.le, ← Real.rpow_mul_natCast hH.le]; ring_nf
    rw [hpow]
    dsimp only [K,Q]
    rw [show r+2*i+1=r+1+2*i by omega, pow_add a (r+1) (2*i), pow_mul a 2 i, div_pow, pow_succ (H^(1+a)) i]
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hsum : ∑ i∈range N, Q^i ≤ 1/(1-Q) := by
    rw [le_div_iff₀ (sub_pos.mpr hq)]
    have hh := geom_sum_mul Q N
    linarith [pow_nonneg hQ N]
  apply h.trans
  change V * _ ≤ V * _
  apply mul_le_mul_of_nonneg_left _ hV
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum hK).trans_eq (by dsimp [K,Q]; ring)

end AnalyticNumberTheory.SieveMethods
