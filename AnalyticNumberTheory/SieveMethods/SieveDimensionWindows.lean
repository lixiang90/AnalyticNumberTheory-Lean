import AnalyticNumberTheory.SieveMethods.RosserFactorBounds

/-! # Sieve dimension in logarithmic windows and transfer to arithmetic data -/

noncomputable section

open Finset Real
namespace AnalyticNumberTheory.SieveMethods
open Classical

/-- The usual sieve dimension bound on the sifting primes in [w,z]. -/
def SieveDimensionBound (L : List ℕ) (z : ℝ) (g : ℕ → ℝ) (A κ : ℝ) : Prop :=
  ∀ w : ℝ, 2≤w → w≤z →
    sieveWindowFactor L (fun p => w≤p) g ≤ A*(log z/log w)^κ

/-- Moving a cutoff by v in log log scale costs a factor exp(κv) in a
sieve of dimension κ. The estimate continues through the smallest prime. -/
theorem sieveWindowFactor_le_exp_of_dimension {L : List ℕ} {z A κ : ℝ} {g : ℕ → ℝ}
    (hz : 2≤z) (hA : 0≤A) (hκ : 0≤κ) (hp : ∀p∈L,p.Prime)
    (hd : SieveDimensionBound L z g A κ) {v : ℝ} (hv : 0≤v) :
    sieveWindowFactor L (fun p => log z*exp (-v)≤log p) g ≤ A*exp (κ*v) := by
  let t := log z*exp (-v)
  let w := max 2 (exp t)
  have hz' : 0<z := by linarith
  have hlog : 0<log z := Real.log_pos (by linarith)
  have ht : 0<t := mul_pos hlog (Real.exp_pos _)
  have ht' : t≤log z := mul_le_of_le_one_right hlog.le (Real.exp_le_one_iff.mpr (by linarith))
  have hw : w≤z := max_le hz ((Real.exp_le_exp.mpr ht').trans_eq (Real.exp_log hz'))
  have hw' : t≤log w := by
    rw [←Real.log_exp t]; exact Real.log_le_log (Real.exp_pos _) (le_max_right ..)
  have heq : sieveWindowFactor L (fun p => log z*exp (-v)≤log p) g =
      sieveWindowFactor L (fun p => w≤p) g := by
    unfold sieveWindowFactor
    congr 1; apply List.map_congr_left; intro p hpL
    have hple : (2:ℝ)≤p := by exact_mod_cast (hp p hpL).two_le
    have hpp : (0:ℝ)<p := by linarith
    have he : w≤p ↔ t≤log p := by
      rw [show w=max 2 (exp t) by rfl,max_le_iff,←Real.le_log_iff_exp_le hpp]
      exact and_iff_right hple
    change (if t≤log p then _ else _)=(if w≤p then _ else _)
    by_cases h : w≤p
    · rw [ite_eq_left (he.mp h),ite_eq_left h]
    · rw [ite_eq_right (fun h2 => h (he.mpr h2)),ite_eq_right h]
  have hr : log z/log w≤exp v := by
    apply (div_le_iff₀ (ht.trans_le hw')).mpr
    calc _ = exp v*t := by dsimp [t]; rw [Real.exp_neg]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hw' (Real.exp_pos _).le
  rw [heq]
  apply (hd w (le_max_left ..) hw).trans
  apply mul_le_mul_of_nonneg_left _ hA
  rw [mul_comm κ v,Real.exp_mul]
  exact Real.rpow_le_rpow (div_nonneg hlog.le (ht.trans_le hw').le) hr hκ

/-- Sieve-dimension bound for an arithmetic sieve datum at z. -/
def SieveData.hasDimensionAt (s : SieveData) (z A κ : ℝ) : Prop :=
  ∀ w : ℝ, 2≤w → w≤z →
    (∏ p∈(s.prodPrimes z).primeFactors.filter (fun p : ℕ => w≤p), (1-s.density p)⁻¹) ≤
      A*(log z/log w)^κ

/-- Multiplying along the descending prime list is the same as
multiplying over the finite set of prime divisors. -/
theorem prod_map_descPrimeList {M : Type*} [CommMonoid M] (P : ℕ) (f : ℕ → M) :
    ((descPrimeList P).map f).prod = ∏ p∈P.primeFactors,f p := by
  have hL : (descPrimeList P).toFinset = P.primeFactors := by ext p; simp [mem_descPrimeList_iff]
  rw [←List.prod_toFinset f (descPrimeList_nodup _),hL]

/-- The first-failure remainder depends only on density values on the
input list, even when a density is defined on all natural numbers. -/
theorem rosserRemainder_congr {g f : ℕ → ℝ} (C : List ℕ → Prop) (b : Bool) (L : List ℕ)
    (h : ∀ p∈L, g p=f p) : rosserRemainder g C b L=rosserRemainder f C b L := by
  unfold rosserRemainder
  congr 1
  apply List.map_congr_left
  intro e he
  obtain ⟨h₁,h₂,_⟩ := rosserFirstFailures_spec he
  change (e.1.map g).prod*(e.2.map (fun p => 1-g p)).prod =
    (e.1.map f).prod*(e.2.map (fun p => 1-f p)).prod
  rw [show e.1.map g=e.1.map f from List.map_congr_left (fun p hp => h p (h₁.subset hp)),
    show e.2.map (fun p => 1-g p)=e.2.map (fun p => 1-f p) from
      List.map_congr_left (fun p hp => by rw [h p (h₂.subset hp)])]

/-- A relative bound proved for finite prime lists with a dimension
hypothesis gives the same relative bound for the density of a sieve datum. -/
theorem SieveData.rosserRemainder_le_eulerProd_mul_of_dimension (s : SieveData) {z A κ B : ℝ}
    (C : List ℕ → Prop) (b : Bool) (hpz : ∀ p∈(s.prodPrimes z).primeFactors, (p : ℝ) ≤ z)
    (hd : s.hasDimensionAt z A κ)
    (H : ∀ (L : List ℕ) (g : ℕ → ℝ), L.Pairwise (· > ·) → (∀ p∈L, p.Prime) →
      (∀ p∈L, (p : ℝ) ≤ z) → (∀ p, 0 ≤ g p) → (∀ p∈L, g p < 1) → SieveDimensionBound L z g A κ →
      rosserRemainder g C b L ≤ (L.map (fun p => 1-g p)).prod * B) :
    rosserRemainder s.density C b (descPrimeList (s.prodPrimes z)) ≤ s.eulerProd z * B := by
  let L := descPrimeList (s.prodPrimes z)
  let g := fun p : ℕ => max 0 (s.density p)
  have hp (p : ℕ) (hpL : p∈L) : p.Prime := Nat.prime_of_mem_primeFactors (mem_descPrimeList_iff.mp hpL)
  have hg (p : ℕ) (hpL : p∈L) : g p=s.density p := max_eq_right (s.density_nonneg_of_prime (hp p hpL))
  have hprod := prod_map_descPrimeList (M := ℝ) (s.prodPrimes z)
  have hV : (L.map (fun p => 1-g p)).prod=s.eulerProd z := by
    rw [show L.map (fun p => 1-g p)=L.map (fun p => 1-s.density p) from
      List.map_congr_left (fun p h => by rw [hg p h]),hprod]; rfl
  have hD : SieveDimensionBound L z g A κ := by
    intro w hw hwz
    rw [sieveWindowFactor,show L.map (fun p : ℕ => if w≤(p:ℝ) then (1-g p)⁻¹ else 1)=
      L.map (fun p : ℕ => if w≤(p:ℝ) then (1-s.density p)⁻¹ else 1) from
      List.map_congr_left (fun p h => by rw [hg p h]),hprod,←Finset.prod_filter]
    exact hd w hw hwz
  have hr := rosserRemainder_congr C b L (fun p hpL => (hg p hpL).symm)
  have h := H L g (descPrimeList_pairwise_gt _) hp (fun p h => hpz p (mem_descPrimeList_iff.mp h))
    (fun _ => le_max_left ..) (fun p h => (hg p h).trans_lt (s.density_lt_one_of_prime (hp p h))) hD
  rw [hV] at h
  exact hr.le.trans h

end AnalyticNumberTheory.SieveMethods
