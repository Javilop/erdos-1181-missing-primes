module

public import Weighted
public import RankDiv

public section
set_option autoImplicit false

/-! Independent type checks of the four arithmetic interfaces. -/

open Packing Finset
namespace Interfaces
variable {k N t D B X u L : ℕ}

theorem finite_sieve (S : Finset ℕ) (hS : ∀ x ∈ S, x < X)
    (p : Fin t ⊕ Fin N → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (hB : ∀ i, B ≤ p i)
    (hX : X ≤ B ^ (t + D + 1)) (hD : D < N)
    (hhit : ∀ x ∈ S, ∀ i, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ p i ∣ x + j)
    (hk : 2 ≤ k) (hu : 1 ≤ u) (hr : u + L < N)
    (hgap : (k : ℝ) * D - N < lambda k N u L) :
    (S.card : ℝ) ≤ (k : ℝ)^t * ((k * (N - (D : ℝ)) /
      (lambda k N u L - (k * (D : ℝ) - N))) * (N.choose (u+L) * (k : ℝ)^(u+L))) :=
  Packing.finite_sieve S hS p hinj hp hB hX hD hhit hk hu hr hgap

theorem weighted_sieve (S : Finset ℕ) (X : ℕ) (hS : ∀ x ∈ S, x ≤ X)
    (p : Fin N → ℕ) (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (f : ℕ → Word k N)
    (hf : ∀ x ∈ S, ∀ y ∈ S, ∀ i, f x i = f y i → p i ∣ x - y)
    (m : ℝ) (hm : 0 < m) (hw : ∀ i, m ≤ primeWeight p i)
    (D : ℝ) (hX : Real.log X ≤ D) (hD : D < ∑ i, primeWeight p i)
    (hk : 2 ≤ k) (hu : 1 ≤ u) (hr : u + L < N)
    (hgap : k * D - (∑ i, primeWeight p i) < m * lambda k N u L) :
    (S.card : ℝ) ≤ k * ((∑ i, primeWeight p i) - D) /
      (m * lambda k N u L - (k * D - ∑ i, primeWeight p i)) *
      (N.choose (u+L) * (k : ℝ)^(u+L)) :=
  Packing.weighted_sieve S X hS p hinj hp f hf m hm hw D hX hD hk hu hr hgap

theorem weighted_prime_hits (S : Finset ℕ) (X : ℕ) (hS : ∀ x ∈ S, x ≤ X)
    (p : Fin N → ℕ) (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (hhit : ∀ x ∈ S, ∀ i, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ p i ∣ x + j)
    (m : ℝ) (hm : 0 < m) (hw : ∀ i, m ≤ primeWeight p i)
    (D : ℝ) (hX : Real.log X ≤ D) (hD : D < ∑ i, primeWeight p i)
    (hk : 2 ≤ k) (hu : 1 ≤ u) (hr : u + L < N)
    (hgap : k * D - (∑ i, primeWeight p i) < m * lambda k N u L) :
    (S.card : ℝ) ≤ k * ((∑ i, primeWeight p i) - D) /
      (m * lambda k N u L - (k * D - ∑ i, primeWeight p i)) *
      (N.choose (u+L) * (k : ℝ)^(u+L)) :=
  Packing.weighted_prime_hits S X hS p hinj hp hhit m hm hw D hX hD hk hu hr hgap

theorem det_step {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix (Option ι) (Option ι) ℤ) (p : ι → ℤ)
    (h : ∀ i j, p i ∣ M (some i) j + M none j) :
    (∏ i, p i) ∣ M.det :=
  Packing.prod_dvd_det_of_row_add M p h

end Interfaces

#print axioms Packing.hamming_packing
#print axioms Packing.weightedAdjacency_ge
#print axioms Packing.weighted_adjacency_packing
#print axioms Packing.weighted_hamming_packing
#print axioms Packing.adjacency_radial
#print axioms Packing.band_nonneg
#print axioms Packing.outerCount_pos
#print axioms Packing.adjacency_band
#print axioms Packing.band_nonzero
#print axioms Packing.radial_packing
#print axioms Packing.primes_dvd
#print axioms Packing.agreement_product_dvd
#print axioms Packing.agreement_cap
#print axioms Packing.prime_hits_bound
#print axioms Packing.prime_hits_packing
#print axioms Packing.prime_hits_packing_no_prefix
#print axioms Packing.volume
#print axioms Packing.finite_sieve
#print axioms Packing.weighted_radial
#print axioms Packing.log_agree
#print axioms Packing.weighted_sieve
#print axioms Packing.weighted_prime_hits

end
#print axioms Packing.prod_dvd_det_of_row_add_mul
#print axioms Packing.prod_dvd_det_of_row_add
#print axioms Packing.prod_dvd_det_of_row_sub
