module

public import Packing
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Sum

@[expose] public section
set_option autoImplicit false

/-!
# From prime hits to a family of Hamming codes

A prime coordinate is labelled by a position in the interval it divides.
The labels on the first t primes determine a class. Inside each class the
remaining N labels satisfy a distance constraint, since agreement on too
many primes makes the product of those primes exceed any possible gap.

No uniqueness of the chosen positions, or lower bound on primes relative
to the alphabet size, is required.
-/

namespace Packing
open Finset

variable {k t N D B X : ℕ}

/-- Distinct prime divisors can be multiplied without multiplicities. -/
lemma primes_dvd {ι : Type} (p : ι → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (A : Finset ι) (d : ℕ)
    (hd : ∀ i ∈ A, p i ∣ d) : (∏ i ∈ A, p i) ∣ d := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [prod_insert ha]
    have hcop : (p a).Coprime (∏ i ∈ A, p i) := by
      exact Nat.Coprime.prod_right fun i hi =>
        (Nat.coprime_primes (hp a) (hp i)).mpr fun e => ha (hinj e ▸ hi)
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (mem_insert_self ..))
      (ih fun i hi => hd i (mem_insert_of_mem hi))

/-- If two integers have the same prefix, the product of all
prefix primes and all agreeing suffix primes divides their truncated difference. -/
theorem agreement_product_dvd (p : Fin t ⊕ Fin N → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (x y : ℕ) (a b : Fin t ⊕ Fin N → Fin k)
    (hx : ∀ i, p i ∣ x + ((a i).val + 1))
    (hy : ∀ i, p i ∣ y + ((b i).val + 1))
    (he : (fun i => a (.inl i)) = (fun i => b (.inl i))) :
    (∏ i ∈ univ.disjSum (univ.filter fun j => a (.inr j) = b (.inr j)), p i) ∣ x - y := by
  apply primes_dvd p hinj hp
  intro i hi
  have hag : a i = b i := by
    cases i with
    | inl j => exact congrFun he j
    | inr j => exact (mem_filter.mp (inr_mem_disjSum.mp hi)).2
  have hu := hx i
  rw [hag] at hu
  simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hu (hy i)

/-- The numerical cut-off forces at most D suffix agreements in each class. -/
theorem agreement_cap (p : Fin t ⊕ Fin N → ℕ)
    (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime) (hB : ∀ i, B ≤ p i)
    (hX : X ≤ B ^ (t + D + 1))
    (x y : ℕ) (hxX : x < X) (hyX : y < X) (hne : x ≠ y)
    (a b : Fin t ⊕ Fin N → Fin k)
    (hx : ∀ i, p i ∣ x + ((a i).val + 1))
    (hy : ∀ i, p i ∣ y + ((b i).val + 1))
    (he : (fun i => a (.inl i)) = (fun i => b (.inl i))) :
    agreements (fun i => a (.inr i)) (fun i => b (.inr i)) ≤ D := by
  let A : Finset (Fin t ⊕ Fin N) := univ.disjSum (univ.filter fun j => a (.inr j) = b (.inr j))
  have small : (∏ i ∈ A, p i) < X := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hdiv := agreement_product_dvd p hinj hp y x b a hy hx he.symm
      have hd : (∏ i ∈ A, p i) ∣ y - x := by simpa only [A, eq_comm] using hdiv
      exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd).trans_lt (by omega)
    · have hd := agreement_product_dvd p hinj hp x y a b hx hy he
      exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) hd).trans_lt (by omega)
  have hpos : B > 0 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_pow (Nat.succ_ne_zero _)] at hX
    omega
  by_contra! h
  have hcard : t + D + 1 ≤ A.card := by
    rw [show A.card = t + agreements (fun i => a (.inr i)) (fun i => b (.inr i)) by
      simp only [A, card_disjSum, card_univ, Fintype.card_fin, agreements]]
    omega
  refine small.not_ge (hX.trans ((Nat.pow_le_pow_right hpos hcard).trans ?_))
  rw [← prod_const]
  exact prod_le_prod fun i _ => hB i

/-- Lift any uniform packing estimate to the integers. The first t
coordinates cost at most k^t, including the empty prefix when t = 0. -/
theorem prime_hits_bound (S : Finset ℕ) (hS : ∀ x ∈ S, x < X)
    (p : Fin t ⊕ Fin N → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (hB : ∀ i, B ≤ p i)
    (hX : X ≤ B ^ (t + D + 1)) (hD : D < N)
    (hhit : ∀ x ∈ S, ∀ i, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ p i ∣ x + j)
    (R : ℝ) (hpack : ∀ C : Finset (Word k N),
      (∀ a ∈ C, ∀ b ∈ C, a ≠ b → agreements a b ≤ D) → (C.card : ℝ) ≤ R) :
    (S.card : ℝ) ≤ (k : ℝ) ^ t * R := by
  classical
  have hits (x : S) (i) : ∃ j : Fin k, p i ∣ x.val + (j.val + 1) := by
    obtain ⟨j, hj, hjk, hdiv⟩ := hhit x.val x.property i
    refine ⟨⟨j - 1, by omega⟩, ?_⟩
    simpa only [Nat.sub_add_cancel hj] using hdiv
  choose a ha using hits
  let f : S → Word k t := fun x j => a x (.inl j)
  let w : S → Word k N := fun x j => a x (.inr j)
  have bound (b : Word k t) : ((S.attach.filter fun x => f x = b).card : ℝ) ≤ R := by
    let T := S.attach.filter fun x => f x = b
    have hc (x) (hx : x ∈ T) (y) (hy : y ∈ T) (hne : x ≠ y) : agreements (w x) (w y) ≤ D :=
      agreement_cap p hinj hp hB hX x.val y.val (hS _ x.property) (hS _ y.property)
        (fun h => hne (Subtype.ext h)) (a x) (a y) (ha x) (ha y)
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have hw : Set.InjOn w T := by
      intro x hx y hy he
      by_contra hne
      have h := hc x hx y hy hne
      rw [he] at h
      exact hD.not_ge (by simpa [agreements] using h)
    change (T.card : ℝ) ≤ R
    rw [← card_image_of_injOn hw]
    apply hpack
    rintro u hu v hv hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    exact hc x hx y hy fun he => hne (congrArg w he)
  have hf : Set.MapsTo f S.attach (univ : Finset (Word k t)) := fun _ _ => mem_univ _
  rw [← card_attach, card_eq_sum_card_fiberwise hf, Nat.cast_sum]
  refine (sum_le_sum (fun b _ => bound b)).trans_eq ?_
  simp [nsmul_eq_mul, Word]

/-- A direct arithmetic application of the finite Hamming packing theorem.
The primes can be chosen independently of S whenever they all hit each
interval. The first t primes determine the partition. -/
theorem prime_hits_packing (S : Finset ℕ) (hS : ∀ x ∈ S, x < X)
    (p : Fin t ⊕ Fin N → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (hB : ∀ i, B ≤ p i)
    (hX : X ≤ B ^ (t + D + 1)) (hD : D < N)
    (hhit : ∀ x ∈ S, ∀ i, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ p i ∣ x + j)
    (g : Word k N → ℝ) (hg : ∀ u, 0 ≤ g u) (hne : ∃ u, g u ≠ 0)
    (L : ℝ) (hL : (k : ℝ) * D - N < L)
    (hadj : ∀ u, L * g u ≤ adjacency g u) :
    (S.card : ℝ) ≤ (k : ℝ) ^ t * (k * (N - (D : ℝ)) / (L - (k * (D : ℝ) - N)) *
      (univ.filter fun u => g u ≠ 0).card) :=
  prime_hits_bound S hS p hinj hp hB hX hD hhit _
    fun C hc => hamming_packing C D hD.le hc g hg hne L hL hadj

/-- Without partitioning, only N prime coordinates are needed. -/
theorem prime_hits_packing_no_prefix (S : Finset ℕ) (hS : ∀ x ∈ S, x < X)
    (p : Fin N → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (hB : ∀ i, B ≤ p i)
    (hX : X ≤ B ^ (D + 1)) (hD : D < N)
    (hhit : ∀ x ∈ S, ∀ i, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ p i ∣ x + j)
    (g : Word k N → ℝ) (hg : ∀ u, 0 ≤ g u) (hne : ∃ u, g u ≠ 0)
    (L : ℝ) (hL : (k : ℝ) * D - N < L)
    (hadj : ∀ u, L * g u ≤ adjacency g u) :
    (S.card : ℝ) ≤ k * (N - (D : ℝ)) / (L - (k * (D : ℝ) - N)) *
      (univ.filter fun u => g u ≠ 0).card := by
  let e : Fin 0 ⊕ Fin N → Fin N := Sum.elim Fin.elim0 id
  have he : Function.Injective e := by
    rintro (a | a) (b | b) h
    · exact Fin.elim0 a
    · exact Fin.elim0 a
    · exact Fin.elim0 b
    · exact congrArg Sum.inr (show a = b from h)
  simpa only [pow_zero, one_mul] using
    prime_hits_packing S hS (p ∘ e) (hinj.comp he) (fun i => hp (e i))
      (fun i => hB (e i)) (by simpa only [zero_add] using hX) hD
      (fun x hx i => hhit x hx (e i)) g hg hne L hL hadj

end Packing

end
