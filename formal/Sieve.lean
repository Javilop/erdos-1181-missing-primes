module

public import Arithmetic
public import Radial
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

@[expose] public section
set_option autoImplicit false

/-! # A finite sieve for prime divisors of products of consecutive integers -/

namespace Packing
open Finset
variable {k n r : ℕ}

theorem volume (a : Fin k) (hr : r ≤ n) :
    (univ.filter fun x : Word k n => weight a x ≤ r).card ≤ n.choose r * k ^ r := by
  classical
  let U := univ.powersetCard r (α := Fin n)
  let ext (S : Finset (Fin n)) (w : S → Fin k) (i : Fin n) :=
    if hi : i ∈ S then w ⟨i, hi⟩ else a
  let E (S : Finset (Fin n)) := univ.image (ext S)
  have incl : (univ.filter fun x : Word k n => weight a x ≤ r) ⊆ U.biUnion E := by
    intro x hx
    obtain ⟨S, hsub, hh, hcard⟩ := exists_subsuperset_card_eq
      (subset_univ (univ.filter fun i => x i ≠ a))
      (show weight a x ≤ r from (mem_filter.mp hx).2)
      (by simpa using hr)
    refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨hh, hcard⟩, ?_⟩
    refine mem_image.mpr ⟨fun i => x i.val, mem_univ _, ?_⟩
    funext i
    by_cases h : i ∈ S
    · simp [ext, h]
    · have eq : x i = a := by
        by_contra ne
        exact h (hsub (mem_filter.mpr ⟨mem_univ _, ne⟩))
      simp [ext, h, eq]
  calc
    _ ≤ _ := card_le_card incl
    _ ≤ ∑ S ∈ U, (E S).card := card_biUnion_le
    _ ≤ ∑ _S ∈ U, k ^ r := by
      refine sum_le_sum fun S hS => ?_
      have c : S.card = r := (mem_powersetCard.mp hS).2
      exact card_image_le.trans (by simp [c])
    _ = _ := by simp [U, card_powersetCard]

variable {t N D B X u L : ℕ}

noncomputable def lambda (k N u L : ℕ) : ℝ :=
  bandEigen k N u L (Real.sqrt (u / outerCount k N u L))

/-- The arithmetic input, reduction to words, and the explicit spectral estimate. -/
theorem finite_sieve (S : Finset ℕ) (hS : ∀ x ∈ S, x < X)
    (p : Fin t ⊕ Fin N → ℕ) (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime) (hB : ∀ i, B ≤ p i)
    (hX : X ≤ B ^ (t + D + 1)) (hD : D < N)
    (hhit : ∀ x ∈ S, ∀ i, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ p i ∣ x + j)
    (hk : 2 ≤ k) (hu : 1 ≤ u) (hr : u + L < N)
    (hgap : (k : ℝ) * D - N < lambda k N u L) :
    (S.card : ℝ) ≤ (k : ℝ)^t * ((k * (N - (D : ℝ)) /
      (lambda k N u L - (k * (D : ℝ) - N))) * (N.choose (u+L) * (k : ℝ)^(u+L))) := by
  apply prime_hits_bound S hS p hinj hp hB hX hD hhit
  intro C hc
  let a : Fin k := ⟨0, by omega⟩
  have hn : 0 ≤ (N : ℝ) - D := sub_nonneg.mpr (by exact_mod_cast hD.le)
  have he := sub_pos.mpr hgap
  apply (radial_packing C D hD.le hc a hk hu hr hgap).trans
  apply mul_le_mul_of_nonneg_left
  · exact_mod_cast volume a hr.le
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hn) he.le

end Packing

end
