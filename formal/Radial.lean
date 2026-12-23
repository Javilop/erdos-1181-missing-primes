module

public import Packing

@[expose] public section
set_option autoImplicit false

/-!
# A quadratic test function for the finite Hamming packing bound

On levels u through u + L we use the weight t^i (i + 1) (L + 1 - i),
where i is the offset from u. The quadratic factor vanishes at both
adjacent exterior indices. Its second difference is -2, and its minimum
on the band is L + 1. This gives a uniform recurrence with factor
2 - 2 / (L + 1), including the singleton band L = 0.
-/

noncomputable section
namespace Packing

open Finset
variable {q n : ℕ}

/-- Hamming weight relative to a designated zero symbol. -/
def weight (a : Fin q) (x : Word q n) := (univ.filter fun i => x i ≠ a).card

private lemma weight_change (a b : Fin q) (x : Word q n) (i : Fin n) :
    weight a (Function.update x i b) + (if x i ≠ a then 1 else 0) =
    weight a x + (if b ≠ a then 1 else 0) := by
  simp only [weight, card_filter]
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add univ (fun j => if x j ≠ a then 1 else 0)
    (mem_univ i), Function.update_self]
  have h : ∑ j ∈ univ.erase i, (if Function.update x i b j ≠ a then 1 else 0) =
      ∑ j ∈ univ.erase i, (if x j ≠ a then 1 else 0) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h, add_right_comm]

private lemma split_sum {m : ℕ} (p : Fin m → Prop) [DecidablePred p] (A B : ℝ) :
    ∑ i, (if p i then A else B) =
      (univ.filter p).card * A + ((m : ℝ) - (univ.filter p).card) * B := by
  rw [sum_ite]
  have hs : ((univ.filter p).card : ℝ) + (univ.filter fun i => ¬ p i).card = m := by
    exact_mod_cast (card_filter_add_card_filter_not (s := univ) p).trans
      (card_univ.trans (Fintype.card_fin m))
  simp only [sum_const, nsmul_eq_mul, ← eq_sub_of_add_eq' hs]

private lemma replace_sum (a : Fin q) (x : Word q n) (i : Fin n) (f : ℕ → ℝ) :
    ∑ b, f (weight a (Function.update x i b)) =
    if x i ≠ a then f (weight a x - 1) + (q - (1:ℝ)) * f (weight a x)
    else f (weight a x) + (q - (1:ℝ)) * f (weight a x + 1) := by
  have aux (A B : ℝ) : ∑ b : Fin q, (if b = a then A else B) = A + (q - (1:ℝ)) * B := by
    rw [split_sum]
    simp [filter_eq']
  split_ifs with h
  · rw [← aux]
    refine sum_congr rfl fun b _ => ?_
    have he := weight_change a b x i
    split_ifs with hb
    · subst b
      simp [h] at he
      congr 1
      omega
    · simp [h, hb] at he
      rw [he]
  · rw [← aux]
    refine sum_congr rfl fun b _ => ?_
    have he := weight_change a b x i
    split_ifs with hb <;> simp [h, hb] at he ⊢ <;> rw [he]

/-- The three exact multiplicities for a radial function. -/
theorem adjacency_radial (a : Fin q) (x : Word q n) (f : ℕ → ℝ) :
    adjacency (fun y => f (weight a y)) x =
    (weight a x : ℝ) * f (weight a x - 1) +
      (weight a x : ℝ) * (q - (2 : ℝ)) * f (weight a x) +
      ((q : ℝ) - 1) * (n - (weight a x : ℝ)) * f (weight a x + 1) := by
  simp only [adjacency, shift, replace_sum, split_sum]
  unfold weight
  ring

/-- A quadratic profile restricted to the band of weights u through u + L. -/
def band (u L : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  if u ≤ j ∧ j ≤ u + L then
    t ^ (j-u) * (((j-u : ℕ) : ℝ) + 1) * (L + 1 - ((j-u : ℕ) : ℝ))
  else 0

variable {u L j : ℕ} {t : ℝ}

theorem band_nonneg (ht : 0 < t) (u L j : ℕ) : 0 ≤ band u L t j := by
  unfold band
  split_ifs with h
  · have hi : ((j-u : ℕ) : ℝ) ≤ L := by exact_mod_cast (show j-u ≤ L by omega)
    have hh : 0 ≤ L + 1 - ((j-u : ℕ) : ℝ) := by linarith
    positivity
  · exact le_rfl

private lemma prev (hu : 1 ≤ u) (hj : u ≤ j) (hr : j ≤ u+L) :
    t * band u L t (j-1) =
    t ^ (j-u) * ((j-u : ℕ) : ℝ) * (L + 2 - ((j-u : ℕ) : ℝ)) := by
  by_cases he : j = u
  · subst j
    simp [band, show ¬u ≤ u-1 by omega]
  rw [band, ite_eq_left (by omega), show j-u = (j-1-u)+1 by omega, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

private lemma next_val (hj : u ≤ j) (hr : j ≤ u+L) :
    band u L t (j+1) =
      t ^ (j-u) * t * (((j-u : ℕ) : ℝ) + 2) * (L - ((j-u : ℕ) : ℝ)) := by
  by_cases he : j = u+L
  · subst j
    simp [band]
  rw [band, ite_eq_left (by omega), show j+1-u = (j-u)+1 by omega, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

private lemma profile (a l : ℝ) (ha : 0 ≤ a) (hl : a ≤ l) :
    (2 - 2 / (l + 1)) * ((a + 1) * (l + 1 - a)) ≤
      a * (l + 2 - a) + (a + 2) * (l - a) := by
  have hp : 0 < l + 1 := by linarith
  rw [sub_mul, div_mul_eq_mul_div, sub_le_comm, le_div_iff₀ hp]
  nlinarith only [mul_nonneg ha (sub_nonneg.mpr hl)]

private lemma recurrence (hu : 1 ≤ u) (hj : u ≤ j) (hr : j ≤ u+L)
    (ht : 0 < t) (V : ℝ) (hv : 0 ≤ V) (he : t^2 * V = u) :
    (2 - 2 / (L + (1:ℝ))) * V * t * band u L t j ≤
      u * band u L t (j-1) + V * band u L t (j+1) := by
  have hc := profile ((j-u : ℕ) : ℝ) L (by positivity)
    (by exact_mod_cast (show j-u ≤ L by omega))
  have hb : (u : ℝ) * band u L t (j-1) =
      V * t * (t * band u L t (j-1)) := by rw [← he]; ring
  rw [hb, prev hu hj hr, next_val hj hr, band, ite_eq_left ⟨hj,hr⟩]
  convert mul_le_mul_of_nonneg_left hc
    (show 0 ≤ V * t * t ^ (j-u) by positivity) using 1 <;> ring

def outerCount (q n u L : ℕ) : ℝ := ((q : ℝ) - 1) * (n - ((u+L : ℕ) : ℝ))

def bandEigen (q n u L : ℕ) (t : ℝ) : ℝ :=
  u * (q - (2 : ℝ)) + (2 - 2 / (L + (1:ℝ))) * outerCount q n u L * t

theorem outerCount_pos (hq : 2 ≤ q) (hr : u + L < n) :
    0 < outerCount q n u L :=
  mul_pos (sub_pos.mpr (by exact_mod_cast (show 1 < q by omega)))
    (sub_pos.mpr (by exact_mod_cast hr))

/-- The pointwise bound on every word, including the two endpoints
of the band and all weights outside it. -/
theorem adjacency_band (a : Fin q) (hq : 2 ≤ q) (hu : 1 ≤ u)
    (hr : u + L < n) (ht : 0 < t) (he : t ^ 2 * outerCount q n u L = u)
    (x : Word q n) :
    bandEigen q n u L t * band u L t (weight a x) ≤
      adjacency (fun y => band u L t (weight a y)) x := by
  rw [adjacency_radial]
  set j := weight a x
  have hn : (j : ℝ) ≤ n := by
    exact_mod_cast (show j ≤ n by
      exact (card_filter_le _ _).trans_eq (card_univ.trans (Fintype.card_fin n)))
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 0 ≤ (q : ℝ) - 1 := by linarith
  have hq2 := sub_nonneg.mpr hq'
  have hb := band_nonneg ht u L
  by_cases hj : u ≤ j ∧ j ≤ u + L
  · have hj1 : (u : ℝ) ≤ j := by exact_mod_cast hj.1
    have hj2 : (j : ℝ) ≤ ((u+L : ℕ) : ℝ) := by exact_mod_cast hj.2
    have hv : outerCount q n u L ≤ (q - (1:ℝ)) * (n - (j : ℝ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hj2 _) hq1
    have ha := recurrence hu hj.1 hj.2 ht _ (outerCount_pos hq hr).le he
    have h1 := mul_le_mul_of_nonneg_right hj1 (hb (j-1))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj1 hq2) (hb j)
    have h3 := mul_le_mul_of_nonneg_right hv (hb (j+1))
    unfold bandEigen
    linarith only [ha, h1, h2, h3]
  · have hz : band u L t j = 0 := by simp [band, hj]
    rw [hz, mul_zero, mul_zero, add_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb _))
      (mul_nonneg (mul_nonneg hq1 (sub_nonneg.mpr hn)) (hb _))

theorem band_nonzero (a : Fin q) (hq : 2 ≤ q) (hr : u + L < n) (t : ℝ) :
    ∃ x : Word q n, band u L t (weight a x) ≠ 0 := by
  let i : Fin n := ⟨u, by omega⟩
  let b : Fin q := if a.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hb : b ≠ a := by
    have hne : b.val ≠ a.val := by
      unfold b
      split_ifs <;> simp only <;> omega
    exact fun h => hne (congrArg Fin.val h)
  let x : Word q n := fun j => if j < i then b else a
  have hx : (univ.filter fun j => x j ≠ a) = Iio i := by
    ext j
    by_cases hj : j < i <;> simp [x, hj, hb]
  refine ⟨x, ?_⟩
  rw [weight, hx, Fin.card_Iio]
  change band u L t u ≠ 0
  simp [band]
  positivity

/-- A direct application of the finite packing bound with the explicit
positive choice of t. The last factor is the volume of a Hamming ball. -/
theorem radial_packing (C : Finset (Word q n)) (D : ℕ) (hD : D ≤ n)
    (hc : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → agreements x y ≤ D)
    (a : Fin q) (hq : 2 ≤ q) (hu : 1 ≤ u) (hr : u + L < n)
    (hgap : (q : ℝ) * D - n <
      bandEigen q n u L (Real.sqrt (u / outerCount q n u L))) :
    (C.card : ℝ) ≤ q * (n - (D : ℝ)) /
      (bandEigen q n u L (Real.sqrt (u / outerCount q n u L)) - (q * (D : ℝ) - n)) *
      (univ.filter fun x : Word q n => weight a x ≤ u + L).card := by
  let t := Real.sqrt (u / outerCount q n u L)
  have hv := outerCount_pos hq hr
  have hp := div_pos (show (0:ℝ) < u by exact_mod_cast (show 0 < u by omega)) hv
  have ht : 0 < t := Real.sqrt_pos.mpr hp
  have he : t^2 * outerCount q n u L = u := by
    unfold t
    rw [Real.sq_sqrt hp.le, div_mul_cancel₀ _ hv.ne']
  refine (hamming_packing C D hD hc (fun x => band u L t (weight a x))
    (fun _ => band_nonneg ht _ _ _) (band_nonzero a hq hr t) _ hgap
    (adjacency_band a hq hu hr ht he)).trans ?_
  have hD' : (D : ℝ) ≤ n := by exact_mod_cast hD
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hD')) (sub_pos.mpr hgap).le)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra hb
  exact (mem_filter.mp hx).2 (by simp [band, hb])

end Packing

end
end
