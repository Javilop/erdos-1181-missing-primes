module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
set_option autoImplicit false

/-!
# A finite support bound in the Hamming scheme

The argument uses the Delsarte linear programming method in the adjacency
form of Navon and Samorodnitsky. We construct all characters directly from
complex exponentials. The shift operator includes unchanged coordinates,
so its symbol on a pair of words is q times their number of agreements.
The Gram expansion gives a lower bound from equal frequencies, whereas
the agreement constraint gives an upper bound from equal codewords.
-/

noncomputable section
namespace Packing
open Finset Complex
open scoped ComplexConjugate

variable {q n : ℕ}

private def root (a : Fin q) : ℂ :=
  exp ((a.val : ℂ) / q * (2 * Real.pi * I))

private lemma unit_root (a : Fin q) : root a * conj (root a) = 1 := by
  unfold root
  rw [← exp_conj, ← exp_add]
  have h2 : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
  simp [map_mul, map_div₀, h2]

private lemma root_pow (a : Fin q) : root a ^ q = 1 := by
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt a.isLt))
  unfold root
  rw [← exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ hn, exp_nat_mul, exp_two_pi_mul_I, one_pow]

private lemma inj_root {a b : Fin q} (h : root a = root b) : a = b := by
  obtain ⟨z, hz⟩ := exp_eq_exp_iff_exists_int.mp h
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt a.isLt))
  have hp : (2 * Real.pi * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [← add_mul] at hz
  have hv := mul_right_cancel₀ hp hz
  rw [div_eq_iff hn, add_mul, div_mul_cancel₀ _ hn] at hv
  have hZ : (a.val : ℤ) = b.val + z * q := by exact_mod_cast hv
  have ha := a.isLt
  have hb := b.isLt
  have h0 : z = 0 := by
    by_contra he
    rcases lt_or_gt_of_ne he with hl | hl
    · have h1 := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) (Int.natCast_nonneg q)
      omega
    · have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) (Int.natCast_nonneg q)
      omega
  rw [h0, zero_mul, add_zero] at hZ
  exact Fin.ext (by exact_mod_cast hZ)

private lemma ortho {a b : Fin q} (hab : a ≠ b) :
    ∑ t : Fin q, (root a * conj (root b)) ^ t.val = 0 := by
  let z := root a * conj (root b)
  have hz : z ≠ 1 := by
    intro he
    apply hab
    apply inj_root
    calc
      root a = root a * (root b * conj (root b)) := by rw [unit_root, mul_one]
      _ = z * root b := by unfold z; ring
      _ = root b := by rw [he, one_mul]
  have hq : z ^ q = 1 := by
    simp [z, mul_pow, ← map_pow, root_pow]
  rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j)]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hz)
  rw [geom_sum_mul, hq, sub_self]

abbrev Word (q n : ℕ) := Fin n → Fin q

def agreements (x y : Word q n) := (univ.filter fun i => x i = y i).card

private def char (u x : Word q n) := ∏ i, root (x i) ^ (u i).val

private def entry (u x y : Word q n) := char u x * conj (char u y)

private lemma entry_eq (u x y : Word q n) :
    entry u x y = ∏ i, (root (x i) * conj (root (y i))) ^ (u i).val := by
  simp only [entry, char, map_prod, map_pow, ← prod_mul_distrib, mul_pow]

private lemma diag (u x : Word q n) : entry u x x = 1 := by
  simp [entry_eq, unit_root]

private lemma symbol (u x y : Word q n) (i : Fin n) :
    ∑ t : Fin q, entry (Function.update u i t) x y =
      if x i = y i then (q : ℂ) * entry u x y else 0 := by
  let z := fun j => root (x j) * conj (root (y j))
  have aux (t : Fin q) : entry (Function.update u i t) x y =
      z i ^ t.val * ∏ j ∈ univ.erase i, z j ^ (u j).val := by
    rw [entry_eq, ← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [aux, ← sum_mul]
  split_ifs with he
  · have hz : z i = 1 := by simp [z, he, unit_root]
    have hu := aux (u i)
    simp only [Function.update_eq_self, hz, one_pow, one_mul] at hu
    simp [hz, hu]
  · rw [ortho he, zero_mul]

def shift (g : Word q n → ℝ) (u : Word q n) :=
  ∑ i, ∑ t, g (Function.update u i t)

/-- The Hamming adjacency operator. Each coordinate replacement includes the
unchanged symbol once, so the final subtraction removes exactly n loops. -/
def adjacency (g : Word q n → ℝ) (u : Word q n) :=
  shift g u - n * g u

private def transform (g : Word q n → ℝ) (x y : Word q n) :=
  ∑ u, (g u : ℂ) * entry u x y

private lemma switch (i : Fin n) (g : Word q n → ℝ) (x y : Word q n) :
    ∑ u, ∑ t, (g (Function.update u i t) : ℂ) * entry u x y =
    ∑ u, ∑ t, (g u : ℂ) * entry (Function.update u i t) x y := by
  let f : Word q n × Fin q → Word q n × Fin q :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have hf : Function.Involutive f := by
    rintro ⟨u,t⟩
    simp [f]
  let a := fun p : Word q n × Fin q => (g p.1 : ℂ) * entry (f p).1 x y
  have he := Fintype.sum_equiv (hf.toPerm f) (fun p => a (f p)) a (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa only [a, hf _] using he

private lemma shift_transform (g : Word q n → ℝ) (x y : Word q n) :
    transform (shift g) x y = (q : ℂ) * agreements x y * transform g x y := by
  unfold transform shift
  simp only [ofReal_sum, sum_mul]
  rw [sum_comm]
  simp only [switch, ← mul_sum, symbol]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_sum, ← sum_filter]
  simp [agreements, mul_comm, mul_left_comm, mul_assoc]

private lemma reorder {A B : Type} (s : Finset A) (t : Finset B) (f : A → A → B → B → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, ∑ u ∈ t, ∑ v ∈ t, f x y u v =
    ∑ u ∈ t, ∑ v ∈ t, ∑ x ∈ s, ∑ y ∈ s, f x y u v := by
  simp_rw [← sum_product' s s, ← sum_product' t t]
  rw [sum_comm]

private def gram (C : Finset (Word q n)) (u v : Word q n) :=
  normSq (∑ x ∈ C, char u x * conj (char v x))

private lemma gram_self (C : Finset (Word q n)) (u : Word q n) :
    gram C u u = (C.card : ℝ)^2 := by
  unfold gram
  change normSq (∑ x ∈ C, entry u x x) = _
  simp [diag, sq]

private lemma energy (C : Finset (Word q n)) (h g : Word q n → ℝ) :
    ∑ x ∈ C, ∑ y ∈ C, (transform h x y * conj (transform g x y)).re =
    ∑ u, ∑ v, h u * g v * gram C u v := by
  unfold transform
  simp only [map_sum, sum_mul, mul_sum, re_sum]
  rw [reorder, sum_comm (s := univ)]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  let z := fun x => char u x * conj (char v x)
  have he (x y : Word q n) :
      (h u : ℂ) * entry u x y * conj ((g v : ℂ) * entry v x y) =
      (h u : ℂ) * g v * (z x * conj (z y)) := by
    simp only [entry, z, map_mul, conj_ofReal, starRingEnd_self_apply]
    ring
  simp only [he, ← re_sum, ← mul_sum, ← map_sum, ← sum_mul, mul_conj]
  simp [gram, z]

private lemma lower (C : Finset (Word q n)) (h g : Word q n → ℝ)
    (δ : ℝ) (hd : 0 < δ) (hg : ∀ u, 0 ≤ g u) (hh : ∀ u, δ * g u ≤ h u) :
    (C.card : ℝ)^2 * δ * (∑ u, g u ^ 2) ≤
    ∑ x ∈ C, ∑ y ∈ C, (transform h x y * conj (transform g x y)).re := by
  rw [energy, mul_sum]
  refine sum_le_sum fun u _ => ?_
  have hu := (mul_nonneg hd.le (hg u)).trans (hh u)
  have hn (v) (_ : v ∈ univ) : 0 ≤ h u * g v * gram C u v :=
    mul_nonneg (mul_nonneg hu (hg v)) (normSq_nonneg _)
  refine le_trans ?_ (single_le_sum hn (mem_univ u))
  rw [gram_self]
  calc
    _ = δ * g u * g u * (C.card : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hh u) (hg u)) (sq_nonneg _)

private lemma upper (C : Finset (Word q n)) (g : Word q n → ℝ)
    (D : ℕ) (hc : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → agreements x y ≤ D) :
    ∑ x ∈ C, ∑ y ∈ C, (transform (fun u => shift g u - q * D * g u) x y *
        conj (transform g x y)).re ≤
    C.card * (q * (n - (D : ℝ)) * (∑ u, g u)^2) := by
  have he (x y : Word q n) :
      (transform (fun u => shift g u - q * D * g u) x y * conj (transform g x y)).re =
      q * ((agreements x y : ℝ) - D) * normSq (transform g x y) := by
    have hh : transform (fun u => shift g u - q * D * g u) x y =
        transform (shift g) x y - (q : ℂ) * D * transform g x y := by
      simp only [transform, ofReal_sub, ofReal_mul, ofReal_natCast, sub_mul, sum_sub_distrib,
        mul_sum, mul_assoc]
    rw [hh, shift_transform, ← sub_mul, mul_assoc, mul_conj, ← mul_sub]
    simp
  rw [← nsmul_eq_mul C.card, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  calc
    _ ≤ ∑ y ∈ C, if x = y then q * (n - (D : ℝ)) * (∑ u, g u)^2 else 0 := by
      refine sum_le_sum fun y hy => ?_
      rw [he]
      split_ifs with h
      · subst y
        simp [transform, diag, ← ofReal_sum, agreements, sq]
      · have hb : (agreements x y : ℝ) ≤ D := by exact_mod_cast hc x hx y hy h
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hb)) (normSq_nonneg _)
    _ = _ := by simp [hx]

/-- Finite Hamming packing bound, with no restriction that q be prime.
All real functions on the word space satisfying the pointwise inequality
are allowed. The numerator q (n - D) equals n (q - 1) - (q D - n). -/
theorem hamming_packing (C : Finset (Word q n)) (D : ℕ) (hD : D ≤ n)
    (hc : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → agreements x y ≤ D)
    (g : Word q n → ℝ) (hg : ∀ u, 0 ≤ g u) (hne : ∃ u, g u ≠ 0)
    (L : ℝ) (hL : (q : ℝ) * D - n < L)
    (hadj : ∀ u, L * g u ≤ adjacency g u) :
    (C.card : ℝ) ≤ q * (n - (D : ℝ)) / (L - (q * (D : ℝ) - n)) *
      (univ.filter fun u => g u ≠ 0).card := by
  let δ := L - (q * (D : ℝ) - n)
  let s := univ.filter fun u => g u ≠ 0
  let M := (q : ℝ) * (n - (D : ℝ))
  have hd : 0 < δ := sub_pos.mpr hL
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hD))
  have hh (u) : δ * g u ≤ shift g u - q * D * g u := by
    have hu := hadj u
    unfold adjacency at hu
    unfold δ
    linarith only [hu]
  have hcs : (∑ u, g u)^2 ≤ (s.card : ℝ) * (∑ u, g u ^ 2) := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) g
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    have h1 : ∑ u ∈ s, g u = ∑ u, g u := sum_filter_ne_zero _
    have h2 : ∑ u ∈ s, g u ^ 2 = ∑ u, g u ^ 2 := by
      exact sum_filter_of_ne fun u _ hu hx => hu (by simp [hx])
    rwa [h1, h2] at h
  obtain ⟨u, hu⟩ := hne
  have hpos : 0 < ∑ u, g u ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hu)
      (single_le_sum (f := fun x => g x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ u))
  change (C.card : ℝ) ≤ M / δ * s.card
  by_cases he : C.card = 0
  · rw [he, Nat.cast_zero]
    positivity
  have hC : (0 : ℝ) < C.card := by exact_mod_cast Nat.pos_of_ne_zero he
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  apply le_of_mul_le_mul_right _ (mul_pos hC hpos)
  calc
    _ = (C.card : ℝ)^2 * δ * (∑ u, g u ^ 2) := by ring
    _ ≤ C.card * (M * (∑ u, g u)^2) :=
      (lower C _ g δ hd hg hh).trans (upper C g D hc)
    _ ≤ C.card * (M * (s.card * (∑ u, g u^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hm) hC.le
    _ = _ := by ring

/-! ## Coordinate weights -/

/-- The total weight of the coordinates on which two words agree. -/
def weightedAgreements (w : Fin n → ℝ) (x y : Word q n) :=
  ∑ i with x i = y i, w i

def weightedShift (w : Fin n → ℝ) (g : Word q n → ℝ) (u : Word q n) :=
  ∑ i, w i * ∑ t, g (Function.update u i t)

/-- Weight each edge by the weight of the coordinate it changes. -/
def weightedAdjacency (w : Fin n → ℝ) (g : Word q n → ℝ) (u : Word q n) :=
  weightedShift w g u - (∑ i, w i) * g u

/-- Decompose the edge weights as a constant part plus a nonnegative remainder.
The unchanged symbol cancels separately at each coordinate. -/
theorem weightedAdjacency_ge (w : Fin n → ℝ) (m : ℝ) (hw : ∀ i, m ≤ w i)
    (g : Word q n → ℝ) (hg : ∀ u, 0 ≤ g u) (u : Word q n) :
    m * adjacency g u ≤ weightedAdjacency w g u := by
  let d := fun i : Fin n => (∑ t, g (Function.update u i t)) - g u
  have hd (i : Fin n) : 0 ≤ d i := by
    apply sub_nonneg.mpr
    have hh := single_le_sum (f := fun t => g (Function.update u i t))
      (fun _ _ => hg _) (mem_univ (u i))
    simpa using hh
  have hu : adjacency g u = ∑ i, d i := by
    simp [adjacency, shift, d, sum_sub_distrib]
  have hv : weightedAdjacency w g u = ∑ i, w i * d i := by
    simp only [weightedAdjacency, weightedShift, d, mul_sub, sum_sub_distrib, sum_mul]
  rw [hu, hv, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (hd i)

private lemma weighted_symbol (w : Fin n → ℝ) (g : Word q n → ℝ) (x y : Word q n) :
    transform (weightedShift w g) x y =
      (q : ℂ) * weightedAgreements w x y * transform g x y := by
  have aux (i : Fin n) :
      ∑ u, ((w i * ∑ t, g (Function.update u i t) : ℝ) : ℂ) * entry u x y =
        if x i = y i then (w i : ℂ) * (q * transform g x y) else 0 := by
    simp only [ofReal_mul, mul_assoc, ← mul_sum]
    simp only [ofReal_sum, sum_mul, switch, ← mul_sum, symbol]
    split_ifs
    · simp [transform, mul_sum, mul_left_comm]
    · simp
  unfold transform weightedShift
  simp only [ofReal_sum, sum_mul]
  rw [sum_comm]
  change (∑ i, ∑ u, ((w i * ∑ t, g (Function.update u i t) : ℝ) : ℂ) * entry u x y) =
    (q : ℂ) * weightedAgreements w x y * transform g x y
  simp only [aux, ← sum_filter, ← sum_mul, ← ofReal_sum, weightedAgreements]
  ring

/-- A support bound from two test functions. Only their pointwise comparison
and the sign and diagonal value of the transformed product are used. -/
private lemma support_bound (C : Finset (Word q n)) (g h : Word q n → ℝ)
    (hg : ∀ u, 0 ≤ g u) (hne : ∃ u, g u ≠ 0) (δ M : ℝ)
    (hd : 0 < δ) (hm : 0 ≤ M) (hh : ∀ u, δ * g u ≤ h u)
    (ht : ∀ x ∈ C, ∀ y ∈ C,
      (transform h x y * conj (transform g x y)).re ≤
      if x = y then M * (∑ u, g u)^2 else 0) :
    (C.card : ℝ) ≤ M / δ * (univ.filter fun u => g u ≠ 0).card := by
  let s := univ.filter fun u => g u ≠ 0
  have hc : (C.card : ℝ)^2 * δ * (∑ u, g u^2) ≤ C.card * (M * (∑ u, g u)^2) := by
    refine (lower C h g δ hd hg hh).trans ?_
    rw [← nsmul_eq_mul C.card, ← sum_const]
    apply sum_le_sum
    intro x hx
    exact (sum_le_sum (ht x hx)).trans_eq (by simp [hx])
  have hs : (∑ u, g u)^2 ≤ (s.card : ℝ) * (∑ u, g u ^ 2) := by
    have h1 : ∑ u ∈ s, g u = ∑ u, g u := sum_filter_ne_zero _
    have h2 : ∑ u ∈ s, g u ^ 2 = ∑ u, g u ^ 2 :=
      sum_filter_of_ne fun u _ hu hx => hu (by simp [hx])
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, h1, h2] using
      sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) g
  obtain ⟨u, hu⟩ := hne
  have hp : 0 < ∑ v, g v ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hu)
      (single_le_sum (f := fun v => g v ^ 2) (fun _ _ => sq_nonneg _) (mem_univ u))
  by_cases he : C.card = 0
  · rw [he, Nat.cast_zero]
    positivity
  have hC : (0 : ℝ) < C.card := by exact_mod_cast Nat.pos_of_ne_zero he
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  apply le_of_mul_le_mul_right _ (mul_pos hC hp)
  calc
    _ = (C.card : ℝ)^2 * δ * (∑ u, g u ^ 2) := by ring
    _ ≤ C.card * (M * (s.card * (∑ u, g u^2))) :=
      hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hm) hC.le)
    _ = _ := by unfold s; ring

/-- A weighted Hamming bound with a pointwise test for the weighted
adjacency operator. The threshold D can be any real number at most
the total coordinate weight. -/
theorem weighted_adjacency_packing (C : Finset (Word q n)) (w : Fin n → ℝ)
    (D : ℝ) (hD : D ≤ ∑ i, w i)
    (hc : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → weightedAgreements w x y ≤ D)
    (g : Word q n → ℝ) (hg : ∀ u, 0 ≤ g u) (hne : ∃ u, g u ≠ 0)
    (L : ℝ) (hL : (q : ℝ) * D - (∑ i, w i) < L)
    (hadj : ∀ u, L * g u ≤ weightedAdjacency w g u) :
    (C.card : ℝ) ≤ q * ((∑ i, w i) - D) / (L - (q * D - (∑ i, w i))) *
      (univ.filter fun u => g u ≠ 0).card := by
  let h := fun u => weightedShift w g u - q * D * g u
  refine support_bound C g h hg hne _ _ (sub_pos.mpr hL)
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hD)) ?_ ?_
  · intro u
    have ha := hadj u
    unfold weightedAdjacency at ha
    unfold h
    linarith only [ha]
  intro x hx y hy
  have hxy : transform h x y =
      (q : ℂ) * (weightedAgreements w x y - (D : ℂ)) * transform g x y := by
    rw [mul_sub, sub_mul, ← weighted_symbol]
    simp only [transform, h, ofReal_sub, ofReal_mul, ofReal_natCast, sub_mul,
      sum_sub_distrib, mul_sum, mul_assoc]
  rw [hxy, mul_assoc, mul_conj]
  have hr : ((q : ℂ) * (weightedAgreements w x y - (D : ℂ)) *
      (normSq (transform g x y) : ℂ)).re =
      q * (weightedAgreements w x y - D) * normSq (transform g x y) := by simp
  rw [hr]
  split_ifs with he
  · subst y
    simp [weightedAgreements, transform, diag, ← ofReal_sum, sq]
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (sub_nonpos.mpr (hc x hx y hy he))) (normSq_nonneg _)

/-- Coordinate weights bounded below by m permit any ordinary adjacency
test. Only the eigenvalue lower bound is scaled by m. -/
theorem weighted_hamming_packing (C : Finset (Word q n)) (w : Fin n → ℝ)
    (m : ℝ) (hm : 0 < m) (hw : ∀ i, m ≤ w i) (D : ℝ) (hD : D ≤ ∑ i, w i)
    (hc : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → weightedAgreements w x y ≤ D)
    (g : Word q n → ℝ) (hg : ∀ u, 0 ≤ g u) (hne : ∃ u, g u ≠ 0)
    (L : ℝ) (hL : (q : ℝ) * D - (∑ i, w i) < m * L)
    (hadj : ∀ u, L * g u ≤ adjacency g u) :
    (C.card : ℝ) ≤ q * ((∑ i, w i) - D) / (m * L - (q * D - (∑ i, w i))) *
      (univ.filter fun u => g u ≠ 0).card := by
  refine weighted_adjacency_packing C w D hD hc g hg hne (m * L) hL ?_
  intro u
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hadj u) hm.le).trans (weightedAdjacency_ge w m hw g hg u)

end Packing

end
end
