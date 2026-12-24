module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

public section
set_option autoImplicit false

/-!
# A finite second-moment bound for sampling prime coordinates

The outcome space and weights may be arbitrary. The lower bound for the
expected survivor count, the upper bound for the expected close-pair count
and the pointwise packing inequality are inputs. No probabilistic model,
prime number theorem, or geometric packing assertion is assumed as an axiom.
-/

namespace Packing
open Finset

/-- Average the pointwise bound on a finite probability space. -/
theorem sample_moment {ι : Type*} (S : Finset ι) (w R Z : ι → ℝ) (M : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1)
    (hpack : ∀ i ∈ S, R i ^ 2 ≤ M * Z i) :
    (∑ i ∈ S, w i * R i) ^ 2 ≤ M * ∑ i ∈ S, w i * Z i := by
  let μ := ∑ i ∈ S, w i * R i
  have hpoint (i : ι) (hi : i ∈ S) :
      2 * μ * (w i * R i) - μ ^ 2 * w i ≤ M * (w i * Z i) := by
    have h : 2 * μ * R i - μ ^ 2 ≤ M * Z i := by
      linarith only [sq_nonneg (μ - R i), hpack i hi]
    linarith only [mul_le_mul_of_nonneg_left h (hw i hi)]
  have hsum := Finset.sum_le_sum hpoint
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hs] at hsum
  change 2 * μ * μ - μ ^ 2 * 1 ≤ _ at hsum
  change μ ^ 2 ≤ _
  linarith only [hsum]

/-- At sample size 2D the normalized collision coefficient is at most 1/2. -/
theorem sample_coefficient (D : ℕ) (hD : 0 < D) (ρ : ℝ) (hρ : 0 < ρ) :
    (33 / ρ ^ 4) ^ D * (3 * ρ ^ 4 / 32) ^ (2 * D) ≤
      (1 / 2) * (ρ ^ (2 * D)) ^ 2 := by
  calc
    _ = (297 / 1024 : ℝ) ^ D * (ρ ^ (2 * D)) ^ 2 := by
      rw [pow_mul, pow_mul, ← mul_pow, ← pow_mul (ρ ^ 2) D 2,
          Nat.mul_comm D 2, pow_mul (ρ ^ 2) 2 D, ← mul_pow]
      congr 1
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact (pow_le_of_le_one (by norm_num : (0 : ℝ) ≤ 297 / 1024)
        (by norm_num) hD.ne').trans (by norm_num)

/-- A finite collection of outcomes gives the bound on all starts H.
Here K is the loss in passing to a separated class of size N, typically k+1.
R and Z count survivors and close ordered pairs including the diagonal.
The hypotheses on expectations contain the input from independent sampling.
The pointwise hypothesis uses the upper bound for the packing number. -/
theorem sample_count {ι : Type*} (S : Finset ι) (w R Z : ι → ℝ)
    (D : ℕ) (hD : 0 < D) (ρ : ℝ) (hρ : 0 < ρ) (N H K : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hclass : H ≤ K * N)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1)
    (hfirst : N * ρ ^ (2 * D) ≤ ∑ i ∈ S, w i * R i)
    (hpairs : ∑ i ∈ S, w i * Z i ≤
      (∑ i ∈ S, w i * R i) + N ^ 2 * (3 * ρ ^ 4 / 32) ^ (2 * D))
    (hpack : ∀ i ∈ S, R i ^ 2 ≤ (33 / ρ ^ 4) ^ D * Z i) :
    H ≤ 2 * K * (33 / ρ ^ 6) ^ D := by
  let μ := ∑ i ∈ S, w i * R i
  let M := (33 / ρ ^ 4) ^ D
  have hM : 0 < M := by unfold M; positivity
  have hμ : 0 ≤ μ := le_trans (by positivity) hfirst
  have hsq : (N * ρ ^ (2 * D)) ^ 2 ≤ μ ^ 2 :=
    (sq_le_sq₀ (by positivity) hμ).mpr hfirst
  have hcost : M * (N ^ 2 * (3 * ρ ^ 4 / 32) ^ (2 * D)) ≤ (1 / 2) * μ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (sample_coefficient D hD ρ hρ) (sq_nonneg N)
    unfold M
    linarith only [h, hsq]
  have hsec : μ ^ 2 ≤ M * (μ + N ^ 2 * (3 * ρ ^ 4 / 32) ^ (2 * D)) :=
    (sample_moment S w R Z M hw hs hpack).trans (mul_le_mul_of_nonneg_left hpairs hM.le)
  have hbound : μ ≤ 2 * M := by
    by_contra! h
    have hpos : 0 < μ := lt_trans (by positivity) h
    linarith only [hcost, hsec, mul_lt_mul_of_pos_right h hpos]
  have hcount : N ≤ 2 * (33 / ρ ^ 6) ^ D := by
    apply le_of_mul_le_mul_right _ (show 0 < ρ ^ (2 * D) by positivity)
    refine hfirst.trans (hbound.trans_eq ?_)
    unfold M
    rw [mul_assoc, pow_mul, ← mul_pow]
    congr 2
    field_simp
  exact hclass.trans ((mul_le_mul_of_nonneg_left hcount hK).trans_eq (by ring))

end Packing
