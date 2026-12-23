module

public import Sieve

@[expose] public section
set_option autoImplicit false

/-! # A second finite sieve with logarithmic coordinate weights -/
open Finset
namespace Packing
variable {k N u L : ℕ}

theorem weighted_radial (C : Finset (Word k N)) (w : Fin N → ℝ)
    (m : ℝ) (hm : 0 < m) (hw : ∀ i, m ≤ w i) (D : ℝ) (hD : D ≤ ∑ i, w i)
    (hc : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → weightedAgreements w x y ≤ D)
    (hk : 2 ≤ k) (hu : 1 ≤ u) (hr : u + L < N)
    (hgap : (k : ℝ) * D - (∑ i, w i) < m * lambda k N u L) :
    (C.card : ℝ) ≤ k * ((∑ i, w i) - D) /
      (m * lambda k N u L - (k * D - ∑ i, w i)) * (N.choose (u+L) * (k : ℝ)^(u+L)) := by
  let a : Fin k := ⟨0, by omega⟩
  let t := Real.sqrt (u / outerCount k N u L)
  have hv := outerCount_pos hk hr
  have ht := Real.sqrt_pos.mpr
    (div_pos (show (0:ℝ) < u by exact_mod_cast (show 0 < u by omega)) hv)
  have he : t^2 * outerCount k N u L = u := by
    unfold t
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hv.ne']
  refine (weighted_hamming_packing C w m hm hw D hD hc (fun x => band u L t (weight a x))
    (fun _ => band_nonneg ht _ _ _) (band_nonzero a hk hr t) _ hgap
    (adjacency_band a hk hu hr ht he)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hD)) (sub_pos.mpr hgap).le)
  refine le_trans ?_ (show ((univ.filter fun x : Word k N => weight a x ≤ u + L).card : ℝ)
      ≤ (N.choose (u+L) * (k : ℝ)^(u+L)) by exact_mod_cast volume a hr.le)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra hb
  exact (mem_filter.mp hx).2 (by simp [band, hb])

noncomputable def primeWeight (p : Fin N → ℕ) (i : Fin N) := Real.log (p i)

lemma log_agree {x y X : ℕ} (h : x ≠ y) (hx : x ≤ X) (hy : y ≤ X)
    (p : Fin N → ℕ) (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (a b : Word k N) (cong : ∀ i, a i = b i → p i ∣ x - y ∧ p i ∣ y - x) :
    weightedAgreements (primeWeight p) a b ≤ Real.log X := by
  let F := univ.filter fun i => a i = b i
  have prodpos : 0 < ∏ i ∈ F, p i := prod_pos fun i _ => (hp i).pos
  have bound : ∏ i ∈ F, p i ≤ X := by
    rcases lt_or_gt_of_ne h with h | h
    · have hdiv : (∏ i ∈ F, p i) ∣ y - x :=
        primes_dvd p hinj hp F _ fun i hi => (cong i (mem_filter.mp hi).2).2
      exact (Nat.le_of_dvd (by omega) hdiv).trans (by omega)
    · have hdiv : (∏ i ∈ F, p i) ∣ x - y :=
        primes_dvd p hinj hp F _ fun i hi => (cong i (mem_filter.mp hi).2).1
      exact (Nat.le_of_dvd (by omega) hdiv).trans (by omega)
  have bd := Real.log_le_log (show (0:ℝ) < ↑(∏ i ∈ F, p i) by exact_mod_cast prodpos)
      (show (↑(∏ i ∈ F, p i) : ℝ) ≤ X by exact_mod_cast bound)
  rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne_zero)] at bd
  exact bd

/-- Arbitrary lists of permitted residues may be encoded by a word at each
    starting integer. Equal symbols imply congruence, in either order. -/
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
      (N.choose (u+L) * (k : ℝ)^(u+L)) := by
  have agree (x) (hx : x ∈ S) (y) (hy : y ∈ S) (h : x ≠ y) :
      weightedAgreements (primeWeight p) (f x) (f y) ≤ D :=
    (log_agree h (hS x hx) (hS y hy) p hinj hp (f x) (f y)
      (fun i hxy => ⟨hf x hx y hy i hxy, hf y hy x hx i hxy.symm⟩)).trans hX
  have inj : Set.InjOn f ↑S := by
    intro x hx y hy he
    by_contra hne
    have h := agree x hx y hy hne
    rw [he] at h
    exact hD.not_ge (by simpa [weightedAgreements] using h)
  rw [← card_image_of_injOn inj]
  refine weighted_radial (S.image f) (primeWeight p) m hm hw D hD.le ?_ hk hu hr hgap
  intro a ha b hb ab
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  exact agree x hx y hy (fun e => ab (congrArg f e))

/-- Direct weighted statement, requiring divisibility inside each interval. -/
theorem weighted_prime_hits (S : Finset ℕ) (X : ℕ) (hS : ∀ x ∈ S, x ≤ X)
    (p : Fin N → ℕ) (hinj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (hhit : ∀ x ∈ S, ∀ i, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ p i ∣ x + j)
    (m : ℝ) (hm : 0 < m) (hw : ∀ i, m ≤ primeWeight p i)
    (D : ℝ) (hX : Real.log X ≤ D) (hD : D < ∑ i, primeWeight p i)
    (hk : 2 ≤ k) (hu : 1 ≤ u) (hr : u + L < N)
    (hgap : k * D - (∑ i, primeWeight p i) < m * lambda k N u L) :
    (S.card : ℝ) ≤ k * ((∑ i, primeWeight p i) - D) /
      (m * lambda k N u L - (k * D - ∑ i, primeWeight p i)) *
      (N.choose (u+L) * (k : ℝ)^(u+L)) := by
  classical
  have hits (x : ℕ) (i : Fin N) : ∃ j : Fin k, x ∈ S → p i ∣ x + (j.val + 1) := by
    by_cases hx : x ∈ S
    · obtain ⟨j, hj, hjk, hdiv⟩ := hhit x hx i
      exact ⟨⟨j - 1, by omega⟩, fun _ => by simpa only [Nat.sub_add_cancel hj] using hdiv⟩
    · exact ⟨⟨0, by omega⟩, fun h => (hx h).elim⟩
  choose f hf using hits
  refine weighted_sieve S X hS p hinj hp f ?_ m hm hw D hX hD hk hu hr hgap
  intro x hx y hy i he
  have h := hf x i hx
  rw [he] at h
  simpa only [Nat.add_sub_add_right] using Nat.dvd_sub h (hf y i hy)

end Packing

end
