module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.BigOperators

public section
set_option autoImplicit false

/-!
# A divisibility criterion for minors of the prime-hit matrix

The distinguished row is indexed by `none`. For each remaining row we may
add a separate multiple of the distinguished row. Once every entry of the
resulting row has a common divisor, that divisor factors out of the determinant.
This argument works even for repeated or composite moduli.
-/

namespace Packing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row operations give divisibility by the full product with multiplicities. -/
theorem prod_dvd_det_of_row_add_mul {R : Type*} [CommRing R]
    (M : Matrix (Option ι) (Option ι) R) (p c : ι → R)
    (h : ∀ i j, p i ∣ M (some i) j + c i * M none j) :
    (∏ i, p i) ∣ M.det := by
  let v : Option ι → R := fun i => i.elim 1 p
  let u : Option ι → R := fun i => i.elim 0 c
  have hd : ∀ i j, v i ∣ M i j + u i * M none j := by
    rintro (_ | i) j
    · exact one_dvd _
    · exact h i j
  let B : Matrix (Option ι) (Option ι) R :=
    Matrix.of fun i j => Classical.choose (hd i j)
  have he : (Matrix.of fun i j => v i * B i j).det = M.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_const u none rfl
    intro i j
    exact (Classical.choose_spec (hd i j)).symm
  rw [Matrix.det_mul_column, Fintype.prod_option] at he
  exact ⟨B.det, by simpa [v] using he.symm⟩

/-- Each shift plus the interval start is a multiple of its row modulus. -/
theorem prod_dvd_det_of_row_add (M : Matrix (Option ι) (Option ι) ℤ)
    (p : ι → ℤ) (h : ∀ i j, p i ∣ M (some i) j + M none j) :
    (∏ i, p i) ∣ M.det := by
  apply prod_dvd_det_of_row_add_mul M p (fun _ => 1)
  simpa only [one_mul] using h

/-- The equal-residue convention follows by subtracting the first row. -/
theorem prod_dvd_det_of_row_sub (M : Matrix (Option ι) (Option ι) ℤ)
    (p : ι → ℤ) (h : ∀ i j, p i ∣ M (some i) j - M none j) :
    (∏ i, p i) ∣ M.det := by
  apply prod_dvd_det_of_row_add_mul M p (fun _ => -1)
  simpa only [neg_one_mul, sub_eq_add_neg] using h

end Packing
