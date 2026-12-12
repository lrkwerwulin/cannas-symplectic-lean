import CannasHarness.Chapter30ActualPositivePencilPolynomial

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Module
open scoped Polynomial
namespace CannasHarness.Smooth.Ch30BookCircle.RawPencil

local notation "Q" => (ℝ×ℝ)

/-- The actual elementary real area form, not a supplied skew
polynomial, basis orientation, or determinant-square identity. -/
def rawPlaneArea : LinearMap.BilinForm ℝ Q :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight (LinearMap.snd ℝ ℝ ℝ) -
    (LinearMap.snd ℝ ℝ ℝ).smulRight (LinearMap.fst ℝ ℝ ℝ)

theorem raw_plane_signed_value (x y : Q) (t : ℝ) :
    (rawPlaneArea-t•rawPlaneArea) x y=(1-t)*(x.1*y.2-x.2*y.1) := by
  simp [rawPlaneArea,smul_eq_mul]
  ring

theorem raw_plane_actual_density_degree_one
    (b : Basis (PairIndex 1) ℝ Q) :
    (bookPositivePairedAffinePolynomial rawPlaneArea rawPlaneArea b).natDegree≤1 ∧
      ∀ t∈Ioo (-1:ℝ) 1,
        Real.sqrt (LinearMap.BilinForm.toMatrix b (rawPlaneArea-t•rawPlaneArea)).det =
          (bookPositivePairedAffinePolynomial rawPlaneArea rawPlaneArea b).eval t := by
  have hsk (x y : Q) : rawPlaneArea x y= -rawPlaneArea y x := by
    simp [rawPlaneArea,smul_eq_mul]
    ring
  have hnd (t : ℝ) (ht : t∈Ioo (-1:ℝ) 1) (x : Q)
      (hx : ∀ y, (rawPlaneArea-t•rawPlaneArea) x y=0) : x=0 := by
    have hk : 1-t≠0 := (sub_pos.mpr ht.2).ne'
    have u := hx (0,1)
    have v := hx (1,0)
    rw [raw_plane_signed_value] at u v
    simp only [mul_one,mul_zero,zero_sub,sub_zero] at u v
    have hx1 := (mul_eq_zero.mp u).resolve_left hk
    have hx2 := neg_eq_zero.mp ((mul_eq_zero.mp v).resolve_left hk)
    exact Prod.ext hx1 hx2
  exact ⟨book_positive_paired_affine_degree _ _ b,
    book_nondegenerate_affine_pencil_density_polynomial _ _ b hsk hsk _ isPreconnected_Ioo
      (by norm_num) hnd⟩

#print axioms raw_plane_signed_value
#print axioms raw_plane_actual_density_degree_one
end CannasHarness.Smooth.Ch30BookCircle.RawPencil
