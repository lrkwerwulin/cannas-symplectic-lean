import CannasHarness.Chapter19ActualAffineFirstOrderIntervals
import CannasHarness.Chapter19ActualLegendrePrintedCoordinates

/-! Literal author’s matrix Mᵢⱼ = ∂ⱼAᵢ − ∂ᵢAⱼ and G = M⁻¹,
computed from the original coordinate functions of the actual one-form. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Module Matrix
open scoped BigOperators ContDiff Matrix
namespace CannasHarness.Smooth.Ch19ActualAffine

open Ch19ActualLegendre (covectorMatrix covectorMatrix_det_ne_zero_iff covectorMatrix_mulVec_repr)
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [DecidableEq ι]

def printedSkew (b : Basis ι ℝ E) (A : E → Dual E) (x : E) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    fderiv ℝ (fun y : E => A y (b i)) x (b j) -
      fderiv ℝ (fun y : E => A y (b j)) x (b i)

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
theorem printedSkew_eq_covectorMatrix (b : Basis ι ℝ E) {A : E → Dual E}
    {x : E} (hA : DifferentiableAt ℝ A x) : printedSkew b A x = covectorMatrix b (bookSkew A x) := by
  have hd (u v : E) :
      fderiv ℝ (fun y : E => A y v) x u = fderiv ℝ A x u v := by
    have he : HasFDerivAt (fun y => A y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ A x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hA.hasFDerivAt
    exact congrArg (fun L : Dual E => L u) he.fderiv
  ext i j
  change fderiv ℝ (fun y : E => A y (b i)) x (b j) -
     fderiv ℝ (fun y : E => A y (b j)) x (b i) = bookSkew A x (b j) (b i)
  rw [hd,hd,bookSkew_apply]

theorem printedSkew_nonsingular (b : Basis ι ℝ E) {A : E → Dual E} {U : Set E}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hdet : ∀ x ∈ U, (printedSkew b A x).det ≠ 0) :
    Nonsingular U A := by
  intro x hx
  apply (covectorMatrix_det_ne_zero_iff b (bookSkew A x)).mp
  rw [← printedSkew_eq_covectorMatrix b
    (((hA x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  exact hdet x hx

theorem bookField_original_components (b : Basis ι ℝ E)
    (P : E → ℝ) {A : E → Dual E} {x : E}
    (hA : DifferentiableAt ℝ A x) (hdet : (printedSkew b A x).det ≠ 0) (j : ι) :
    b.repr (bookField P A x) j =
      ∑ i : ι, (printedSkew b A x)⁻¹ j i * fderiv ℝ P x (b i) := by
  let M := printedSkew b A x
  have hm : M = covectorMatrix b (bookSkew A x) := printedSkew_eq_covectorMatrix b hA
  have hb := bookSkew_invertible ((covectorMatrix_det_ne_zero_iff b (bookSkew A x)).mp
    (show (covectorMatrix b (bookSkew A x)).det ≠ 0 by rwa [← hm]))
  have hq : (bookSkew A x) (bookField P A x) = fderiv ℝ P x := hb.self_apply_inverse _
  have hv : M *ᵥ b.repr (bookField P A x) = fun i : ι => fderiv ℝ P x (b i) := by
    rw [hm,covectorMatrix_mulVec_repr,hq]
  calc
    _ = (M⁻¹ *ᵥ (M *ᵥ b.repr (bookField P A x))) j := by
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mulVec]
    _ = _ := by rw [hv]; rfl

/-- Arbitrary original scalar coefficients determine an actual
cotangent-valued field. -/
def basisAffineCovector (b : Basis ι ℝ E) (f : ι → E → ℝ) (x : E) : Dual E :=
  ∑ i : ι, f i x • LinearMap.toContinuousLinearMap (b.coord i)

omit [DecidableEq ι] in
theorem basisAffineCovector_apply (b : Basis ι ℝ E) (f : ι → E → ℝ) (x v : E) :
    basisAffineCovector b f x v = ∑ i : ι, f i x * b.repr v i := by
  change (ContinuousLinearMap.apply ℝ ℝ v) (∑ i : ι,
    f i x • LinearMap.toContinuousLinearMap (b.coord i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (f i x • LinearMap.toContinuousLinearMap (b.coord i)) v = _
  simp only [_root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
    Basis.coord_apply, smul_eq_mul]

omit [DecidableEq ι] in
theorem basisAffineCovector_apply_basis (b : Basis ι ℝ E) (f : ι → E → ℝ) (x : E) (j : ι) :
    basisAffineCovector b f x (b j) = f j x := by
  classical
  rw [basisAffineCovector_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Basis.repr_self, Finsupp.single_eq_of_ne hij, mul_zero]
  · simp

omit [DecidableEq ι] in
theorem basisAffineCovector_contDiffOn (b : Basis ι ℝ E) (f : ι → E → ℝ)
    {U : Set E} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (basisAffineCovector b f) U := by
  unfold basisAffineCovector
  exact ContDiffOn.sum (fun i _ => (hf i).smul
    (contDiffOn_const (c := LinearMap.toContinuousLinearMap (b.coord i))))

omit [DecidableEq ι] in
theorem printedSkew_from_scalar_coefficients (b : Basis ι ℝ E) (f : ι → E → ℝ) (x : E) :
    printedSkew b (basisAffineCovector b f) x = Matrix.of (fun i j =>
      fderiv ℝ (f i) x (b j) - fderiv ℝ (f j) x (b i)) := by
  have he (i : ι) : (fun y => basisAffineCovector b f y (b i)) = f i :=
    funext fun y => basisAffineCovector_apply_basis b f y i
  unfold printedSkew
  simp only [he]

#print axioms basisAffineCovector_apply
#print axioms basisAffineCovector_contDiffOn
#print axioms printedSkew_from_scalar_coefficients
#print axioms printedSkew_eq_covectorMatrix
#print axioms printedSkew_nonsingular
#print axioms bookField_original_components

end CannasHarness.Smooth.Ch19ActualAffine
