import CannasHarness.Chapter21ActualHW16HermitianSpectrumManifolds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A concrete projector model of orthogonal flag data with the actual spectral
multiplicities; geometric subspaces are the matrix images, not abstract indices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix Matrix.Norms.Operator
open WithLp
namespace CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
local notation "V" => ι → ℂ
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction

/-- Orthogonal decomposition indexed by the distinct values of the fixed real
spectrum, in the conventional model by mutually orthogonal Hermitian projections. -/
structure Hw16OrthogonalSpectralFlag (ls : ι → ℝ) where
  projector : Set.range ls → H
  idempotent : ∀ r, (projector r : M) * (projector r : M) = (projector r : M)
  orthogonal : ∀ r s, r ≠ s → (projector r : M) * (projector s : M) = 0
  total : (∑ r, (projector r : M)) = 1
  multiplicity : ∀ r, hw16ActualEigenMultiplicity (projector r : M) 1 =
    Nat.card (hw16RealEigenvalueFiber ls r)

namespace Hw16OrthogonalSpectralFlag

theorem ext_projector {ls : ι → ℝ} {X Y : Hw16OrthogonalSpectralFlag ls}
    (h : ∀ r, X.projector r = Y.projector r) : X = Y := by
  cases X
  cases Y
  congr 1
  exact funext h

/-- The literal complex subspace which is the image of the spectral projector. -/
def subspace {ls : ι → ℝ} (Q : Hw16OrthogonalSpectralFlag ls) (r : Set.range ls) : Submodule ℂ V :=
  LinearMap.range (Q.projector r : M).mulVecLin

theorem subspace_mem_iff {ls : ι → ℝ} (Q : Hw16OrthogonalSpectralFlag ls) (r : Set.range ls) (x : V) :
    x ∈ Q.subspace r ↔ (Q.projector r : M) *ᵥ x = x := by
  constructor
  · rintro ⟨y,h⟩
    change (Q.projector r : M) *ᵥ y = x at h
    rw [← h,Matrix.mulVec_mulVec,Q.idempotent]
  · intro h
    exact ⟨x,h⟩

theorem subspace_finrank {ls : ι → ℝ} (Q : Hw16OrthogonalSpectralFlag ls) (r : Set.range ls) :
    Module.finrank ℂ (Q.subspace r) = Nat.card (hw16RealEigenvalueFiber ls r) := by
  have h : Q.subspace r = hw16ActualEigenspace (Q.projector r : M) 1 := by
    ext x
    rw [subspace_mem_iff,hw16ActualEigenspace_mem_iff,one_smul]
  rw [h]
  exact Q.multiplicity r

omit [DecidableEq ι] in
theorem dotProduct_adjoint_mulVec (T : M) (x y : V) :
    star (T *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Tᴴ *ᵥ y) := by
  rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec]

/-- The images are actual pairwise Hermitian-orthogonal subspaces. -/
theorem subspaces_pairwise_orthogonal {ls : ι → ℝ} (Q : Hw16OrthogonalSpectralFlag ls)
    {r s : Set.range ls} (hrs : r ≠ s) {x y : V} (hx : x ∈ Q.subspace r) (hy : y ∈ Q.subspace s) :
    inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  change star x ⬝ᵥ y = 0
  obtain ⟨v,hv⟩ := hx
  obtain ⟨w,hw⟩ := hy
  change (Q.projector r : M) *ᵥ v = x at hv
  change (Q.projector s : M) *ᵥ w = y at hw
  rw [← hv,← hw,dotProduct_adjoint_mulVec,hw16SelfAdjoint_matrix_eq,
    Matrix.mulVec_mulVec,Q.orthogonal r s hrs,Matrix.zero_mulVec,dotProduct_zero]

/-- Every vector splits into its actual orthogonal subspace components. -/
theorem projected_vectors_sum {ls : ι → ℝ} (Q : Hw16OrthogonalSpectralFlag ls) (x : V) :
    (∑ r, (Q.projector r : M) *ᵥ x) = x := by
  have h := congrArg (fun T : M => T *ᵥ x) Q.total
  change (∑ r, (Q.projector r : M)) *ᵥ x = (1:M) *ᵥ x at h
  simpa only [Matrix.sum_mulVec,Matrix.one_mulVec] using h

theorem subspaces_span {ls : ι → ℝ} (Q : Hw16OrthogonalSpectralFlag ls) :
    (⨆ r, Q.subspace r) = ⊤ := by
  apply top_unique
  intro x _
  rw [← Q.projected_vectors_sum x]
  apply Submodule.sum_mem
  intro r _
  exact (le_iSup (fun r => Q.subspace r) r) ⟨x,rfl⟩

theorem subspace_is_line_of_injective {ls : ι → ℝ} (Q : Hw16OrthogonalSpectralFlag ls)
    (hls : Function.Injective ls) (r : Set.range ls) :
    Module.finrank ℂ (Q.subspace r) = 1 := by
  rw [Q.subspace_finrank]
  letI : Nonempty (hw16RealEigenvalueFiber ls r) := by
    obtain ⟨i,hi⟩ := r.property
    exact ⟨⟨i,hi⟩⟩
  letI : Subsingleton (hw16RealEigenvalueFiber ls r) := ⟨fun i j =>
    Subtype.ext (hls (i.property.trans j.property.symm))⟩
  exact Nat.card_unique

end Hw16OrthogonalSpectralFlag

#print axioms Hw16OrthogonalSpectralFlag.subspace_finrank
#print axioms Hw16OrthogonalSpectralFlag.subspaces_pairwise_orthogonal
#print axioms Hw16OrthogonalSpectralFlag.subspaces_span
#print axioms Hw16OrthogonalSpectralFlag.subspace_is_line_of_injective
end CannasHarness.Smooth.Ch21HW16
