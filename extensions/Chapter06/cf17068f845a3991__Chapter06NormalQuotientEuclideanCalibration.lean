import CannasHarness.Chapter06NormalQuotientProjectionTopology
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Projection

/-! The Euclidean identification for HW5.1(b) on the same literal
quotient used in (a). The inverse is precisely the quotient class
of the orthogonal representative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
open Set Function Topology Manifold Bundle
open scoped ContDiff Manifold RealInnerProductSpace
namespace CannasHarness.Ch06NormalQuotient
variable {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [ChartedSpace F X]

abbrev EuclideanTangentImage (i : X→E) (x : X) : Submodule ℝ E :=
  tangentImage (F:=F) (E:=E) i x

def orthogonalNormalFiberChart (i : X→E) (x : X) :
    ActualNormalFiber (F:=F) (E:=E) i x ≃L[ℝ] (EuclideanTangentImage (F:=F) i x).orthogonal := by
  let U : Submodule ℝ E := EuclideanTangentImage (F:=F) i x
  letI : IsClosed (U : Set E) := Submodule.closed_of_finiteDimensional _
  change (E ⧸ U) ≃L[ℝ] Uᗮ
  exact (Submodule.quotientEquivOfIsCompl U Uᗮ U.isCompl_orthogonal).toContinuousLinearEquiv

theorem orthogonalNormalFiberChart_symm (i : X→E) (x : X)
    (v : (EuclideanTangentImage (F:=F) i x).orthogonal) :
    (orthogonalNormalFiberChart (F:=F) i x).symm v=Submodule.Quotient.mk v.val := rfl

theorem orthogonalNormalFiber_unique_representative (i : X→E) (x : X)
    (v : TangentSpace 𝓘(ℝ,E) (i x)) :
    ∃! u : (EuclideanTangentImage (F:=F) i x).orthogonal,
      (Submodule.Quotient.mk u.val : ActualNormalFiber (F:=F) (E:=E) i x)=Submodule.Quotient.mk v := by
  let e := orthogonalNormalFiberChart (F:=F) i x
  let q : ActualNormalFiber (F:=F) (E:=E) i x := Submodule.Quotient.mk v
  change ∃! u : (EuclideanTangentImage (F:=F) i x).orthogonal, e.symm u=q
  exact ⟨e q,e.symm_apply_apply q,fun u hu => e.symm.injective (hu.trans (e.symm_apply_apply q).symm)⟩

#print axioms orthogonalNormalFiberChart
#print axioms orthogonalNormalFiber_unique_representative
end CannasHarness.Ch06NormalQuotient
