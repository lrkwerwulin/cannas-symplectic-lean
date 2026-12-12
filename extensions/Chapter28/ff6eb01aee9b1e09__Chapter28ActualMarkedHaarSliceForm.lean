import CannasHarness.Chapter28ActualMarkedOriginalSliceAction
import CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
open scoped InnerProductSpace ContDiff Manifold
namespace CannasHarness.Chapter28ActualMarkedHaarSliceForm
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27InvariantMetric
open CannasHarness.Smooth.Ch27MetricCopy
open CannasHarness.Chapter28ActualNormedSymplecticSlice
open CannasHarness.Chapter28ActualMarkedOriginalSliceAction
open CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff

variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Group H] [TopologicalSpace H] [CompactSpace H] [IsTopologicalGroup H]
variable (ρ : H→*(W≃L[ℝ]W)) (hρ : Continuous (fun g : H↦(ρ g).toContinuousLinearMap))
local notation "F" => (MetricCopy (actualHaarMetric ρ hρ))
local notation "e" => actualHaarNormalCoord ρ hρ

/-- Carry the actual restricted representation to the actual
invariant Haar metric, without changing the original W or
supplying any invariant inner product. -/
def actualMarkedHaarSliceRep : H→*(F≃ₗ[ℝ]F) := euclideanRepresentation ρ e

theorem actualMarkedHaarSliceRep_val (h : H) (u : F) :
    actualMarkedHaarSliceRep ρ hρ h u=e (ρ h ((e).symm u)) := rfl

theorem actualMarkedHaarSliceRep_inner (h : H) (u v : F) :
    ⟪actualMarkedHaarSliceRep ρ hρ h u,actualMarkedHaarSliceRep ρ hρ h v⟫_ℝ=⟪u,v⟫_ℝ := by
  let f := actualHaarNormalCoord ρ hρ
  have hh := actualHaarMetric_invariant ρ hρ h (f.symm u) (f.symm v)
  change (actualHaarMetric ρ hρ).bilinear (ρ h (f.symm u)) (ρ h (f.symm v))=
    (actualHaarMetric ρ hρ).bilinear (f.symm u) (f.symm v) at hh
  exact hh

theorem actualMarkedHaarSliceRep_orbitContinuous (u : F) :
    Continuous (fun g : H↦actualMarkedHaarSliceRep ρ hρ g u) :=
  euclideanRepresentation_continuous ρ hρ e u

def actualMarkedHaarSliceForm (B : BilinForm ℝ W) : BilinForm ℝ F :=
  auxiliarySliceForm (e).toLinearEquiv B

theorem actualMarkedHaarSliceForm_apply (B : BilinForm ℝ W) (u v : F) :
    actualMarkedHaarSliceForm ρ hρ B u v=B ((e).symm u) ((e).symm v) := rfl

theorem actualMarkedHaarSliceForm_nondegenerate (B : BilinForm ℝ W) (hB : B.Nondegenerate) :
    (actualMarkedHaarSliceForm ρ hρ B).Nondegenerate :=
  auxiliarySliceForm_nondegenerate (e).toLinearEquiv B hB

theorem actualMarkedHaarSliceForm_alternating (B : BilinForm ℝ W) (hB : B.IsAlt) :
    (actualMarkedHaarSliceForm ρ hρ B).IsAlt := by
  intro u
  exact hB ((e).symm u)

theorem actualMarkedHaarSliceForm_invariant (B : BilinForm ℝ W)
    (hB : ∀ (g : H)(u v : W),B (ρ g u) (ρ g v)=B u v) (h : H) (u v : F) :
    actualMarkedHaarSliceForm ρ hρ B (actualMarkedHaarSliceRep ρ hρ h u)
      (actualMarkedHaarSliceRep ρ hρ h v)=actualMarkedHaarSliceForm ρ hρ B u v := by
  rw [actualMarkedHaarSliceForm_apply,actualMarkedHaarSliceForm_apply,
    actualMarkedHaarSliceRep_val,actualMarkedHaarSliceRep_val,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  exact hB h _ _

end CannasHarness.Chapter28ActualMarkedHaarSliceForm
