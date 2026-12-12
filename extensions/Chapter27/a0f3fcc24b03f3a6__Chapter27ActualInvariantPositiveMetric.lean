import CannasHarness.NativeInvariantMetric
import CannasHarness.CodexAIGCChapter13Triples
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27InvariantMetric

section Transport
variable {E V G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Group G]

/-- Actual conjugation of the original continuous linear representation
through a genuine fixed Euclidean identification. No invariant metric
or isometric representation is supplied. -/
def euclideanRepresentation (R : G →* (E ≃L[ℝ] E)) (e : E ≃L[ℝ] V) :
    G →* (V ≃ₗ[ℝ] V) where
  toFun g := e.toLinearEquiv.symm.trans ((R g).toLinearEquiv.trans e.toLinearEquiv)
  map_one' := by
    apply LinearEquiv.ext
    intro v
    change e (R 1 (e.symm v)) = v
    rw [map_one]
    exact e.apply_symm_apply v
  map_mul' g h := by
    apply LinearEquiv.ext
    intro v
    change e (R (g*h) (e.symm v)) = e (R g (e.symm (e (R h (e.symm v)))))
    rw [map_mul,e.symm_apply_apply]
    rfl

variable [TopologicalSpace G]
theorem euclideanRepresentation_continuous (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap)) (e : E ≃L[ℝ] V) (v : V) :
    Continuous (fun g => euclideanRepresentation R e g v) :=
  e.continuous.comp (hR.clm_apply continuous_const)
end Transport

section Haar
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
local instance parameterMeasurable : MeasurableSpace G := borel G
local instance parameterBorel : BorelSpace G := ⟨rfl⟩

/-- CONSTRUCTED genuine Haar-positive metric on the ORIGINAL normed E.
The norm/topology on E are untouched. Only the background auxiliary
Euclidean model is given its standard inner product. -/
def actualHaarMetric (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap)) : PositiveInnerProduct E := by
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] V := toEuclidean
  let ρ := euclideanRepresentation R e
  let hc := euclideanRepresentation_continuous R hR e
  let μ := CannasHarness.NativeInvariantMetric.compactHaar (G := G)
  let b := CannasHarness.NativeInvariantMetric.averagedPairing ρ hc μ
  refine ⟨b.compl₁₂ e.toLinearEquiv.toLinearMap e.toLinearEquiv.toLinearMap,?_,?_⟩
  · intro u v
    exact CannasHarness.NativeInvariantMetric.averagedPairing_symmetric ρ hc μ (e u) (e v)
  · intro u hu
    have heu : e u ≠ 0 := fun hz => hu (e.injective (hz.trans e.map_zero.symm))
    exact CannasHarness.NativeInvariantMetric.averagedPairing_positive ρ hc μ heu

/-- Actual all-group invariance of the CONSTRUCTED metric, derived from
true Haar left invariance after the genuine Euclidean conjugation. -/
theorem actualHaarMetric_invariant (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap)) (g : G) (u v : E) :
    (actualHaarMetric R hR).bilinear (R g u) (R g v) = (actualHaarMetric R hR).bilinear u v := by
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] V := toEuclidean
  let ρ := euclideanRepresentation R e
  let hc := euclideanRepresentation_continuous R hR e
  let μ := CannasHarness.NativeInvariantMetric.compactHaar (G := G)
  let b := CannasHarness.NativeInvariantMetric.averagedPairing ρ hc μ
  change b (e (R g u)) (e (R g v)) = b (e u) (e v)
  have hEq (z : E) : ρ g (e z) = e (R g z) := by
    change e (R g (e.symm (e z))) = e (R g z)
    rw [e.symm_apply_apply]
  rw [← hEq u,← hEq v]
  exact CannasHarness.NativeInvariantMetric.averagedPairing_invariant ρ hc μ g (e u) (e v)

#print axioms actualHaarMetric
#print axioms actualHaarMetric_invariant
end Haar
#print axioms euclideanRepresentation
#print axioms euclideanRepresentation_continuous
end CannasHarness.Smooth.Ch27InvariantMetric
