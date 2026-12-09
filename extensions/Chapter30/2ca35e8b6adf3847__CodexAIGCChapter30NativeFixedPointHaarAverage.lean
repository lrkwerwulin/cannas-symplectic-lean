import CannasHarness.CodexAIGCChapter30NativeFixedPointTangentContinuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Actual normalized circle-Haar chart averaging. Under explicit
continuity of the true tangent-transformed integrand, its equivariance,
continuity and value at the fixed point are proved. Differentiation
under the integral and local invertibility are not assumed or asserted. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5600000
set_option maxSynthPendingDepth 7

noncomputable section
open scoped Manifold ContDiff Topology
open Metric Set Filter MeasureTheory MeasureTheory.Measure Module TopologicalSpace
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision

instance fixedPointCircleMeasurableSpace : MeasurableSpace Circle := borel Circle

instance fixedPointCircleBorelSpace : BorelSpace Circle := ⟨rfl⟩

/-- Actual Haar measure normalized at the genuine compact unit circle. -/
def fixedPointCircleHaar : Measure Circle :=
  haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts Circle)

theorem fixedPointCircleHaar_univ : fixedPointCircleHaar univ = 1 :=
  haarMeasure_self

instance fixedPointCircleHaar_isProbability : IsProbabilityMeasure fixedPointCircleHaar :=
  ⟨fixedPointCircleHaar_univ⟩

instance fixedPointCircleHaar_leftInvariant : Measure.IsMulLeftInvariant fixedPointCircleHaar := by
  unfold fixedPointCircleHaar
  infer_instance

instance fixedPointCircleHaar_rightInvariant : Measure.IsMulRightInvariant fixedPointCircleHaar :=
  inferInstance

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (a : NativeCircleAction E M) (p : M)
  {U : TopologicalSpace.Opens M} (hU : StableOpen a U)
  (φ : U → E)

/-- Literal summand ρ(g⁻¹) φ(g·x), with ρ the actual derivative at p. -/
def actualFixedPointHaarIntegrand (g : Circle) (x : U) : E :=
  a.translateD g⁻¹ p (φ ((onStableOpen a U hU).act g x))

def actualFixedPointHaarAverage (x : U) : E :=
  ∫ g : Circle, actualFixedPointHaarIntegrand a p hU φ g x ∂fixedPointCircleHaar

theorem actualFixedPointHaarIntegrand_translate (hp : p ∈ a.fixedLocus) (g h : Circle) (x : U) :
    actualFixedPointHaarIntegrand a p hU φ g ((onStableOpen a U hU).act h x) =
      a.translateD h p (actualFixedPointHaarIntegrand a p hU φ (g*h) x) := by
  unfold actualFixedPointHaarIntegrand
  rw [(onStableOpen a U hU).mul]
  let v := φ ((onStableOpen a U hU).act (g*h) x)
  have hmul := fixedPoint_tangent_mul a hp h (g*h)⁻¹
  have he : h*(g*h)⁻¹ = g⁻¹ := by group
  rw [he] at hmul
  exact DFunLike.congr_fun hmul v

/-- Continuous actual integrands on the compact circle are Bochner integrable. -/
theorem actualFixedPointHaarIntegrand_integrable
    (hcont : Continuous (fun z : Circle × U => actualFixedPointHaarIntegrand a p hU φ z.1 z.2))
    (x : U) : Integrable (fun g => actualFixedPointHaarIntegrand a p hU φ g x)
      fixedPointCircleHaar :=
  (hcont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
    isClosed_closure.isCompact

variable [CompleteSpace E]

/-- Actual equivariance of the average, not a hypothetical slice
identity. This is the Haar right translation change of variables. -/
theorem actualFixedPointHaarAverage_equivariant (hp : p ∈ a.fixedLocus)
    (hcont : Continuous (fun z : Circle × U => actualFixedPointHaarIntegrand a p hU φ z.1 z.2))
    (h : Circle) (x : U) :
    actualFixedPointHaarAverage a p hU φ ((onStableOpen a U hU).act h x) =
      a.translateD h p (actualFixedPointHaarAverage a p hU φ x) := by
  let I := actualFixedPointHaarIntegrand a p hU φ
  let F := fun g => a.translateD h p (I g x)
  unfold actualFixedPointHaarAverage
  calc
    _ = ∫ g : Circle, F (g*h) ∂fixedPointCircleHaar := by
      apply integral_congr_ae
      exact Eventually.of_forall fun g => actualFixedPointHaarIntegrand_translate a p hU φ hp g h x
    _ = ∫ g : Circle, F g ∂fixedPointCircleHaar :=
      integral_mul_right_eq_self F h
    _ = _ := (a.translateD h p).integral_comp_comm
      (actualFixedPointHaarIntegrand_integrable a p hU φ hcont x)

omit [CompleteSpace E] in
theorem actualFixedPointHaarAverage_fixed (hp : p ∈ a.fixedLocus) (hpU : p ∈ U)
    (hφ : φ ⟨p,hpU⟩ = 0) : actualFixedPointHaarAverage a p hU φ ⟨p,hpU⟩ = 0 := by
  let x : U := ⟨p,hpU⟩
  unfold actualFixedPointHaarAverage
  have hz (g : Circle) : actualFixedPointHaarIntegrand a p hU φ g x = 0 := by
    have he : (onStableOpen a U hU).act g x = x := Subtype.ext (hp g)
    unfold actualFixedPointHaarIntegrand
    rw [he,show φ x = 0 from hφ,_root_.map_zero]
  have h := funext hz
  rw [h,integral_zero]

omit [CompleteSpace E] in
/-- Actual continuity of the averaged map as a parameter-dependent
integral over the entire compact circle. The precise joint
continuity input remains explicit. -/
theorem actualFixedPointHaarAverage_continuous [FirstCountableTopology U] [LocallyCompactSpace U]
    (hcont : Continuous (fun z : Circle × U => actualFixedPointHaarIntegrand a p hU φ z.1 z.2)) :
    Continuous (actualFixedPointHaarAverage a p hU φ) := by
  let f := fun x : U => fun g : Circle => actualFixedPointHaarIntegrand a p hU φ g x
  have h : Continuous f.uncurry := hcont.comp continuous_swap
  have H := continuous_parametric_integral_of_continuous (μ := fixedPointCircleHaar)
    (f := f) h isCompact_univ
  change Continuous (fun x : U => ∫ g : Circle, actualFixedPointHaarIntegrand a p hU φ g x ∂fixedPointCircleHaar)
  simpa only [Measure.restrict_univ,f] using H

end CannasHarness.Smooth.NativeCartanExcision
