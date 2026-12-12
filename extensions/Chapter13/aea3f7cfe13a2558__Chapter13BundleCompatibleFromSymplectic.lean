import CannasHarness.Chapter13BundlePolarCoordinates

/-! # A compatible smooth complex structure on the original symplectic bundle
Metric existence is internally proved. Polar uniqueness identifies the
pointwise intrinsic choice in every original bundle chart. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch13BundleCompatibleFromSymplectic
open Ch13Bundle Ch13BundleMetricConstruction Ch13BundlePolarLinear Ch13BundlePolarCoordinates
  Ch13NativeMetricOperator Ch13PolarOperatorRoot Ch13VariableMetricPolar
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
variable (B : M → Type*) [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)]
  [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℝ F B]
  [IsManifold 𝓘(ℝ,E) ∞ M] [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]
local notation "IE" => 𝓘(ℝ,E)
local notation "HF" => Hilbert F

def nativeJ (g : SmoothBundleMetric (E := E) (F := F) B)
    (w : SymplecticVectorBundle (E := E) (F := F) B) : FiberComplexOperator B := fun x =>
  transportedJ (frame (F := F) B x x (FiberBundle.mem_baseSet_trivializationAt F B x)) (g.pairing x) (w.form x)
def nativeP (g : SmoothBundleMetric (E := E) (F := F) B)
    (w : SymplecticVectorBundle (E := E) (F := F) B) : FiberComplexOperator B := fun x =>
  transportedP (frame (F := F) B x x (FiberBundle.mem_baseSet_trivializationAt F B x)) (g.pairing x) (w.form x)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_spec (g : SmoothBundleMetric (E := E) (F := F) B)
    (w : SymplecticVectorBundle (E := E) (F := F) B) (x : M) :
    (∀ u, nativeJ B g w x (nativeJ B g w x u) = -u) ∧
    FiberPolar (g.pairing x) (w.form x) (nativeJ B g w x) (nativeP B g w x) := by
  have h := transported_spec (frame (F := F) B x x (FiberBundle.mem_baseSet_trivializationAt F B x))
    (g.pairing x) (w.form x) (g.positive x).1 (g.positive x).2 (w.nondegenerate x)
  exact ⟨h.1,h.2.1⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual field chosen in the original fibers has exactly the smooth
polar coefficients in every given atlas frame. -/
theorem nativeJ_coordinates (g : SmoothBundleMetric (E := E) (F := F) B)
    (w : SymplecticVectorBundle (E := E) (F := F) B) (a x : M)
    (hx : x ∈ (trivializationAt F B a).baseSet) :
    operatorInTrivialization (F := F) B (nativeJ B g w) a x =
      (modelEquiv (E := F)).symm.toContinuousLinearMap.comp
        ((metricPolarJ (Ch13BundlePolarCoordinates.chartG B g a x)
          (Ch13BundlePolarCoordinates.chartW B w a x)).comp (modelEquiv (E := F)).toContinuousLinearMap) := by
  let S := frame (F := F) B a x hx
  let L := modelEquiv (E := F)
  have he := fiberPolar_coordinate_unique S (g.pairing x) (w.form x)
    (g.positive x).1 (g.positive x).2 (w.nondegenerate x)
    (nativeJ B g w x) (nativeP B g w x) (native_spec B g w x).2
  rw [← chartG_eq B g a x hx,← chartW_eq B w a x hx] at he
  apply ContinuousLinearMap.ext
  intro u
  apply L.injective
  have h := congrArg (fun T : Op HF => T (L u)) he
  have hSu : S (L u) = (trivializationAt F B a).symmL ℝ x u := by
    rw [frame_apply,L.symm_apply_apply]
  change S.symm (nativeJ B g w x (S (L u))) = _ at h
  rw [hSu,frame_symm_apply] at h
  change L ((trivializationAt F B a).continuousLinearMapAt ℝ x
      (nativeJ B g w x ((trivializationAt F B a).symmL ℝ x u))) =
    L (L.symm (metricPolarJ (Ch13BundlePolarCoordinates.chartG B g a x)
      (Ch13BundlePolarCoordinates.chartW B w a x) (L u)))
  rw [L.apply_symm_apply]
  exact h

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Smoothness is proved from the original omega and constructed metric,
not from an assumed smooth gauge choice. -/
theorem nativeJ_smooth (g : SmoothBundleMetric (E := E) (F := F) B)
    (w : SymplecticVectorBundle (E := E) (F := F) B) (a : M) :
    ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (operatorInTrivialization (F := F) B (nativeJ B g w) a)
      (trivializationAt F B a).baseSet := by
  have hp := chartPolar_smooth B g w a
  have hs := (contMDiffOn_const (c := (modelEquiv (E := F)).symm.toContinuousLinearMap)).clm_comp
    (hp.clm_comp (contMDiffOn_const (c := (modelEquiv (E := F)).toContinuousLinearMap)))
  exact hs.congr (fun x hx => nativeJ_coordinates B g w a x hx)

def compatibleComplex (g : SmoothBundleMetric (E := E) (F := F) B)
    (w : SymplecticVectorBundle (E := E) (F := F) B) :
    BundleComplexStructure (E := E) (F := F) B where
  operator := nativeJ B g w
  smooth := nativeJ_smooth B g w
  square x := by
    apply ContinuousLinearMap.ext
    intro u
    exact (native_spec B g w x).1 u

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem compatibleComplex_compatible (g : SmoothBundleMetric (E := E) (F := F) B)
    (w : SymplecticVectorBundle (E := E) (F := F) B) :
    Compatible B w (compatibleComplex B g w) := by
  have h (x : M) := transported_compatible
    (frame (F := F) B x x (FiberBundle.mem_baseSet_trivializationAt F B x))
    (g.pairing x) (w.form x) (g.positive x).1 (g.positive x).2 (w.nondegenerate x)
  exact ⟨fun x => (h x).1,fun x => (h x).2⟩

variable [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]

/-- First implication of the second bullet, §13.1 print74/PDF82:b007.
No metric, partition, local complex structure, or polar premise remains. -/
theorem symplecticBundle_compatibleComplex
    (w : SymplecticVectorBundle (E := E) (F := F) B) :
    ∃ J : BundleComplexStructure (E := E) (F := F) B, Compatible B w J := by
  obtain ⟨g⟩ := smoothBundleMetric_exists (E := E) (F := F) B
  exact ⟨compatibleComplex B g w,compatibleComplex_compatible B g w⟩

end CannasHarness.Smooth.Ch13BundleCompatibleFromSymplectic
