import CannasHarness.Chapter13BundlePolarCoordinates
import CannasHarness.Chapter13BundleAlternation

/-! # A compatible symplectic pairing on the original complex bundle
Given the internally constructed smooth positive metric g, alternatize
(u,v)↦g(Ju,v). This gives the actual smooth positive-compatible skew form
on the same real fibers; no closedness is appropriate for a vector bundle. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch13BundleSymplecticFromComplex
open Ch13Bundle Ch13BundleMetricConstruction Ch13BundlePolarCoordinates
  Ch13RawTwoFormPairing Ch13BundleAlternation

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
variable (B : M → Type*) [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)]
  [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℝ F B]
  [IsManifold 𝓘(ℝ,E) ∞ M] [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]
local notation "IE" => 𝓘(ℝ,E)

def complexForm (g : SmoothBundleMetric (E := E) (F := F) B)
    (J : BundleComplexStructure (E := E) (F := F) B) : FiberForm B := fun x =>
  alternateBilin ((g.pairing x).comp (J.operator x))

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem complexForm_eval (g : SmoothBundleMetric (E := E) (F := F) B)
    (J : BundleComplexStructure (E := E) (F := F) B) (x : M) (u v : B x) :
    complexForm B g J x ![u,v] =
      g.pairing x (J.operator x u) v - g.pairing x (J.operator x v) u := alternateBilin_apply _ _ _

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem complex_square (J : BundleComplexStructure (E := E) (F := F) B) (x : M) (u : B x) :
    J.operator x (J.operator x u) = -u :=
  congrArg (fun T : B x →L[ℝ] B x => T u) (J.square x)

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem complexForm_positive (g : SmoothBundleMetric (E := E) (F := F) B)
    (J : BundleComplexStructure (E := E) (F := F) B) (x : M) (u : B x) (hu : u ≠ 0) :
    0 < complexForm B g J x ![u,J.operator x u] := by
  rw [complexForm_eval,complex_square]
  have hp := (g.positive x).2 u hu
  have hn : 0 ≤ g.pairing x (J.operator x u) (J.operator x u) := by
    by_cases hz : J.operator x u = 0
    · simp [hz]
    · exact ((g.positive x).2 _ hz).le
  simp only [map_neg,neg_apply]
  linarith

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem complexForm_preserves (g : SmoothBundleMetric (E := E) (F := F) B)
    (J : BundleComplexStructure (E := E) (F := F) B) (x : M) (u v : B x) :
    complexForm B g J x ![J.operator x u,J.operator x v] = complexForm B g J x ![u,v] := by
  rw [complexForm_eval,complexForm_eval,complex_square,complex_square]
  simp only [map_neg,neg_apply]
  rw [(g.positive x).1 u (J.operator x v),(g.positive x).1 v (J.operator x u)]
  ring

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The original local form coefficients, including the actual bundle
transition, are the alternation of the original local metric/J data. -/
theorem complexForm_coordinates (g : SmoothBundleMetric (E := E) (F := F) B)
    (J : BundleComplexStructure (E := E) (F := F) B) (a x : M)
    (hx : x ∈ (trivializationAt F B a).baseSet) :
    formInTrivialization (F := F) B (complexForm B g J) a x =
      alternateBilin ((metricCoefficients B g a x).comp (operatorInTrivialization (F := F) B J.operator a x)) := by
  change (alternateBilin ((g.pairing x).comp (J.operator x))).compContinuousLinearMap
    ((trivializationAt F B a).symmL ℝ x) = _
  rw [alternateBilin_pullback]
  apply congrArg alternateBilin
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change g.pairing x (J.operator x ((trivializationAt F B a).symmL ℝ x u))
      ((trivializationAt F B a).symmL ℝ x v) =
    g.pairing x ((trivializationAt F B a).symmL ℝ x
      ((trivializationAt F B a).continuousLinearMapAt ℝ x
        (J.operator x ((trivializationAt F B a).symmL ℝ x u))))
      ((trivializationAt F B a).symmL ℝ x v)
  rw [(trivializationAt F B a).symmL_continuousLinearMapAt hx]

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual alternating field is smooth in the given native atlas. -/
theorem complexForm_smooth (g : SmoothBundleMetric (E := E) (F := F) B)
    (J : BundleComplexStructure (E := E) (F := F) B) (a : M) :
    ContMDiffOn IE 𝓘(ℝ,TwoForm F) ∞ (formInTrivialization (F := F) B (complexForm B g J) a)
      (trivializationAt F B a).baseSet := by
  have hs := (alternateBilin (V := F)).contMDiff.comp_contMDiffOn
    ((metricCoefficients_smooth B g a).clm_comp (J.smooth a))
  exact hs.congr (fun x hx => complexForm_coordinates B g J a x hx)

def compatibleSymplectic (g : SmoothBundleMetric (E := E) (F := F) B)
    (J : BundleComplexStructure (E := E) (F := F) B) : SymplecticVectorBundle (E := E) (F := F) B where
  form := complexForm B g J
  smooth := complexForm_smooth B g J
  nondegenerate x u hu := by
    by_contra h0
    have h := complexForm_positive B g J x u h0
    have hz := hu (J.operator x u)
    linarith

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem compatibleSymplectic_compatible (g : SmoothBundleMetric (E := E) (F := F) B)
    (J : BundleComplexStructure (E := E) (F := F) B) :
    Compatible B (compatibleSymplectic B g J) J :=
  ⟨complexForm_preserves B g J,complexForm_positive B g J⟩

variable [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]

/-- Converse implication of §13.1 print74/PDF82:b007, with the metric
constructed internally and on the original real fibers. -/
theorem complexBundle_compatibleSymplectic
    (J : BundleComplexStructure (E := E) (F := F) B) :
    ∃ w : SymplecticVectorBundle (E := E) (F := F) B, Compatible B w J := by
  obtain ⟨g⟩ := smoothBundleMetric_exists (E := E) (F := F) B
  exact ⟨compatibleSymplectic B g J,compatibleSymplectic_compatible B g J⟩

end CannasHarness.Smooth.Ch13BundleSymplecticFromComplex
