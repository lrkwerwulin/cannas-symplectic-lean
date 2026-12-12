import CannasHarness.Chapter30NativeGroupPullbackCovariance
import CannasHarness.Chapter30ActualSmoothAverageTangentSection
import CannasHarness.Chapter30ActualProperMomentCompactSupport
import CannasHarness.NativeInvariantMetric
import Mathlib.MeasureTheory.Group.Integral

/-! The actual normalized Haar average of the genuine compactly
supported transverse field for a proper invariant scalar moment.
Smoothness, equivariance, exact original differential normalization
and native support are all proved. Not an assertion about its flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 21000000

noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

section Average
variable {D G E : Type} {M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- The actual compact average of the original pullback family,
with the previously proved native smoothness bundled. -/
def nativeAveragedActionField (ν : Measure G) [IsFiniteMeasure ν] (hν : ν univ=1)
    (ψ : SmoothAction D G E M) (V : SmoothVectorField E M) : SmoothVectorField E M :=
  ⟨nativeCompactAverageTangentValue ν (nativeActionPullbackSection ψ V),
    native_compact_average_tangent_smooth ν hν _
      (native_action_pullback_section_smooth ψ V)⟩

/-- The original pullback covariance plus actual Haar translation
gives true equivariance of the bundled average at every point. -/
theorem nativeAveragedActionField_equivariant
    [IsTopologicalGroup G] (ν : Measure G) [IsFiniteMeasure ν] [IsMulLeftInvariant ν]
    (hν : ν univ=1) (ψ : SmoothAction D G E M) (V : SmoothVectorField E M)
    (h : G) (p : M) :
    (show E from (nativeAveragedActionField ν hν ψ V).atPoint (ψ.action h p)) =
      (show E →L[ℝ] E from mfderiv IE IE (ψ.action h) p)
        ((nativeAveragedActionField ν hν ψ V).atPoint p) := by
  let A : E →L[ℝ] E := mfderiv IE IE (ψ.action h) p
  let F : G → E := fun g => nativeActionPullbackSection ψ V p g
  have hFI : Integrable F ν := native_smooth_parameter_tangent_integrable ν
    (nativeActionPullbackSection ψ V) (native_action_pullback_section_smooth ψ V) p
  change (∫ g, (show E from nativeActionPullbackSection ψ V (ψ.action h p) g) ∂ν)=
    A (∫ g, F g ∂ν)
  calc
    _ = ∫ g, A (F (g*h)) ∂ν := integral_congr_ae (Eventually.of_forall
      (fun g => native_action_pullback_covariance ψ V g h p))
    _ = ∫ g, A (F (h*g)) ∂ν := integral_congr_ae (Eventually.of_forall
      (fun g => congrArg (fun k : G => A (F k)) (mul_comm g h)))
    _ = ∫ g, A (F g) ∂ν := integral_mul_left_eq_self (μ:=ν) (fun g => A (F g)) h
    _ = _ := A.integral_comp_comm hFI

/-- Exact scalar moment-bump derivative survives genuine averaging,
because the original smooth invariant moment derivative commutes with
each original pulled-back vector. -/
theorem nativeAveragedActionField_moment_derivative
    (ν : Measure G) [IsFiniteMeasure ν] (hν : ν univ=1)
    (ψ : SmoothAction D G E M) (V : SmoothVectorField E M)
    (μ : M → ℝ) (hμ : ContMDiff IE 𝓘(ℝ,ℝ) ∞ μ)
    (hInv : ∀ (g : G) (p : M), μ (ψ.action g p)=μ p)
    (c : ℝ → ℝ)
    (hd : ∀ p, (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) μ p) (V.atPoint p)=c (μ p))
    (p : M) :
    (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) μ p)
      ((nativeAveragedActionField ν hν ψ V).atPoint p)=c (μ p) := by
  let A : E →L[ℝ] ℝ := mfderiv IE 𝓘(ℝ,ℝ) μ p
  let F : G → E := fun g => nativeActionPullbackSection ψ V p g
  have hFI : Integrable F ν := native_smooth_parameter_tangent_integrable ν
    (nativeActionPullbackSection ψ V) (native_action_pullback_section_smooth ψ V) p
  have h : ∀ g : G, A (F g)=c (μ p) := fun g =>
    (native_action_pullback_moment_derivative ψ V μ hμ hInv p g).trans
      ((hd (ψ.action g p)).trans (congrArg c (hInv g p)))
  change A (∫ g, F g ∂ν)=c (μ p)
  rw [← A.integral_comp_comm hFI,show (fun g : G => A (F g))=fun _ : G => c (μ p) from funext h]
  simp [Measure.real,hν]

/-- The actual support stays in an original closed invariant moment
band. This is a full closed-support assertion and does not depend
on choosing any invariant cutoff after the average. -/
theorem nativeAveragedActionField_support
    (ν : Measure G) [IsFiniteMeasure ν] (hν : ν univ=1)
    (ψ : SmoothAction D G E M) (V : SmoothVectorField E M)
    (μ : M → ℝ) (hμ : Continuous μ)
    (hInv : ∀ (g : G) (p : M), μ (ψ.action g p)=μ p)
    (B : Set ℝ) (hB : IsClosed B)
    (hSupport : closure {p | V.atPoint p≠0} ⊆ μ ⁻¹' B) :
    closure {p | (nativeAveragedActionField ν hν ψ V).atPoint p≠0} ⊆ μ ⁻¹' B := by
  apply closure_minimal _ (hB.preimage hμ)
  intro p hp
  by_contra h
  have hZero (g : G) : (show E from nativeActionPullbackSection ψ V p g)=0 := by
    have hV : V.atPoint (ψ.action g p)=0 := by
      by_contra h0
      have ha : μ (ψ.action g p)∈B := hSupport (subset_closure h0)
      have hpB : μ p∈B := by rwa [hInv g p] at ha
      exact h hpB
    let A : E →L[ℝ] E := mfderiv IE IE (ψ.action g⁻¹) (ψ.action g p)
    let x : E := V.atPoint (ψ.action g p)
    have hx : x=0 := hV
    change A x=0
    rw [hx,map_zero]
  apply hp
  change (∫ g, (show E from nativeActionPullbackSection ψ V p g) ∂ν)=0
  rw [show (fun g : G => (show E from nativeActionPullbackSection ψ V p g))=
    fun _ : G => (0:E) from funext hZero,integral_zero]

end Average

section Original
variable {G E : Type} {M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)

/-- With the actual compact group's normalized Haar measure, an
original proper invariant scalar moment regular at zero has an
actual smooth equivariant compactly supported normalized field.
Its normalization on a positive-width band is genuine, with no
auxiliary gradient or supplied invariant distribution. -/
theorem actual_proper_moment_equivariant_compact_transverse_field
    (ψ : SmoothAction ℝ G E M) (μ : M → ℝ)
    (hμ : ContMDiff IE 𝓘(ℝ,ℝ) ∞ μ) (hProper : IsProperMap μ)
    (hInv : ∀ (g : G) (p : M), μ (ψ.action g p)=μ p)
    (hReg : ∀ p, μ p=0 → Surjective (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) μ p)) :
    ∃ (c : ContDiffBump (0:ℝ)) (W : SmoothVectorField E M),
      (∀ g p, (show E from W.atPoint (ψ.action g p))=
        (show E →L[ℝ] E from mfderiv IE IE (ψ.action g) p) (W.atPoint p)) ∧
      (∀ p, (show E →L[ℝ] ℝ from mfderiv IE 𝓘(ℝ,ℝ) μ p) (W.atPoint p)=c (μ p)) ∧
      closure {p | W.atPoint p≠0} ⊆ μ ⁻¹' Metric.closedBall 0 c.rOut ∧
      IsCompact (closure {p | W.atPoint p≠0}) := by
  obtain ⟨c,V,hD,hSupp,_hComp⟩ := actual_proper_moment_compact_supported_transverse_field μ hμ hProper hReg
  let ν : Measure G := CannasHarness.NativeInvariantMetric.compactHaar
  have hν : ν univ=1 := CannasHarness.NativeInvariantMetric.compactHaar_mass
  letI : IsProbabilityMeasure ν := ⟨hν⟩
  letI : IsMulLeftInvariant ν := by
    change IsMulLeftInvariant (CannasHarness.NativeInvariantMetric.compactHaar (G:=G))
    infer_instance
  let W := nativeAveragedActionField ν hν ψ V
  have hC : closure {p | W.atPoint p≠0} ⊆ μ ⁻¹' Metric.closedBall 0 c.rOut :=
    nativeAveragedActionField_support ν hν ψ V μ hμ.continuous hInv _
      Metric.isClosed_closedBall hSupp
  exact ⟨c,W,fun g p => nativeAveragedActionField_equivariant ν hν ψ V g p,
    fun p => nativeAveragedActionField_moment_derivative ν hν ψ V μ hμ hInv c hD p,
    hC,(hProper.isCompact_preimage (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure hC⟩

end Original

#print axioms nativeAveragedActionField_equivariant
#print axioms nativeAveragedActionField_moment_derivative
#print axioms nativeAveragedActionField_support
#print axioms actual_proper_moment_equivariant_compact_transverse_field
end CannasHarness.Smooth.Ch30ActualCircleCoupling
