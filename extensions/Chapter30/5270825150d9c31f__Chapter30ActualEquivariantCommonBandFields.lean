import CannasHarness.Chapter30ActualProperCommonBandTransverseFields
import CannasHarness.Chapter30ActualEquivariantCompactMomentField

/-! Genuine Haar-equivariant compactly supported transverse fields
for arbitrary target directions, sharing one actual bump. No
equivariance of the initial choices and no flow are assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {D G E : Type} {M F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

omit [CompleteSpace E] [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ,D) ∞ G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Constant target derivative survives each pointwise original group
pullback by the actual derivative of the invariant map. -/
theorem actual_native_action_pullback_vector_moment_derivative
    (ψ : SmoothAction D G E M) (V : SmoothVectorField E M)
    (μ : M→F) (hμ : ContMDiff IE IF ∞ μ)
    (hInv : ∀ g p, μ (ψ.action g p)=μ p) (p : M) (g : G) :
    (mfderiv IE IF μ p) (nativeActionPullbackSection ψ V p g) =
      (mfderiv IE IF μ (ψ.action g p)) (V.atPoint (ψ.action g p)) := by
  let x := ψ.action g p
  let A : E→L[ℝ]F := mfderiv IE IF μ p
  let A₁ : E→L[ℝ]F := mfderiv IE IF μ (ψ.action g⁻¹ x)
  let B : E→L[ℝ]E := mfderiv IE IE (ψ.action g⁻¹) x
  let C : E→L[ℝ]F := mfderiv IE IF μ x
  have hx : ψ.action g⁻¹ x=p :=
    (ψ.mul g⁻¹ g p).symm.trans (by rw [inv_mul_cancel,ψ.one])
  have hF : μ ∘ ψ.action g⁻¹=μ := funext (hInv g⁻¹)
  have hA : A₁=A := congrArg (fun y : M => (show E→L[ℝ]F from mfderiv IE IF μ y)) hx
  have hD : (show E→L[ℝ]F from mfderiv IE IF (μ ∘ ψ.action g⁻¹) x)=A₁.comp B :=
    mfderiv_comp x (hμ.mdifferentiableAt (by simp))
      ((native_actual_action_element_smooth ψ g⁻¹).mdifferentiableAt (by simp))
  have hEq : A.comp B=C :=
    (congrArg (fun a : E→L[ℝ]F => a.comp B) hA).symm.trans
      (hD.symm.trans (congrArg (fun f : M→F => (show E→L[ℝ]F from mfderiv IE IF f x)) hF))
  exact congrArg (fun Q : E→L[ℝ]F => Q (V.atPoint x)) hEq

theorem actual_native_average_vector_moment_derivative
    (ν : Measure G) [IsFiniteMeasure ν] (hν : ν univ=1)
    (ψ : SmoothAction D G E M) (V : SmoothVectorField E M)
    (μ : M→F) (hμ : ContMDiff IE IF ∞ μ)
    (hInv : ∀ g p, μ (ψ.action g p)=μ p) (c : F→ℝ) (η : F)
    (hd : ∀ p,(mfderiv IE IF μ p) (V.atPoint p)=c (μ p) • η) (p : M) :
    (mfderiv IE IF μ p) ((nativeAveragedActionField ν hν ψ V).atPoint p)=c (μ p) • η := by
  let A : E→L[ℝ]F := mfderiv IE IF μ p
  let Vp : G→E := fun g => nativeActionPullbackSection ψ V p g
  have hVI : Integrable Vp ν := native_smooth_parameter_tangent_integrable ν
    (nativeActionPullbackSection ψ V) (native_action_pullback_section_smooth ψ V) p
  have h (g : G) : A (Vp g)=c (μ p) • η :=
    (actual_native_action_pullback_vector_moment_derivative ψ V μ hμ hInv p g).trans
      ((hd (ψ.action g p)).trans (congrArg (fun x => c x • η) (hInv g p)))
  change A (∫ g,Vp g ∂ν)=c (μ p) • η
  rw [←A.integral_comp_comm hVI,show (fun g : G => A (Vp g))=fun _ : G => c (μ p) • η from funext h]
  simp [Measure.real,hν]

variable [FiniteDimensional ℝ E] [T2Space M] [IsTopologicalGroup G]

/-- The same original proper regular band admits true compactly
supported equivariant smooth fields in every requested constant
target direction. The normalization is an actual common bump. -/
theorem actual_proper_common_band_equivariant_transverse_fields
    (ψ : SmoothAction D G E M) (μ : M→F)
    (hμ : ContMDiff IE IF ∞ μ) (hProper : IsProperMap μ)
    (hInv : ∀ g p, μ (ψ.action g p)=μ p)
    (a : F) (ha : a∈actualNativeRegularMomentValueSet (E:=E) μ) :
    ∃ c : ContDiffBump a, ∀ η : F, ∃ V : SmoothVectorField E M,
      (∀ g p,(show E from V.atPoint (ψ.action g p))=
        (mfderiv IE IE (ψ.action g) p) (V.atPoint p)) ∧
      (∀ p,(mfderiv IE IF μ p) (V.atPoint p)=c (μ p) • η) ∧
      closure {p | V.atPoint p≠0}⊆μ ⁻¹' Metric.closedBall a c.rOut ∧
      IsCompact (closure {p | V.atPoint p≠0}) := by
  obtain ⟨c,hFields⟩ := actual_proper_common_band_compact_transverse_fields μ hμ hProper a ha
  refine ⟨c,fun η => ?_⟩
  obtain ⟨V,hD,hSupp,_hVcomp⟩ := hFields η
  let ν : Measure G := CannasHarness.NativeInvariantMetric.compactHaar
  have hν : ν univ=1 := CannasHarness.NativeInvariantMetric.compactHaar_mass
  letI : IsProbabilityMeasure ν := ⟨hν⟩
  letI : IsMulLeftInvariant ν := by
    change IsMulLeftInvariant (CannasHarness.NativeInvariantMetric.compactHaar (G:=G))
    infer_instance
  let W := nativeAveragedActionField ν hν ψ V
  let δ : M→ℝ := fun p => dist (μ p) a
  have hδ : Continuous δ := hμ.continuous.dist continuous_const
  have hδInv (g : G) (p : M) : δ (ψ.action g p)=δ p := congrArg (fun v => dist v a) (hInv g p)
  have hC : closure {p | W.atPoint p≠0}⊆μ ⁻¹' Metric.closedBall a c.rOut :=
    nativeAveragedActionField_support ν hν ψ V δ hδ hδInv (Iic c.rOut) isClosed_Iic hSupp
  exact ⟨W,fun g p => nativeAveragedActionField_equivariant ν hν ψ V g p,
    fun p => actual_native_average_vector_moment_derivative ν hν ψ V μ hμ hInv c η hD p,
    hC,(hProper.isCompact_preimage (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure hC⟩

#print axioms actual_native_action_pullback_vector_moment_derivative
#print axioms actual_native_average_vector_moment_derivative
#print axioms actual_proper_common_band_equivariant_transverse_fields
end CannasHarness.Smooth.Ch30BookCircle
