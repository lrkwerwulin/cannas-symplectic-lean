import CannasHarness.Chapter30ActualCompleteDirectionMomentTranslation
import CannasHarness.Chapter30ActualEquivariantCommonBandFields
import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow

/-! Each fixed target direction of the original proper regular band
now has a genuine jointly C∞ equivariant complete native flow and
exact original signed translation on the actual core. No claim of
commutation or joint dependence on the direction is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27NativeCompactFlow Ch30ActualCircleCoupling

variable {D G E : Type} {M F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR

/-- Construct actual all-time native flows independently for each true
target direction using the same genuine bump, without assuming a
flow, equivariant field, complete ambient manifold, or finite isotropy. -/
theorem actual_original_equivariant_complete_direction_flows
    (ψ : SmoothAction D G E M) (μ : M→F)
    (hμ : ContMDiff IE IF ∞ μ) (hProper : IsProperMap μ)
    (hInv : ∀ g p, μ (ψ.action g p)=μ p)
    (a : F) (ha : a∈actualNativeRegularMomentValueSet (E:=E) μ) :
    ∃ c : ContDiffBump a, ∀ η : F,
      ∃ (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V),
        ContMDiff IP IE ∞ P.eval ∧
        (∀ g p t, P.eval (ψ.action g p,t)=ψ.action g (P.eval (p,t))) ∧
        (∀ p (T : ℝ), 0<T → dist (μ p) a+T*‖η‖≤c.rIn →
          ∀ t∈Ioo (-T) T, μ (P.eval (p,t))=μ p+t • η) := by
  obtain ⟨c,hF⟩ := actual_proper_common_band_equivariant_transverse_fields ψ μ hμ hProper hInv a ha
  refine ⟨c,fun η => ?_⟩
  obtain ⟨V,hEqui,hd,_hSupp,hK⟩ := hF η
  obtain ⟨P,hSmooth⟩ := actual_native_smooth_compactly_supported_complete_flow V hK
  exact ⟨V,P,hSmooth,
    fun g p t => actual_native_complete_flow_equivariant ψ V P hEqui g p t,
    fun p T hT hC t ht => actual_native_complete_flow_vector_moment_translation c η V P μ hμ hd p T hT hC t ht⟩

#print axioms actual_original_equivariant_complete_direction_flows
end CannasHarness.Smooth.Ch30BookCircle
