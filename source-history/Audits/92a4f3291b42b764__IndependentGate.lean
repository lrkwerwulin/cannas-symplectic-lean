import CannasHarness.Chapter27ActualEffectiveDimensionConnected

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HigherRank.Raw
open CannasHarness.Chapter29StandardCircleProductManifold

universe u
variable {E : Type} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- Explicit connected repair, not a literal proof of old 27.3. -/
theorem connected_repair_native_dimension_bound (I : Type u) [Fintype I] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ →
      (∀ g : I → Circle, (∀ p : M, ψ.action g p=p) → g=1) →
      2*Module.finrank ℝ (CircleProductModel I) ≤ Module.finrank ℝ E :=
  actual_connected_effective_torus_dimension_bound

omit [CompleteSpace E] [T2Space M] [ConnectedSpace M] in
/-- The actual original infinitesimal orbit is isotropic independently
of effectivity or connectedness. No selected model tangent. -/
theorem literal_original_orbit_tangent_isotropic (I : Type u) [Fintype I] :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (p : M) (X Y : CircleProductModel I),
      Form.eval₂ w.form p (ψ.fundamental X p) (ψ.fundamental Y p)=0 :=
  actual_original_native_orbit_tangent_isotropic

#print axioms connected_repair_native_dimension_bound
#print axioms literal_original_orbit_tangent_isotropic
end CannasHarness.Smooth.Ch27HigherRank.Raw
