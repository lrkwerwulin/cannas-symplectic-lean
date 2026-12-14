import CannasHarness.HW23ActualPolarDiskPuncture
import CannasHarness.HW23ActualMeasuredAnnulusFlux

/-! Exact full local disk equality in the same polar endpoint-mesh
model. The center cap is removed using proven radial additivity and
quadratic Ω control, without extending the primitive through the fixed
point or comparing to an intrinsic surface integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualPolarDiskEndpointIdentity
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualRadianInvariantMetricTransport
open CannasHarness.Smooth.HW23ActualExcisionOmegaMesh
open CannasHarness.Smooth.HW23ActualInnerBoundaryFiniteMeshIntegral
open CannasHarness.Smooth.HW23ActualMeasuredAnnulusFlux
open CannasHarness.Smooth.HW23ActualPolarDiskPuncture

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "T" => (2 * Real.pi)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "c" => extChartAt IE p

/-- The complete local polar **endpoint** Ω disk integral equals the
original signed fixed-point contribution minus the previously measured
clockwise flux on its outer circle. The unique limit of the same
punctured endpoint integral supplies the equality through radius zero.
No surface integral or global Stokes theorem is asserted. -/
theorem actualPolarDiskEndpoint_eq_fixedPoint_minus_clockwise
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (hFix : ∀ g : RadianCircle, g +ᵥ p = p)
    (hFinite : (actualSurfaceFixedSet M).Finite)
    (hFree : ∀ q ∉ actualSurfaceFixedSet M, ∀ g : RadianCircle, g +ᵥ q = q → g = 0)
    (μ : M → ℝ) (hμ : Continuous μ)
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContinuousOn (ordinaryChartMetric p G) (c).target)
    (hPos : ∀ q : M, ∀ v : E, v ≠ 0 → 0 < G q v v)
    (diag : ∀ v : E, G p v v = ‖v‖^2)
    (invAt : ∀ (g : RadianCircle) (v : E),
      G p (actualFixedTangent IE p g v) (actualFixedTangent IE p g v) = G p v v)
    (hInv : ActualRadianMetricInvariant G)
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (hΩ : ContinuousOn (fun y : E => ordinaryChartMetric p Ω y (e.symm 1) (e.symm Complex.I))
      (c).target)
    (b : ℝ) (hb : 0 < b)
    (hData : ∀ s ∈ Ioc (0:ℝ) b, ∀ t ∈ Icc (0:ℝ) T,
      ActualAnnularPolarMomentData p e G μ (s,t))
    (hHam : ∀ s ∈ Ioc (0:ℝ) b, ∀ t ∈ Icc (0:ℝ) T,
      ActualAnnularPolarHamiltonEquation p e μ Ω (s,t)) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      actualExcisionOmegaPolarEndpointIntegral p e Ω b =
        T*(μ p/(n:ℝ)) - actualClockwisePrimitiveFiniteMeshIntegral p e μ G b := by
  obtain ⟨n,hn,hClock⟩ := actualMeasuredAnnularOmegaEndpoint_shrinking p e hA hFix hFinite hFree
    μ hμ G hG hPos diag invAt hInv Ω hSkew b hb hData hHam
  have hDisk := actualPolarPuncturedEndpoint_tendsto_disk p e Ω hSkew hΩ b hb
    (fun r hr t ht => (hData r hr t ht).1)
  exact ⟨n,hn,tendsto_nhds_unique hDisk hClock⟩

#print axioms actualPolarDiskEndpoint_eq_fixedPoint_minus_clockwise
end CannasHarness.Smooth.HW23ActualPolarDiskEndpointIdentity
