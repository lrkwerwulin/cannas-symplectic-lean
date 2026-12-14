import CannasHarness.HW23ActualFixedRadiusBoundaryContinuity
import CannasHarness.HW23ActualChartMetricNorm
import CannasHarness.Chapter30MarkedFiniteEndpointMesh

/-! The actual clockwise negative-moment connection coefficient is
integrated using the already verified signed endpoint finite-mesh
integral. Its fixed-radius mesh convergence and shrinking-radius
limit are both proved. This is not an invocation of Stokes or a
comparison to a separate manifold integration API. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualInnerBoundaryFiniteMeshIntegral
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualChartMetricNorm
open CannasHarness.Smooth.HW23ActualSmallCircleMetricLimit
open CannasHarness.Smooth.HW23ActualMomentSmallCircleLimit
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualFixedRadiusBoundaryContinuity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "T" => (2*Real.pi)
variable (p : M)
local notation "c" => extChartAt IE p
local notation "z₀" => extChartAt IE p p

private theorem markedEndpointIntegral_const_fullRadian (k : ℝ) :
    markedEndpointIntegral (fun _ : ℝ => k) 0 T = T*k := by
  have hT : 0 ≤ T := (mul_pos (by norm_num) Real.pi_pos).le
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  have h1 : T ∈ Icc 0 T := ⟨hT,le_rfl⟩
  have hCompact : IsCompact (Icc (0:ℝ) T) := isCompact_Icc
  have hCont : ContinuousOn (fun _ : ℝ => k) (Icc 0 T) := continuousOn_const
  have hLim := marked_endpoint_mean_tendsto hCompact (convex_Icc 0 T) hCont h0 h1
  have hEq : markedEndpointMean (fun _ : ℝ => k) 0 T = k := by
    refine tendsto_nhds_unique hLim (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (marked_mesh_average_const k hn).symm
  rw [markedEndpointIntegral,hEq,sub_zero,smul_eq_mul]

/-- Exact signed endpoint integral of the actual clockwise evaluation.
There is no abstract or supplied boundary integral in its definition. -/
def actualClockwisePrimitiveFiniteMeshIntegral (e : E ≃ₗᵢ[ℝ] ℂ)
    (μ : M → ℝ) (G : M → E →L[ℝ] E →L[ℝ] ℝ) (r : ℝ) : ℝ :=
  markedEndpointIntegral (actualClockwisePrimitiveCoeff p e μ G r) 0 T

/-- For the same original Hamiltonian normalization and true native
clockwise small circle: the existing signed endpoint sums converge at
each sufficiently small fixed radius; their exact integral tends,
as radius goes to zero, to the signed coefficient from the actual
primitive tangent weight. It uses chartwise metric continuity, not
only the center continuity of the asymptotic coefficient estimate. -/
theorem actualInnerBoundary_primitiveFiniteMesh_limit
    (e : E ≃ₗᵢ[ℝ] ℂ)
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
      G p (actualFixedTangent IE p g v) (actualFixedTangent IE p g v) = G p v v) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < δ →
        let f := actualClockwisePrimitiveCoeff p e μ G r
        let J := actualClockwisePrimitiveFiniteMeshIntegral p e μ G r
        ContinuousOn f (Icc 0 T) ∧
        Tendsto (fun m : ℕ => markedEndpointSum f m 0 T) atTop (𝓝 J) ∧
        |J - T * (μ p/(n : ℝ))| < ε := by
  have hG' : ContinuousAt (ordinaryChartMetric p G) z₀ :=
    (hG z₀ (mem_extChartAt_target p)).continuousAt
      ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
  have hEval (u v : E) : ContinuousAt (fun y : E => ordinaryChartMetric p G y u v) z₀ :=
    (hG'.clm_apply (continuousAt_const : ContinuousAt (fun _ : E => u) z₀)).clm_apply
      (continuousAt_const : ContinuousAt (fun _ : E => v) z₀)
  have hG₀ := actualChartMetric_operatorNorm_from_four e p G
    (hEval _ _) (hEval _ _) (hEval _ _) (hEval _ _)
  obtain ⟨n,hn,hLimit⟩ :=
    actualMomentNormalizedContraction_smallCircle_uniform p e hA hFix hFinite hFree μ
      hμ.continuousAt G diag invAt hG₀
  refine ⟨n,hn,?_⟩
  intro ε hε
  have hT : 0 < T := mul_pos (by norm_num) Real.pi_pos
  let η := (ε/2)/T
  have hη : 0 < η := div_pos (half_pos hε) hT
  obtain ⟨δ,hδ,hU⟩ := hLimit η hη
  refine ⟨δ,hδ,?_⟩
  intro r hr hdr
  let f := actualClockwisePrimitiveCoeff p e μ G r
  let K := μ p/(n : ℝ)
  let J := actualClockwisePrimitiveFiniteMeshIntegral p e μ G r
  have hSmall (t : ℝ) := hU r hr hdr (-t)
  have hFC : ContinuousOn f (Icc 0 T) :=
    actualClockwisePrimitiveCoeff_continuousOn p e hA μ hμ G hG hPos r (Icc 0 T)
      (fun t _ => (hSmall t).1) (fun t _ => (hSmall t).2.1)
  have hF (t : ℝ) : |f t - K| < η := by
    obtain ⟨hy,_,hh⟩ := hSmall t
    change |-(μ (actualClockwiseNativeCircle p e r t) *
      actualNativeNormalizedCovector G (actualClockwiseNativeCircle p e r t)
        ((show ℝ →L[ℝ] E from mfderiv IR IE (actualClockwiseNativeCircle p e r) t) 1)) - K| < η
    rw [actualClockwiseNativeCircle_velocity p e r t hy,map_neg,mul_neg,neg_neg]
    exact hh
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have h1 : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  refine ⟨hFC,marked_endpoint_sum_tendsto isCompact_Icc (convex_Icc _ _) hFC h0 h1,?_⟩
  have hb := marked_endpoint_integral_sub_norm_le
    (g := fun _ : ℝ => K) isCompact_Icc (convex_Icc _ _) hFC continuousOn_const h0 h1
      (fun u (_ : u ∈ Icc (0:ℝ) 1) => by
        rw [Real.norm_eq_abs]
        exact (hF (markedClockBetween 0 T u)).le)
  rw [markedEndpointIntegral_const_fullRadian,sub_zero,abs_of_pos hT,Real.norm_eq_abs] at hb
  change |J - T*K| < ε
  have hη' : T*η = ε/2 := by dsimp [η]; field_simp [hT.ne']
  calc
    |J - T*K| ≤ T*η := hb
    _ = ε/2 := hη'
    _ < ε := by linarith

#print axioms actualInnerBoundary_primitiveFiniteMesh_limit
end CannasHarness.Smooth.HW23ActualInnerBoundaryFiniteMeshIntegral
