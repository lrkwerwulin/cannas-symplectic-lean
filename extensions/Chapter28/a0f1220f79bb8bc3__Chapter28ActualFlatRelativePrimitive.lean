import CannasHarness.Chapter28FlatOrbitIntegralInvariance
import CannasHarness.Chapter06RelativePoincareComplete

/-! Actual relative primitive on the original associated radial orbit tube.
Uses the independently frozen native cylinder supplier. The zeroth term
is an exact native retraction pullback, not a supplied orbit manifold,
primitive, variation identity or symplectic normal-form witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold Interval
namespace CannasHarness.Chapter28ActualFlatRelativePrimitive
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06NativeHomotopyCharts
open CannasHarness.Smooth.Ch06NativeHomotopyAssembly
open CannasHarness.Smooth.Ch06RelativePoincareComplete
open CannasHarness.Smooth.Ch06CylinderCalculus
open CannasHarness.Smooth.Ch06PullbackCalculus
open CannasHarness.Smooth.Ch06NativeCartan
open CannasHarness.Smooth.Ch10GrayNativeAtlasRepair
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28FlatActualOrbitHomotopy
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (P : ActualRadialOrbitTube ψ p C)

section NativePrimitive
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [LieGroup 𝓘(ℝ,D) ∞ G] [FiniteDimensional ℝ E] in
/-- Exact horizontal endpoint normalization at the actual native chart
base. This does not replace the contraction by an invertible isotopy. -/
theorem actual_endpoint_horizontal
    (H : TubeQuotient P.tube × ℝ → TubeQuotient P.tube)
    (hH : letI := tubeChartedSpace P.tube; ContMDiff ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) I ∞ H)
    (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (q : TubeQuotient P.tube) (t : ℝ) :
    letI := tubeChartedSpace P.tube
    cylinderHorizontal (chartPullback H beta q) t (chartAt E q q) =
      Form.pullback (E := E) (fun x : TubeQuotient P.tube ↦ H (x,t)) beta q := by
  letI := tubeChartedSpace P.tube
  haveI := tube_isManifold P.tube
  have hy := chartPatch_base (E := E) q (mem_univ q)
  have hS := homotopy_slice_derivative H isOpen_univ hH.contMDiffOn (q := q) (mem_univ q) t
  apply ContinuousAlternatingMap.ext
  intro vs
  change beta (H ((chartAt E q).symm (chartAt E q q),t))
    (fun i ↦ (show (ℝ×E) →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ×E) I
      (chartHomotopy (E := E) H q) (t,chartAt E q q)) (0,vs i)) =
    beta (H (q,t)) (fun i ↦ (show E →L[ℝ] E from mfderiv I I (fun x ↦ H (x,t)) q) (vs i))
  rw [(chartAt E q).left_inv (mem_chart_source E q)]
  apply congrArg (beta (H (q,t)))
  funext i
  have h := chartHomotopy_space H isOpen_univ hH.contMDiffOn q t hy (vs i)
  rw [(chartAt E q).left_inv (mem_chart_source E q),chart_inverse_base] at h
  exact h.trans (congrArg (fun A : E →L[ℝ] E ↦ A (vs i)) hS).symm

/-- The actual separately named flat radial integral is a smooth
native one-form on the entire associated tube. -/
theorem flatOrbitIntegral_smoothOn
    (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hw : letI := tubeChartedSpace P.tube; Form.IsSmoothOn beta univ) :
    letI := tubeChartedSpace P.tube
    Form.IsSmoothOn (flatOrbitIntegral P beta) univ := by
  letI := tubeChartedSpace P.tube
  haveI := tube_isManifold P.tube
  exact nativePrimitive_smoothOn (flatOrbitHomotopy P) beta isOpen_univ
    (flatOrbitHomotopy_smooth P).contMDiffOn (fun _ _ _ ↦ mem_univ _) hw

/-- Native dα=β from closed β and its ACTUAL zero retraction pullback.
No primitive equation, orbit submanifold or homotopy identity is assumed. -/
theorem flatOrbitIntegral_exterior
    (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hw : letI := tubeChartedSpace P.tube; Form.IsSmoothOn beta univ)
    (hc : letI := tubeChartedSpace P.tube; ∀ q, Form.exteriorDerivative beta q = 0)
    (hZero : letI := tubeChartedSpace P.tube;
      Form.pullback (E := E) (radialMap P.tube 0) beta = 0)
    (q : TubeQuotient P.tube) :
    letI := tubeChartedSpace P.tube
    Form.exteriorDerivative (flatOrbitIntegral P beta) q = beta q := by
  letI := tubeChartedSpace P.tube
  haveI := tube_isManifold P.tube
  let H := flatOrbitHomotopy P
  have hH := (flatOrbitHomotopy_smooth P).contMDiffOn (s := (univ : Set (TubeQuotient P.tube)) ×ˢ univ)
  have hy := chartPatch_base (E := E) q (mem_univ q)
  have hEq : (nativePrimitive H beta).inChart q =ᶠ[𝓝 (chartAt E q q)] chartPrimitive H beta q := by
    filter_upwards [(chartPatch_open q isOpen_univ).mem_nhds hy] with z hz
    exact nativePrimitive_inChart H beta isOpen_univ hH (fun _ _ _ ↦ mem_univ _) hw q hz
  have hZeroEndpoint : cylinderHorizontal (chartPullback H beta q) 0 (chartAt E q q) = 0 := by
    rw [actual_endpoint_horizontal P H (flatOrbitHomotopy_smooth P) beta q 0]
    have he : (fun x : TubeQuotient P.tube ↦ H (x,0)) = radialMap P.tube 0 :=
      funext (flatOrbitHomotopy_zero P)
    rw [he,hZero]
    rfl
  change (nativePrimitive H beta).exteriorDerivative q = beta q
  rw [exterior_at_base,hEq.extDeriv_eq,
    chartPrimitive_exterior H beta isOpen_univ hH (fun _ _ _ ↦ mem_univ _) hw
      (fun x _ ↦ hc x) q hy,
    endpoint_one H beta isOpen_univ hH (fun x _ ↦ flatOrbitHomotopy_one P x) q hy,
    hZeroEndpoint,sub_zero]
  exact inChart_base beta q
end NativePrimitive

/-- The ENTIRE ambient one-form fibre is zero on the actual original
zero orbit, not just its pullback along orbit tangents. -/
theorem flatOrbitIntegral_zero_on_orbit
    (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (q : TubeQuotient P.tube) (hq : q ∈ zeroOrbit P.tube) : flatOrbitIntegral P beta q = 0 := by
  letI := tubeChartedSpace P.tube
  exact nativePrimitive_zero_on_fixed (flatOrbitHomotopy P) beta isOpen_univ
    (flatOrbitHomotopy_smooth P).contMDiffOn q (mem_univ q)
    (flatOrbitHomotopy_relative P q hq)

end CannasHarness.Chapter28ActualFlatRelativePrimitive
