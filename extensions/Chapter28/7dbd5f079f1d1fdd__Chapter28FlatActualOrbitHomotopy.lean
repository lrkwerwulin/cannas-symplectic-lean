import CannasHarness.Chapter28ActualRelativeLiftBasic
import CannasHarness.Chapter06NativeHomotopyCharts

/-! The actual radial orbit homotopy, genuinely flattened in real time.
Its timing is NOT identified with the original radial parameter. The
actual endpoints, original orbit fixation, G action and native smooth
all-time region are preserved. No symplectic model is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28FlatActualOrbitHomotopy
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06NativeHomotopyCharts
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28ActualSmoothAssociatedTube
open CannasHarness.Chapter28ActualAssociatedRadialMaps
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28ActualFiberContraction
open CannasHarness.Chapter28RadialActionNativeDerivatives
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  {C : ActualStabilizerTransverseChart ψ p L N}
  (P : ActualRadialOrbitTube ψ p C)

/-- Actual radial quotient homotopy with the genuine smoothTransition
clock. It is NOT called a flow/isotopy or an equal-timing extension. -/
def flatOrbitHomotopy (pt : TubeQuotient P.tube × ℝ) : TubeQuotient P.tube :=
  radialMap P.tube (Real.smoothTransition pt.2) pt.1

/-- The actual image clock always stays in the proved balanced window. -/
theorem flatOrbit_clock_valid (t : ℝ) : |Real.smoothTransition t| ≤ 1 := by
  rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
  exact Real.smoothTransition.le_one t

/-- Actual all-real-time native C∞, derived by composition with the
already proved true joint radial germs, including at flat endpoints. -/
theorem flatOrbitHomotopy_smooth [LieGroup 𝓘(ℝ,D) ∞ G] :
    letI := tubeChartedSpace P.tube
    ContMDiff ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) I ∞ (flatOrbitHomotopy P) := by
  letI := tubeChartedSpace P.tube
  have ht : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ Real.smoothTransition := Real.smoothTransition.contDiff.contMDiff
  have hJ : ContMDiff ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) ((𝓘(ℝ,ℝ)).prod I) ∞
      (fun pt : TubeQuotient P.tube × ℝ ↦ (Real.smoothTransition pt.2,pt.1)) :=
    (ht.comp contMDiff_snd).prodMk contMDiff_fst
  intro pt
  exact (radial_joint_native_smooth P (Real.smoothTransition pt.2) (flatOrbit_clock_valid pt.2) pt.1).comp pt hJ.contMDiffAt

/-- Exact zero endpoint of the reparameterized actual homotopy. -/
theorem flatOrbitHomotopy_zero (q : TubeQuotient P.tube) :
    flatOrbitHomotopy P (q,0) = radialMap P.tube 0 q := by
  simp only [flatOrbitHomotopy,Real.smoothTransition.zero]

/-- Exact identity endpoint; no retraction statement is assumed. -/
theorem flatOrbitHomotopy_one (q : TubeQuotient P.tube) : flatOrbitHomotopy P (q,1) = q := by
  simp only [flatOrbitHomotopy,Real.smoothTransition.one,radialMap_one]

/-- The ACTUAL original orbit is fixed for all real times, not only in
an asserted closed-time contraction interface. -/
theorem flatOrbitHomotopy_relative (q : TubeQuotient P.tube) (hq : q ∈ zeroOrbit P.tube) (t : ℝ) :
    flatOrbitHomotopy P (q,t) = q := by
  obtain ⟨g,rfl⟩ := hq
  exact radialMap_fixes_orbit P.tube (Real.smoothTransition t) g

/-- All-real-time equivariance under the actual original G action. -/
theorem flatOrbitHomotopy_equivariant (a : G) (q : TubeQuotient P.tube) (t : ℝ) :
    flatOrbitHomotopy P (quotientAction P.tube a q,t) = quotientAction P.tube a (flatOrbitHomotopy P (q,t)) :=
  radialMap_alltime_G_equivariant P.tube (Real.smoothTransition t) a q

/-- A separately named ACTUAL flattened integral, using the accepted
intrinsic noninvertible nativePrimitive definition. No equality with
relativeCandidate under the original radial timing is asserted here. -/
def flatOrbitIntegral (beta : TubeQuotient P.tube → E [⋀^Fin 2]→L[ℝ] ℝ)
    (q : TubeQuotient P.tube) : E [⋀^Fin 1]→L[ℝ] ℝ := by
  letI := tubeChartedSpace P.tube
  exact nativePrimitive (E := E) (flatOrbitHomotopy P) beta q

end CannasHarness.Chapter28FlatActualOrbitHomotopy
