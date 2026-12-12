import CannasHarness.Chapter27FixedComponentInclusion
import CannasHarness.Chapter27NativeSmoothClosedPullback
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27FixedAtlas
open Ch27MorseFixed Ch27HaarFixedTangent Ch27NativePullback
open CannasHarness.Chapter28CompactFixedTangentAverage
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual pullback nondegeneracy on the CONSTRUCTED original fixed
component manifold, from the exact native inclusion tangent image and
actual Haar symplectic fixed tangent. No submanifold/ND input. -/
theorem actualFixedComponent_pullback_nondegenerate (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    letI := actualFixedComponent_isManifold ψ p
    Form.IsNondegenerate (Form.pullback (E := actualFixedSpace ψ p) (componentInclusion ψ p) w.form) := by
  letI := componentChartedSpace ψ p
  letI := actualFixedComponent_isManifold ψ p
  intro q u hu
  let L : actualFixedSpace ψ p →L[ℝ] E :=
    mfderiv 𝓘(ℝ,actualFixedSpace ψ p) 𝓘(ℝ,E) (componentInclusion ψ p) q
  have hle : LinearMap.range L.toLinearMap ≤ actualFixedSpace ψ q.1 :=
    componentInclusion_range_le_fixed ψ p q
  have heq : LinearMap.range L.toLinearMap = actualFixedSpace ψ q.1 :=
    componentInclusion_range_eq_fixed ψ p q
  have hlu : L u ∈ actualFixedSpace ψ q.1 := hle ⟨u,rfl⟩
  have hz : (⟨L u,hlu⟩ : actualFixedSpace ψ q.1) = 0 := by
    apply original_fixed_tangent_nondegenerate ψ w hψ (q.1 : M) q.1.2
    intro v
    have hv : (v : E) ∈ LinearMap.range L.toLinearMap := heq.symm ▸ v.2
    obtain ⟨z,hz⟩ := hv
    have h := hu z
    have hform : Form.eval₂ (Form.pullback (E := actualFixedSpace ψ p) (componentInclusion ψ p) w.form) q u z =
        (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (q.1 : M)) ![L u,L z] := by
      apply congrArg (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (q.1 : M))
      funext i
      fin_cases i <;> rfl
    have hh := hform.symm.trans h
    have hz' : L z = (v : E) := hz
    exact (congrArg (fun t : E =>
      (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (q.1 : M)) ![L u,t]) hz').symm.trans hh
  apply componentInclusion_mfderiv_injective ψ p q
  exact (congrArg (fun v : actualFixedSpace ψ q.1 => (v : E)) hz).trans L.map_zero.symm

/-- A genuine global native smooth/closed/nondegenerate symplectic form
on EACH original fixed connected component, with its constructed atlas
and unchanged inherited topology. It is exactly ORIGINAL omega pullback. -/
def actualFixedComponentSymplecticForm (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w) (p : originalFixedSet ψ) :
    letI := componentChartedSpace ψ p
    letI := actualFixedComponent_isManifold ψ p
    SymplecticForm (actualFixedSpace ψ p) (ActualFixedComponent ψ p) := by
  letI := componentChartedSpace ψ p
  letI := actualFixedComponent_isManifold ψ p
  exact {
    form := Form.pullback (E := actualFixedSpace ψ p) (componentInclusion ψ p) w.form
    isSymplectic := ⟨native_pullback_smooth _ (componentInclusion_contMDiff ψ p) _ w.isSymplectic.1,
      native_pullback_closed _ (componentInclusion_contMDiff ψ p) _ w.isSymplectic.1 w.isSymplectic.2.1,
      actualFixedComponent_pullback_nondegenerate ψ w hψ p⟩ }
#print axioms actualFixedComponent_pullback_nondegenerate
#print axioms actualFixedComponentSymplecticForm
end CannasHarness.Smooth.Ch27FixedAtlas
