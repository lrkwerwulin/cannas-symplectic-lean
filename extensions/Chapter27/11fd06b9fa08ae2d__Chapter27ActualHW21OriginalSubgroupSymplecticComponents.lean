import CannasHarness.Chapter27ActualHW21OriginalSubgroupInclusion
import CannasHarness.Chapter27ActualHW21ArbitrarySubgroupSymplecticTangent
import CannasHarness.Chapter27NativeSmoothClosedPullback

/-!
# Original Homework 21 (2): the actual connected components are symplectic

Both the submanifold and the global form are constructed. The form
is the exact pullback of the literal original form by nested subtype
inclusion. The arbitrary original subgroup has no supplied Lie atlas.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 5600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HW21OriginalFixed
open Ch27HW21ArbitraryFixed Ch27NativePullback
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [CompleteSpace E] [T2Space M] [CompactSpace M]
local instance : ChartedSpace (CircleProductModel K) (K → Circle) := standardCircleProductChartedSpace K
variable (ψ : SmoothAction (CircleProductModel K) (K → Circle) E M) (G : Subgroup (K → Circle))

/-- The pullback has zero radical because the native inclusion
differential is injective and has image equal to the original
derivative-fixed subspace, whose original restriction is nondegenerate. -/
theorem hw21FixedComponent_pullback_nondegenerate (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) (p : HW21OriginalFix ψ G) :
    letI := hw21ComponentChartedSpace ψ G p
    Form.IsNondegenerate (Form.pullback (E := HW21FixedSpace ψ G p.val) (hw21ComponentInclusion ψ G p) w.form) := by
  letI := hw21ComponentChartedSpace ψ G p
  intro q u hu
  let L : HW21FixedSpace ψ G p.val →L[ℝ] E :=
    mfderiv 𝓘(ℝ,HW21FixedSpace ψ G p.val) 𝓘(ℝ,E) (hw21ComponentInclusion ψ G p) q
  have heq : LinearMap.range L.toLinearMap = HW21FixedSpace ψ G q.val.val :=
    hw21ComponentInclusion_mfderiv_range ψ G p q
  have hlu : L u ∈ HW21FixedSpace ψ G q.val.val := heq ▸ ⟨u,rfl⟩
  have hz : (⟨L u,hlu⟩ : HW21FixedSpace ψ G q.val.val) = 0 := by
    apply hw21OriginalSubgroupFixedTangent_nondegenerate ψ w hψ G q.val.val q.val.property
    intro v
    have hv : v.val ∈ LinearMap.range L.toLinearMap := heq.symm ▸ v.property
    obtain ⟨z,hz⟩ := hv
    have h := hu z
    have hform : Form.eval₂ (Form.pullback (E := HW21FixedSpace ψ G p.val)
        (hw21ComponentInclusion ψ G p) w.form) q u z =
        (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form q.val.val) ![L u,L z] := by
      apply congrArg (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form q.val.val)
      funext i
      fin_cases i <;> rfl
    have hh := hform.symm.trans h
    have hz' : L z = v.val := hz
    exact (congrArg (fun t : E =>
      (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form q.val.val) ![L u,t]) hz').symm.trans hh
  apply hw21ComponentInclusion_mfderiv_injective ψ G p q
  exact (congrArg (fun v : HW21FixedSpace ψ G q.val.val => v.val) hz).trans L.map_zero.symm

/-- A genuine global smooth, closed, nondegenerate form on each
actual fixed connected component, with its constructed native atlas.
Different components may have different dimensions. -/
def hw21OriginalFixedComponentSymplecticForm (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) (p : HW21OriginalFix ψ G) :
    letI := hw21ComponentChartedSpace ψ G p
    letI := hw21Component_isManifold ψ G p
    SymplecticForm (HW21FixedSpace ψ G p.val) (HW21FixedComponent ψ G p) := by
  letI := hw21ComponentChartedSpace ψ G p
  letI := hw21Component_isManifold ψ G p
  exact {
    form := Form.pullback (E := HW21FixedSpace ψ G p.val) (hw21ComponentInclusion ψ G p) w.form
    isSymplectic := ⟨native_pullback_smooth _ (hw21ComponentInclusion_contMDiff ψ G p) _ w.isSymplectic.1,
      native_pullback_closed _ (hw21ComponentInclusion_contMDiff ψ G p) _ w.isSymplectic.1 w.isSymplectic.2.1,
      hw21FixedComponent_pullback_nondegenerate ψ G w hψ p⟩ }

theorem hw21OriginalFixedComponent_form_eq_originalPullback (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) (p : HW21OriginalFix ψ G) :
    letI := hw21ComponentChartedSpace ψ G p
    letI := hw21Component_isManifold ψ G p
    (hw21OriginalFixedComponentSymplecticForm ψ G w hψ p).form =
      Form.pullback (E := HW21FixedSpace ψ G p.val) (hw21ComponentInclusion ψ G p) w.form := rfl

#print axioms hw21FixedComponent_pullback_nondegenerate
#print axioms hw21OriginalFixedComponentSymplecticForm
#print axioms hw21OriginalFixedComponent_form_eq_originalPullback
end CannasHarness.Smooth.Ch27HW21OriginalFixed
