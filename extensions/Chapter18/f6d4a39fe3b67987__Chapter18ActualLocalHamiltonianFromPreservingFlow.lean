import CannasHarness.Chapter18ActualClosedOneFormNativePrimitive
import CannasHarness.Chapter18ActualSymplecticLocalFlowCharacterization

/-! A genuine local symplectic flow forces a real Hamiltonian
primitive near every point. The primitive is normalized at the
center, and on any open star-shaped coordinate domain the exact
original contraction equation holds. This file does not assert
any primitive on arbitrary non-star-shaped contractible opens. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18RadialPrimitive
open Ch18ActualFlowPreservation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The positive original sign: Hamiltonian means i_X ω = dH. -/
theorem actual_native_star_local_hamiltonian_from_closed_contraction
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x)
    (hS : Form.IsSmooth (actualOriginalLeftContraction w X))
    (hC : Form.IsClosed (actualOriginalLeftContraction w X))
    (p : M) (y0 : E) {U : Set E} (hU : IsOpen U) (hStar : StarConvex ℝ y0 U)
    (hSub : U⊆(chartAt E p).target) (hy0 : y0∈U) :
    let H := nativeClosedOneFormRadialPrimitive (actualOriginalLeftContraction w X) p y0
    ContMDiffOn IE IR ∞ H (actualStarRadialNativeChartPatch p U) ∧
      H ((chartAt E p).symm y0)=0 ∧
      ∀ x∈actualStarRadialNativeChartPatch p U, ∀ v : TangentSpace IE x,
        Form.eval₂ w.form x (X x) v=mfderiv IE IR H x v := by
  obtain ⟨h1,h2,h3⟩ := actual_closed_one_form_has_native_star_radial_primitive
    (actualOriginalLeftContraction w X) hS hC p y0 hU hStar hSub hy0
  refine ⟨h1,h2,fun x hx v => ?_⟩
  exact (actualOriginalLeftContraction_eval w X x v).symm.trans (h3 x hx v).symm

/-- Original §18.1 p114:b009, local-at-each-point part, with the
literal potential from its real radial homotopy on a chart ball. -/
theorem actual_native_radial_hamiltonian_chart_ball_at_point
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x)
    (hLocal : ∀ x : M, ∃ (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M),
      x∈V ∧ ActualOriginalLocalFlowOn X Φ T V ∧ ActualOriginalLocalFlowPreserves w Φ T V)
    (p : M) :
    ∃ r : ℝ, 0<r ∧
      Metric.ball ((chartAt E p) p) r⊆(chartAt E p).target ∧
      let U := actualStarRadialNativeChartPatch p (Metric.ball ((chartAt E p) p) r)
      let H := nativeClosedOneFormRadialPrimitive (actualOriginalLeftContraction w X) p ((chartAt E p) p)
      IsOpen U ∧ p∈U ∧ ContMDiffOn IE IR ∞ H U ∧ H p=0 ∧
      ∀ x∈U, ∀ v : TangentSpace IE x, Form.eval₂ w.form x (X x) v=mfderiv IE IR H x v := by
  let c := chartAt E p
  let y := c p
  have hY : y∈c.target := mem_chart_target E p
  obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp c.open_target y hY
  let W := Metric.ball y r
  have hy : y∈W := Metric.mem_ball_self hr
  have hStar : StarConvex ℝ y W := (convex_ball y r).starConvex hy
  have hCover : ActualOriginalLocalFlowCover X := by
    intro x
    obtain ⟨Φ,T,V,hx,hF,_⟩ := hLocal x
    exact ⟨Φ,T,V,hx,hF⟩
  have hS := actual_local_flow_cover_contraction_smooth w X hCover
  have hC := actual_preserving_local_flow_cover_contraction_closed w X hLocal
  obtain ⟨h1,h2,h3⟩ := actual_native_star_local_hamiltonian_from_closed_contraction
    w X hS hC p y Metric.isOpen_ball hStar hR hy
  have hp : p∈actualStarRadialNativeChartPatch p W := ⟨mem_chart_source E p,hy⟩
  have hP := c.left_inv (mem_chart_source E p)
  change nativeClosedOneFormRadialPrimitive (actualOriginalLeftContraction w X) p y (c.symm y)=0 at h2
  rw [hP] at h2
  exact ⟨r,hr,hR,actual_star_radial_native_chart_patch_open p W Metric.isOpen_ball,hp,h1,h2,h3⟩

theorem actual_native_preserving_flow_is_hamiltonian_near_each_point
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x)
    (hLocal : ∀ x : M, ∃ (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M),
      x∈V ∧ ActualOriginalLocalFlowOn X Φ T V ∧ ActualOriginalLocalFlowPreserves w Φ T V)
    (p : M) :
    ∃ (U : Set M) (H : M→ℝ), IsOpen U ∧ p∈U ∧ ContMDiffOn IE IR ∞ H U ∧ H p=0 ∧
      ∀ x∈U, ∀ v : TangentSpace IE x, Form.eval₂ w.form x (X x) v=mfderiv IE IR H x v := by
  obtain ⟨r,_,_,hO,hp,hS,h0,hD⟩ := actual_native_radial_hamiltonian_chart_ball_at_point w X hLocal p
  exact ⟨actualStarRadialNativeChartPatch p (Metric.ball ((chartAt E p) p) r),
    nativeClosedOneFormRadialPrimitive (actualOriginalLeftContraction w X) p ((chartAt E p) p),
    hO,hp,hS,h0,hD⟩

#print axioms actual_native_star_local_hamiltonian_from_closed_contraction
#print axioms actual_native_radial_hamiltonian_chart_ball_at_point
#print axioms actual_native_preserving_flow_is_hamiltonian_near_each_point
end CannasHarness.Smooth.Ch18RadialPrimitive
