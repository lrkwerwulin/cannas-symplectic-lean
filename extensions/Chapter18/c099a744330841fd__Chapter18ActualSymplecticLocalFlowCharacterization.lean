import CannasHarness.Chapter18ActualLocallyPreservingFlowContraction

/-! Cannas §18.1 p114:b012, converse direction for a genuine local
symplectic flow. We recover smoothness and closedness of the actual
left contraction, without any Cartan/Lie evolution premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18ActualFlowPreservation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Z" => (ℝ×E)
local notation "IE" => 𝓘(ℝ,E)
local notation "xslot" => (fun u : E => ((0,u):Z))

/-- At the actual identity time, the cylinder clock form is exactly
the original chart representative of iₓω on an open spatial germ. -/
theorem actual_local_flow_zero_clock_eq_chart_contraction
    (w : SymplecticForm E M) {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M}
    {T : Set ℝ} {V : Set M} (h : ActualOriginalLocalFlowOn X Φ T V)
    (p : M) (y : E) (hy : y∈actualLocalFlowSpatialChartSet (E:=E) p V) :
    Form.inChart (actualOriginalLeftContraction w X) p =ᶠ[𝓝 y]
      cylinderClockForm (actualFlowChartCylinderForm w Φ p) 0 := by
  let c := chartAt E p
  let W := actualLocalFlowSpatialChartSet (E:=E) p V
  let g : E→M := fun z => Φ (0,c.symm z)
  let a := actualOriginalLeftContraction w X
  have hW := actual_local_flow_spatial_chart_open (E:=E) p V h.space_open
  filter_upwards [hW.mem_nhds hy] with z hz
  have hz' : z∈W := hz
  have hg : g =ᶠ[𝓝 z] (c.symm : E→M) := by
    filter_upwards [hW.mem_nhds hz'] with v hv
    exact h.zero_point (c.symm v) hv.2
  rw [actual_local_flow_cylinder_clock_form w h p 0 z ⟨h.zero_mem,hz'⟩]
  change (a (c.symm z)).compContinuousLinearMap (mfderiv IE IE c.symm z) =
    (a (g z)).compContinuousLinearMap (mfderiv IE IE g z)
  rw [hg.mfderiv_eq (I:=IE) (I':=IE),hg.self_of_nhds]

theorem actual_local_flow_native_contraction_contDiffAt
    (w : SymplecticForm E M) {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M}
    {T : Set ℝ} {V : Set M} (h : ActualOriginalLocalFlowOn X Φ T V)
    (p : M) (y : E) (hy : y∈actualLocalFlowSpatialChartSet (E:=E) p V) :
    ContDiffAt ℝ ∞ (Form.inChart (actualOriginalLeftContraction w X) p) y := by
  let A := actualFlowChartCylinderForm w Φ p
  let j : E→Z := fun z => (0,z)
  have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  have hA := (actual_local_flow_chart_form_smooth_closed w h p (0,y) ⟨h.zero_mem,hy⟩).1
  have hC : ContDiffAt ℝ ∞ (cylinderClockForm A 0) y :=
    (spatialClockContraction (E:=E)).contDiff.contDiffAt.comp y (hA.comp y hj.contDiffAt)
  exact hC.congr_of_eventuallyEq (actual_local_flow_zero_clock_eq_chart_contraction w h p y hy)

/-- Preservation for times in a neighborhood of zero forces closedness
at every chart point lying in the initial neighborhood. -/
theorem actual_preserving_local_flow_native_contraction_chart_closed
    (w : SymplecticForm E M) {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M}
    {T : Set ℝ} {V : Set M} (h : ActualOriginalLocalFlowOn X Φ T V)
    (hP : ActualOriginalLocalFlowPreserves w Φ T V)
    (p : M) (y : E) (hy : y∈actualLocalFlowSpatialChartSet (E:=E) p V) :
    extDerivWithin (Form.inChart (actualOriginalLeftContraction w X) p) (chartAt E p).target y=0 := by
  let c := chartAt E p
  let A := actualFlowChartCylinderForm w Φ p
  let C := cylinderClockForm A 0
  have hA := actual_local_flow_chart_form_smooth_closed w h p (0,y) ⟨h.zero_mem,hy⟩
  have hDC : extDeriv C y=0 := by
    apply ContinuousAlternatingMap.ext
    intro vv
    let u := vv 0
    let v := vv 1
    have hV : ![u,v]=vv := by
      funext i
      fin_cases i <;> rfl
    let F : ℝ→ℝ := fun r => A (r,y) ![xslot u,xslot v]
    let a : ℝ := Form.inChart w.form p y ![u,v]
    have hF : F =ᶠ[𝓝 (0:ℝ)] (fun _ => a) := by
      filter_upwards [h.time_open.mem_nhds h.zero_mem] with r hr
      have hR := actual_local_flow_cylinder_horizontal_form w h p r y ⟨hr,hy⟩ u v
      have hR' : Form.inChart (Form.pullback (fun x : M => Φ (r,x)) w.form) p y ![u,v]=a := by
        change (Form.pullback (fun x : M => Φ (r,x)) w.form (c.symm y))
          (mfderiv IE IE c.symm y ∘ (![u,v] : Fin 2→E)) =
          w.form (c.symm y) (mfderiv IE IE c.symm y ∘ (![u,v] : Fin 2→E))
        rw [hP r hr (c.symm y) hy.2]
      exact hR.trans hR'
    have hZero : HasDerivAt F 0 0 := (hasDerivAt_const 0 a).congr_of_eventuallyEq hF
    have hT : HasDerivAt F (extDeriv C y ![u,v]) 0 :=
      actual_closed_cylinder_temporal_derivative_eq_spatial_exterior A 0 y u v
        (hA.1.differentiableAt (by simp)) hA.2
    have hEval := hT.deriv.symm.trans hZero.deriv
    rw [hV] at hEval
    exact hEval
  rw [(actual_local_flow_zero_clock_eq_chart_contraction w h p y hy).extDerivWithin_eq_nhds]
  change extDerivWithin C c.target y=0
  rw [extDerivWithin,fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy.1)]
  exact hDC

/-- A genuine smooth local-flow germ is assumed near each original
point, never global completeness. Values outside those neighborhoods
are unconstrained. -/
def ActualOriginalLocalFlowCover
    (X : (x : M)→TangentSpace IE x) : Prop :=
  ∀ x : M, ∃ (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M),
    x∈V ∧ ActualOriginalLocalFlowOn X Φ T V

theorem actual_local_flow_cover_contraction_smooth
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x)
    (hLocal : ActualOriginalLocalFlowCover X) :
    Form.IsSmooth (actualOriginalLeftContraction w X) := by
  intro p y hy
  obtain ⟨Φ,T,V,hx,h⟩ := hLocal ((chartAt E p).symm y)
  exact (actual_local_flow_native_contraction_contDiffAt w h p y ⟨hy,hx⟩).contDiffWithinAt

/-- Original unnumbered p114:b012 converse: local flow preservation
implies the actual native one-form iₓω is closed. -/
theorem actual_preserving_local_flow_cover_contraction_closed
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x)
    (hLocal : ∀ x : M, ∃ (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M),
      x∈V ∧ ActualOriginalLocalFlowOn X Φ T V ∧ ActualOriginalLocalFlowPreserves w Φ T V) :
    Form.IsClosed (actualOriginalLeftContraction w X) := by
  intro p y hy
  obtain ⟨Φ,T,V,hx,h,hP⟩ := hLocal ((chartAt E p).symm y)
  exact actual_preserving_local_flow_native_contraction_chart_closed w h hP p y ⟨hy,hx⟩

#print axioms actual_local_flow_zero_clock_eq_chart_contraction
#print axioms actual_local_flow_native_contraction_contDiffAt
#print axioms actual_preserving_local_flow_native_contraction_chart_closed
#print axioms actual_local_flow_cover_contraction_smooth
#print axioms actual_preserving_local_flow_cover_contraction_closed
end CannasHarness.Smooth.Ch18ActualFlowPreservation
