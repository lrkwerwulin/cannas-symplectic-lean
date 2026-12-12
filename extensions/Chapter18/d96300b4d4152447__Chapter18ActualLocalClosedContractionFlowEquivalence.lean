import CannasHarness.Chapter18ActualSymplecticLocalFlowCharacterization
import Mathlib.Analysis.Calculus.MeanValue

/-! Cannas §18.1 p114:b012: closed iₓω iff the genuine local time
maps preserve ω. This also proves the non-Hamiltonian direction.
It assumes smooth flow germs, not global completeness or Cartan. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18ActualFlowPreservation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Z" => (ℝ×E)
local notation "IE" => 𝓘(ℝ,E)
local notation "IZ" => 𝓘(ℝ,Z)
local notation "xslot" => (fun u : E => ((0,u):Z))

theorem actual_closed_contraction_cylinder_clock_closed
    (w : SymplecticForm E M) {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M}
    {T : Set ℝ} {V : Set M} (h : ActualOriginalLocalFlowOn X Φ T V)
    (haS : Form.IsSmooth (actualOriginalLeftContraction w X))
    (haC : Form.IsClosed (actualOriginalLeftContraction w X))
    (p : M) (t : ℝ) (y : E) (ht : t∈T)
    (hy : y∈actualLocalFlowSpatialChartSet (E:=E) p V) :
    extDeriv (cylinderClockForm (actualFlowChartCylinderForm w Φ p) t) y=0 := by
  let W := actualLocalFlowSpatialChartSet (E:=E) p V
  let j : E→Z := fun z => (t,z)
  let g : E→M := fun z => Φ (t,(chartAt E p).symm z)
  let C := cylinderClockForm (actualFlowChartCylinderForm w Φ p) t
  let a := actualOriginalLeftContraction w X
  have hW := actual_local_flow_spatial_chart_open (E:=E) p V h.space_open
  have hJ : ContMDiff IE IZ ∞ j := (contDiff_const.prodMk contDiff_id).contMDiff
  have hG : ContMDiffOn IE IE ∞ g W :=
    (actual_local_flow_chart_smoothOn h p).comp hJ.contMDiffOn (fun _ hz => ⟨ht,hz⟩)
  have hN := Ch16LocalExteriorCalculus.exteriorDerivative_pullback_onOpen
    (E:=E) (F:=E) g hW hG a haS y hy
  rw [Ch16LocalExteriorCalculus.exteriorDerivative_model,actual_native_closed_form_exterior_zero a haC] at hN
  have hEq : C =ᶠ[𝓝 y] Form.pullback (E:=E) g a := by
    filter_upwards [hW.mem_nhds hy] with z hz
    exact actual_local_flow_cylinder_clock_form w h p t z ⟨ht,hz⟩
  rw [hEq.extDeriv_eq]
  exact hN

omit [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
theorem actual_local_flow_zero_pullback_at_point
    {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M} {T : Set ℝ} {V : Set M}
    (h : ActualOriginalLocalFlowOn X Φ T V) {k : ℕ} (a : Form E M k)
    (x : M) (hx : x∈V) : Form.pullback (fun z : M => Φ (0,z)) a x=a x := by
  let τ : M→M := fun z => Φ (0,z)
  have he : τ =ᶠ[𝓝 x] (id : M→M) := by
    filter_upwards [h.space_open.mem_nhds hx] with z hz
    exact h.zero_point z hz
  change (a (τ x)).compContinuousLinearMap (mfderiv IE IE τ x)=a x
  rw [he.mfderiv_eq (I:=IE) (I':=IE),he.self_of_nhds,mfderiv_id]
  rfl

omit [FiniteDimensional ℝ E] in
theorem actual_center_chart_inverse_derivatives (x : M) :
    (mfderiv IE IE (chartAt E x).symm ((chartAt E x) x) : E→L[ℝ]E).comp
      (mfderiv IE IE (chartAt E x) x) = ContinuousLinearMap.id ℝ E := by
  let c := chartAt E x
  let y := c x
  have hy : y∈c.target := mem_chart_target E x
  let B : E→L[ℝ]E := mfderiv IE IE c.symm y
  let D : E→L[ℝ]E := mfderiv IE IE c x
  have hc := mdifferentiable_chart (I:=IE) x
  have he : c.symm ∘ c =ᶠ[𝓝 x] (id : M→M) := by
    filter_upwards [c.open_source.mem_nhds (mem_chart_source E x)] with z hz
    exact c.left_inv hz
  have hBD : B.comp D=ContinuousLinearMap.id ℝ E := by
    have hchain : mfderiv IE IE (c.symm ∘ c) x=B.comp D :=
      mfderiv_comp x (hc.mdifferentiableAt_symm hy) (hc.mdifferentiableAt (mem_chart_source E x))
    rw [←hchain,he.mfderiv_eq (I:=IE) (I':=IE),mfderiv_id]
    rfl
  exact hBD

/-- Relative to an arbitrary genuine smooth family on a connected
open time neighborhood, closed contraction implies preservation. -/
theorem actual_closed_contraction_preserves_original_local_flow
    (w : SymplecticForm E M) {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M}
    {T : Set ℝ} {V : Set M} (h : ActualOriginalLocalFlowOn X Φ T V) (hT : IsPreconnected T)
    (haS : Form.IsSmooth (actualOriginalLeftContraction w X))
    (haC : Form.IsClosed (actualOriginalLeftContraction w X)) :
    ActualOriginalLocalFlowPreserves w Φ T V := by
  intro t ht x hx
  let c := chartAt E x
  let y := c x
  have hy : y∈c.target := mem_chart_target E x
  have hyx : c.symm y=x := c.left_inv (mem_chart_source E x)
  have hyV : y∈actualLocalFlowSpatialChartSet (E:=E) x V := ⟨hy,(show c.symm y∈V from hyx ▸ hx)⟩
  let A := actualFlowChartCylinderForm w Φ x
  let B : E→L[ℝ]E := mfderiv IE IE c.symm y
  let D : E→L[ℝ]E := mfderiv IE IE c x
  have hBD : B.comp D=ContinuousLinearMap.id ℝ E := actual_center_chart_inverse_derivatives x
  apply ContinuousAlternatingMap.ext
  intro vv
  let u := D (vv 0)
  let v := D (vv 1)
  have hv : ![B u,B v]=vv := by
    funext i
    fin_cases i
    · exact DFunLike.congr_fun hBD (vv 0)
    · exact DFunLike.congr_fun hBD (vv 1)
  let g : ℝ→ℝ := fun r => A (r,y) ![xslot u,xslot v]
  have hD (r : ℝ) (hr : r∈T) : HasDerivAt g 0 r := by
    have hA := actual_local_flow_chart_form_smooth_closed w h x (r,y) ⟨hr,hyV⟩
    have hC := actual_closed_contraction_cylinder_clock_closed w h haS haC x r y hr hyV
    have hM := actual_closed_cylinder_temporal_derivative_eq_spatial_exterior A r y u v
      (hA.1.differentiableAt (by simp)) hA.2
    rw [hC] at hM
    exact hM
  have hConst : g t=g 0 := h.time_open.is_const_of_deriv_eq_zero hT
    (fun r hr => (hD r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hD r hr).deriv) ht h.zero_mem
  have hRead (r : ℝ) (hr : r∈T) :
      g r=Form.pullback (fun z : M => Φ (r,z)) w.form x vv := by
    have hR := actual_local_flow_cylinder_horizontal_form w h x r y ⟨hr,hyV⟩ u v
    change g r=Form.pullback (fun z : M => Φ (r,z)) w.form (c.symm y)
      (B ∘ (![u,v] : Fin 2→E)) at hR
    have hV : B ∘ (![u,v] : Fin 2→E) = ![B u,B v] := by
      funext i
      fin_cases i <;> rfl
    rwa [hyx,hV,hv] at hR
  exact (hRead t ht).symm.trans
    (hConst.trans ((hRead 0 h.zero_mem).trans
      (DFunLike.congr_fun (actual_local_flow_zero_pullback_at_point h w.form x hx) vv)))

/-- The exact local equivalence uses only a genuine local flow cover;
no complete flow, Hamiltonian primitive, or supplied Lie identity. -/
theorem actual_original_local_flow_preserves_iff_closed_contraction
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x)
    (hLocal : ActualOriginalLocalFlowCover X) :
    (∀ (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M),
      ActualOriginalLocalFlowOn X Φ T V → IsPreconnected T →
        ActualOriginalLocalFlowPreserves w Φ T V) ↔
      Form.IsClosed (actualOriginalLeftContraction w X) := by
  constructor
  · intro hP
    apply actual_preserving_local_flow_cover_contraction_closed w X
    intro x
    obtain ⟨Φ,T,V,hx,hF⟩ := hLocal x
    obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hF.time_open 0 hF.zero_mem
    let U := Metric.ball (0:ℝ) ε
    have hF' : ActualOriginalLocalFlowOn X Φ U V :=
      ⟨Metric.isOpen_ball,hF.space_open,Metric.mem_ball_self hε,
        hF.smooth.mono (Set.prod_mono hsub (subset_rfl : V⊆V)),hF.zero_point,
        fun t ht z hz => hF.ode t (hsub ht) z hz⟩
    exact ⟨Φ,U,V,hx,hF',hP Φ U V hF' (convex_ball (0:ℝ) ε).isPreconnected⟩
  · intro hC Φ T V hF hT
    exact actual_closed_contraction_preserves_original_local_flow w hF hT
      (actual_local_flow_cover_contraction_smooth w X hLocal) hC

#print axioms actual_closed_contraction_cylinder_clock_closed
#print axioms actual_local_flow_zero_pullback_at_point
#print axioms actual_center_chart_inverse_derivatives
#print axioms actual_closed_contraction_preserves_original_local_flow
#print axioms actual_original_local_flow_preserves_iff_closed_contraction
end CannasHarness.Smooth.Ch18ActualFlowPreservation
