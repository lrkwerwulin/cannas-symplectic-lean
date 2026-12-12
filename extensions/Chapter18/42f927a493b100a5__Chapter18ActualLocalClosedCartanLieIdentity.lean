import CannasHarness.Chapter18ActualLocalClosedContractionFlowEquivalence

/-! The literal bundled derivative at identity time of the actual two-form
pullback. Its equality to d(iₓω) is proved; the three original local
conditions (flow preserves, Lie vanishes, contraction closed) now agree. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18ActualFlowPreservation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Z" => (ℝ×E)
local notation "IE" => 𝓘(ℝ,E)
local notation "Two" => (E [⋀^Fin 2]→L[ℝ]ℝ)
local notation "TwoZ" => (Z [⋀^Fin 2]→L[ℝ]ℝ)
local notation "One" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "xslot" => (fun u : E => ((0,u):Z))

/-- The actual flow convention is differentiation of the full native
two-form pullback at time zero, with no Cartan identity in the definition. -/
def actualLocalFlowLieTwoForm (w : SymplecticForm E M) (Φ : ℝ×M→M) : Form E M 2 :=
  fun x => deriv (fun t : ℝ => (show Two from Form.pullback (fun z : M => Φ (t,z)) w.form x)) 0

theorem actual_native_local_closed_Cartan_derivative
    (w : SymplecticForm E M) {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M}
    {T : Set ℝ} {V : Set M} (h : ActualOriginalLocalFlowOn X Φ T V) (x : M) (hx : x∈V) :
    HasDerivAt (fun t : ℝ => (show Two from Form.pullback (fun z : M => Φ (t,z)) w.form x))
      (Form.exteriorDerivative (actualOriginalLeftContraction w X) x) 0 := by
  let c := chartAt E x
  let y := c x
  have hy : y∈c.target := mem_chart_target E x
  have hyx : c.symm y=x := c.left_inv (mem_chart_source E x)
  have hyV : y∈actualLocalFlowSpatialChartSet (E:=E) x V := ⟨hy,(show c.symm y∈V from hyx ▸ hx)⟩
  let A := actualFlowChartCylinderForm w Φ x
  let C := cylinderClockForm A 0
  let a := actualOriginalLeftContraction w X
  let B : E→L[ℝ]E := mfderiv IE IE c.symm y
  let D : E→L[ℝ]E := mfderiv IE IE c x
  let J : E→L[ℝ]Z := (ContinuousLinearMap.inr ℝ ℝ E).comp D
  let L : TwoZ→L[ℝ]Two := ContinuousAlternatingMap.compContinuousLinearMapCLM J
  let F : ℝ→Two := fun r => Form.pullback (fun z : M => Φ (r,z)) w.form x
  let G : ℝ→Two := fun r => L (A (r,y))
  have hBD : B.comp D=ContinuousLinearMap.id ℝ E := actual_center_chart_inverse_derivatives x
  have hA := actual_local_flow_chart_form_smooth_closed w h x (0,y) ⟨h.zero_mem,hyV⟩
  have hJ : HasFDerivAt (fun r : ℝ => (r,y)) (ContinuousLinearMap.inl ℝ ℝ E) 0 :=
    hasFDerivAt_prodMk_left 0 y
  have hG : DifferentiableAt ℝ G 0 :=
    L.differentiableAt.comp 0 ((hA.1.differentiableAt (by simp)).comp 0 hJ.differentiableAt)
  have gEval (r : ℝ) (vv : Fin 2→E) :
      G r vv=A (r,y) ![xslot (D (vv 0)),xslot (D (vv 1))] := by
    change A (r,y) (J ∘ vv)=_
    congr 1
    funext i
    fin_cases i <;> rfl
  have hEq : F =ᶠ[𝓝 (0:ℝ)] G := by
    filter_upwards [h.time_open.mem_nhds h.zero_mem] with r hr
    apply ContinuousAlternatingMap.ext
    intro vv
    rw [gEval]
    have hR := actual_local_flow_cylinder_horizontal_form w h x r y ⟨hr,hyV⟩ (D (vv 0)) (D (vv 1))
    change A (r,y) ![xslot (D (vv 0)),xslot (D (vv 1))] =
      Form.pullback (fun z : M => Φ (r,z)) w.form (c.symm y) (B ∘ (![D (vv 0),D (vv 1)] : Fin 2→E)) at hR
    have hv : B ∘ (![D (vv 0),D (vv 1)] : Fin 2→E)=vv := by
      funext i
      fin_cases i
      · exact DFunLike.congr_fun hBD (vv 0)
      · exact DFunLike.congr_fun hBD (vv 1)
    rw [hyx,hv] at hR
    exact hR.symm
  have hF := hG.congr_of_eventuallyEq hEq
  have hEqClock : extDerivWithin (Form.inChart a x) c.target y=extDeriv C y := by
    rw [(actual_local_flow_zero_clock_eq_chart_contraction w h x y hyV).extDerivWithin_eq_nhds]
    change extDerivWithin C c.target y=extDeriv C y
    rw [extDerivWithin,fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]
    rfl
  have hFormula : deriv F 0=Form.exteriorDerivative a x := by
    apply ContinuousAlternatingMap.ext
    intro vv
    let u := D (vv 0)
    let v := D (vv 1)
    have hArg : D ∘ vv = ![u,v] := by
      funext i
      fin_cases i <;> rfl
    have hEvalD : Form.exteriorDerivative a x vv=extDeriv C y ![u,v] := by
      change extDerivWithin (Form.inChart a x) c.target y (D ∘ vv)=_
      rw [hEqClock,hArg]
    have hE : (fun t => F t vv) =ᶠ[𝓝 (0:ℝ)] (fun t => A (t,y) ![xslot u,xslot v]) := by
      filter_upwards [hEq] with r hr
      exact (DFunLike.congr_fun hr vv).trans (gEval r vv)
    have hm := (actual_closed_cylinder_temporal_derivative_eq_spatial_exterior A 0 y u v
      (hA.1.differentiableAt (by simp)) hA.2).congr_of_eventuallyEq hE
    let e := ContinuousAlternatingMap.apply ℝ E ℝ vv
    have hd := e.hasFDerivAt.comp_hasDerivAt 0 hF.hasDerivAt
    change HasDerivAt (fun r => F r vv) (deriv F 0 vv) 0 at hd
    exact hd.deriv.symm.trans (hm.deriv.trans hEvalD.symm)
  have hd := hF.hasDerivAt
  rwa [hFormula] at hd

theorem actual_native_local_closed_Cartan_lie_at
    (w : SymplecticForm E M) {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M}
    {T : Set ℝ} {V : Set M} (h : ActualOriginalLocalFlowOn X Φ T V) (x : M) (hx : x∈V) :
    actualLocalFlowLieTwoForm w Φ x=Form.exteriorDerivative (actualOriginalLeftContraction w X) x :=
  (actual_native_local_closed_Cartan_derivative w h x hx).deriv

theorem actual_original_local_flow_lie_zero_iff_closed_contraction
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x) (hLocal : ActualOriginalLocalFlowCover X) :
    (∀ (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M), ActualOriginalLocalFlowOn X Φ T V →
      ∀ x∈V, actualLocalFlowLieTwoForm w Φ x=0) ↔
      Form.IsClosed (actualOriginalLeftContraction w X) := by
  let a := actualOriginalLeftContraction w X
  constructor
  · intro hL
    have hZero : Form.exteriorDerivative a=0 := by
      funext x
      obtain ⟨Φ,T,V,hx,hF⟩ := hLocal x
      exact (actual_native_local_closed_Cartan_lie_at w hF x hx).symm.trans (hL Φ T V hF x hx)
    have hS : Form.IsSmooth a := actual_local_flow_cover_contraction_smooth w X hLocal
    intro p y hy
    let c := chartAt E p
    have hN := Ch16LocalExteriorCalculus.exteriorDerivative_pullback_onOpen
      (E:=E) (F:=E) c.symm c.open_target (contMDiffOn_chart_symm (I:=IE) (x:=p)) a hS y hy
    rw [Ch16LocalExteriorCalculus.exteriorDerivative_model,hZero] at hN
    have hN' : extDeriv (Form.inChart a p) y=0 := hN
    change extDerivWithin (Form.inChart a p) c.target y=0
    rw [extDerivWithin,fderivWithin_of_mem_nhds (c.open_target.mem_nhds hy)]
    exact hN'
  · intro hC Φ T V hF x hx
    rw [actual_native_local_closed_Cartan_lie_at w hF x hx,actual_native_closed_form_exterior_zero a hC]
    rfl

#print axioms actual_native_local_closed_Cartan_derivative
#print axioms actual_native_local_closed_Cartan_lie_at
#print axioms actual_original_local_flow_lie_zero_iff_closed_contraction
end CannasHarness.Smooth.Ch18ActualFlowPreservation
