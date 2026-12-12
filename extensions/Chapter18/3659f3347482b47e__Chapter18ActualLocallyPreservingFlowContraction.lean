import CannasHarness.Chapter18ActualNativeFlowCartanMixedClock
import CannasHarness.Chapter18ActualHamiltonianFlowCylinder

/-! A genuine local flow, without a completeness assumption. The
chart cylinder is formed on the actual inverse image of the initial
open set. This file derives both actual derivative slots and their
native form readouts from the smooth flow and its own ODE. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18ActualFlowPreservation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Z" => (ℝ×E)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => 𝓘(ℝ,Z)
local notation "IP" => ModelWithCorners.prod IR IE
local notation "clock" => ((1,0):Z)
local notation "xslot" => (fun u : E => ((0,u):Z))

/-- All real properties of the flow hold on this open product only.
Values of the total Lean function elsewhere are never used. -/
structure ActualOriginalLocalFlowOn
    (X : (x : M)→TangentSpace IE x) (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M) : Prop where
  time_open : IsOpen T
  space_open : IsOpen V
  zero_mem : 0∈T
  smooth : ContMDiffOn IP IE ∞ Φ (T×ˢV)
  zero_point : ∀ x∈V, Φ (0,x)=x
  ode : ∀ t∈T, ∀ x∈V, HasMFDerivAt IR IE (fun r : ℝ => Φ (r,x)) t
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (X (Φ (t,x))))

variable [FiniteDimensional ℝ E]

def actualOriginalLeftContraction (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x) :
    Form E M 1 := fun x =>
  (show E [⋀^Fin 2]→L[ℝ]ℝ from w.form x).curryLeft (show E from X x)

theorem actualOriginalLeftContraction_eval
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x)
    (p : M) (u : TangentSpace IE p) :
    actualOriginalLeftContraction w X p ![u]=w.form p ![X p,u] := rfl

def ActualOriginalLocalFlowPreserves (w : SymplecticForm E M)
    (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M) : Prop :=
  ∀ t∈T, ∀ x∈V, Form.pullback (fun y : M => Φ (t,y)) w.form x=w.form x

omit [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
def actualLocalFlowSpatialChartSet (p : M) (V : Set M) : Set E :=
  (chartAt E p).target ∩ (chartAt E p).symm ⁻¹' V

omit [FiniteDimensional ℝ E] [IsManifold IE ∞ M] [NormedSpace ℝ E] in
theorem actual_local_flow_spatial_chart_open (p : M) (V : Set M) (hV : IsOpen V) :
    IsOpen (actualLocalFlowSpatialChartSet (E:=E) p V) :=
  (chartAt E p).isOpen_inter_preimage_symm hV

omit [FiniteDimensional ℝ E] in
theorem actual_local_flow_chart_smoothOn
    {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M} {T : Set ℝ} {V : Set M}
    (h : ActualOriginalLocalFlowOn X Φ T V) (p : M) :
    ContMDiffOn IZ IE ∞ (actualFlowChartCylinder (E:=E) Φ p)
      (T×ˢactualLocalFlowSpatialChartSet (E:=E) p V) := by
  let c := chartAt E p
  let ZT := T×ˢactualLocalFlowSpatialChartSet (E:=E) p V
  have h1 : ContMDiff IZ IR ∞ (Prod.fst : Z→ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contMDiff
  have h2 : ContMDiff IZ IE ∞ (Prod.snd : Z→E) :=
    (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contMDiff
  have h3 : ContMDiffOn IZ IE ∞ (c.symm ∘ Prod.snd) ZT :=
    (contMDiffOn_chart_symm (I:=IE) (x:=p)).comp h2.contMDiffOn (fun _ hy => hy.2.1)
  exact h.smooth.comp (h1.contMDiffOn.prodMk h3) (fun _ hq => ⟨hq.1,hq.2.2⟩)

omit [FiniteDimensional ℝ E] [IsManifold IE ∞ M] in
theorem actual_native_closed_form_exterior_zero {k : ℕ} (a : Form E M k) (ha : Form.IsClosed a) :
    Form.exteriorDerivative a=0 := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  change extDerivWithin (Form.inChart a x) (chartAt E x).target ((chartAt E x) x)
    (mfderiv IE IE (chartAt E x) x ∘ v)=0
  rw [ha x ((chartAt E x) x) (mem_chart_target E x)]
  rfl

theorem actual_local_flow_chart_form_smooth_closed
    (w : SymplecticForm E M) {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M}
    {T : Set ℝ} {V : Set M} (h : ActualOriginalLocalFlowOn X Φ T V)
    (p : M) (q : Z) (hq : q∈T×ˢactualLocalFlowSpatialChartSet (E:=E) p V) :
    ContDiffAt ℝ ∞ (actualFlowChartCylinderForm w Φ p) q ∧
      extDeriv (actualFlowChartCylinderForm w Φ p) q=0 := by
  have hU := h.time_open.prod (actual_local_flow_spatial_chart_open (E:=E) p V h.space_open)
  have hF := actual_local_flow_chart_smoothOn h p
  refine ⟨Ch27ActualPullback.actual_local_pullback_contDiffAt w.form w.isSymplectic.1 _ hU hF q hq,?_⟩
  have hN := Ch16LocalExteriorCalculus.exteriorDerivative_pullback_onOpen
    (E:=Z) (F:=E) (actualFlowChartCylinder (E:=E) Φ p) hU hF w.form w.isSymplectic.1 q hq
  rw [Ch16LocalExteriorCalculus.exteriorDerivative_model,
    actual_native_closed_form_exterior_zero w.form w.isSymplectic.2.1] at hN
  exact hN

omit [FiniteDimensional ℝ E] in
theorem actual_local_flow_chart_clock_jet
    {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M} {T : Set ℝ} {V : Set M}
    (h : ActualOriginalLocalFlowOn X Φ T V) (p : M) (t : ℝ) (y : E)
    (hq : (t,y)∈T×ˢactualLocalFlowSpatialChartSet (E:=E) p V) :
    mfderiv IZ IE (actualFlowChartCylinder (E:=E) Φ p) (t,y) clock =
      X (actualFlowChartCylinder (E:=E) Φ p (t,y)) := by
  let c := chartAt E p
  let f : Z→M := actualFlowChartCylinder (E:=E) Φ p
  let j : ℝ→Z := fun r => (r,y)
  have hU := h.time_open.prod (actual_local_flow_spatial_chart_open (E:=E) p V h.space_open)
  have hF := (actual_local_flow_chart_smoothOn h p).contMDiffAt (hU.mem_nhds hq)
  have hJ : HasFDerivAt j (ContinuousLinearMap.inl ℝ ℝ E) t := hasFDerivAt_prodMk_left t y
  have hd := mfderiv_comp (f:=j) (g:=f) t (hF.mdifferentiableAt (by simp))
    hJ.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hJ.fderiv] at hd
  have he : (mfderiv IZ IE f (t,y) : Z→L[ℝ]E).comp (ContinuousLinearMap.inl ℝ ℝ E) =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (show E from X (f (t,y))) :=
    hd.symm.trans (h.ode t hq.1 (c.symm y) hq.2.2).mfderiv
  have hh := DFunLike.congr_fun he (1:ℝ)
  change (mfderiv IZ IE f (t,y) : Z→L[ℝ]E) (1,0) =
    (1:ℝ) • (show E from X (f (t,y))) at hh
  exact hh.trans (one_smul ℝ (show E from X (f (t,y))))

omit [FiniteDimensional ℝ E] in
theorem actual_local_flow_chart_horizontal_jet
    {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M} {T : Set ℝ} {V : Set M}
    (h : ActualOriginalLocalFlowOn X Φ T V) (p : M) (t : ℝ) (y : E)
    (hq : (t,y)∈T×ˢactualLocalFlowSpatialChartSet (E:=E) p V) (u : E) :
    mfderiv IZ IE (actualFlowChartCylinder (E:=E) Φ p) (t,y) (xslot u) =
      mfderiv IE IE (fun z : E => Φ (t,(chartAt E p).symm z)) y u := by
  let f : Z→M := actualFlowChartCylinder (E:=E) Φ p
  let j : E→Z := fun z => (t,z)
  have hU := h.time_open.prod (actual_local_flow_spatial_chart_open (E:=E) p V h.space_open)
  have hF := (actual_local_flow_chart_smoothOn h p).contMDiffAt (hU.mem_nhds hq)
  have hJ : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ E) y := hasFDerivAt_prodMk_right t y
  have hd := mfderiv_comp (f:=j) (g:=f) y (hF.mdifferentiableAt (by simp))
    hJ.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,hJ.fderiv] at hd
  exact DFunLike.congr_fun hd.symm u

omit [FiniteDimensional ℝ E] in
theorem actual_local_flow_chart_slice_pullback
    {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M} {T : Set ℝ} {V : Set M}
    (h : ActualOriginalLocalFlowOn X Φ T V) {k : ℕ} (a : Form E M k)
    (p : M) (t : ℝ) (y : E) (hq : (t,y)∈T×ˢactualLocalFlowSpatialChartSet (E:=E) p V) :
    Form.pullback (E:=E) (fun z : E => Φ (t,(chartAt E p).symm z)) a y =
      Form.inChart (Form.pullback (fun x : M => Φ (t,x)) a) p y := by
  let c := chartAt E p
  let τ : M→M := fun x => Φ (t,x)
  have hc : ContMDiffAt IE IE ∞ c.symm y :=
    (contMDiffOn_chart_symm (I:=IE) (x:=p)).contMDiffAt (c.open_target.mem_nhds hq.2.1)
  have hτs : ContMDiffOn IE IE ∞ τ V :=
    h.smooth.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hz => ⟨hq.1,hz⟩)
  have hτ : ContMDiffAt IE IE ∞ τ (c.symm y) := hτs.contMDiffAt (h.space_open.mem_nhds hq.2.2)
  have hcτ := mfderiv_comp (f:=c.symm) (g:=τ) y
    (hτ.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  change (a (τ (c.symm y))).compContinuousLinearMap (mfderiv IE IE (τ ∘ c.symm) y) = _
  rw [hcτ]
  rfl

theorem actual_local_flow_cylinder_horizontal_form
    (w : SymplecticForm E M) {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M}
    {T : Set ℝ} {V : Set M} (h : ActualOriginalLocalFlowOn X Φ T V)
    (p : M) (t : ℝ) (y : E) (hq : (t,y)∈T×ˢactualLocalFlowSpatialChartSet (E:=E) p V)
    (u v : E) :
    actualFlowChartCylinderForm w Φ p (t,y) ![xslot u,xslot v] =
      Form.inChart (Form.pullback (fun x : M => Φ (t,x)) w.form) p y ![u,v] := by
  rw [←actual_local_flow_chart_slice_pullback h w.form p t y hq]
  let f : Z→M := actualFlowChartCylinder (E:=E) Φ p
  let g : E→M := fun z => Φ (t,(chartAt E p).symm z)
  let D : Z→L[ℝ]E := mfderiv IZ IE f (t,y)
  let B : E→L[ℝ]E := mfderiv IE IE g y
  change w.form (f (t,y)) (D ∘ (![xslot u,xslot v] : Fin 2→Z)) =
    w.form (f (t,y)) (B ∘ (![u,v] : Fin 2→E))
  congr 1
  funext i
  fin_cases i
  · exact actual_local_flow_chart_horizontal_jet h p t y hq u
  · exact actual_local_flow_chart_horizontal_jet h p t y hq v

theorem actual_local_flow_cylinder_clock_form
    (w : SymplecticForm E M) {X : (x : M)→TangentSpace IE x} {Φ : ℝ×M→M}
    {T : Set ℝ} {V : Set M} (h : ActualOriginalLocalFlowOn X Φ T V)
    (p : M) (t : ℝ) (y : E) (hq : (t,y)∈T×ˢactualLocalFlowSpatialChartSet (E:=E) p V) :
    cylinderClockForm (actualFlowChartCylinderForm w Φ p) t y =
      Form.pullback (E:=E) (fun z : E => Φ (t,(chartAt E p).symm z)) (actualOriginalLeftContraction w X) y := by
  apply ContinuousAlternatingMap.ext
  intro vv
  have hv : vv=![vv 0] := by
    funext i
    fin_cases i
    rfl
  rw [hv,cylinderClockForm,spatialClockContraction_apply]
  let f : Z→M := actualFlowChartCylinder (E:=E) Φ p
  let g : E→M := fun z => Φ (t,(chartAt E p).symm z)
  let D : Z→L[ℝ]E := mfderiv IZ IE f (t,y)
  let B : E→L[ℝ]E := mfderiv IE IE g y
  let u : E := vv 0
  change w.form (f (t,y)) (D ∘ (![clock,xslot u] : Fin 2→Z)) =
    actualOriginalLeftContraction w X (g y) (B ∘ (![u] : Fin 1→E))
  have hD : D ∘ (![clock,xslot u] : Fin 2→Z) = ![D clock,D (xslot u)] := by
    funext i
    fin_cases i <;> rfl
  have hB : B ∘ (![u] : Fin 1→E) = ![B u] := by
    funext i
    fin_cases i
    rfl
  have hClock : D clock=X (f (t,y)) := actual_local_flow_chart_clock_jet h p t y hq
  have hSpatial : D (xslot u)=B u := actual_local_flow_chart_horizontal_jet h p t y hq u
  rw [hD,hB,hClock,hSpatial,actualOriginalLeftContraction_eval]
  rfl

#print axioms actualOriginalLeftContraction_eval
#print axioms actual_local_flow_chart_smoothOn
#print axioms actual_native_closed_form_exterior_zero
#print axioms actual_local_flow_chart_form_smooth_closed
#print axioms actual_local_flow_cylinder_horizontal_form
#print axioms actual_local_flow_cylinder_clock_form
end CannasHarness.Smooth.Ch18ActualFlowPreservation
