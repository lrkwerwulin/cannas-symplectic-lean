import CannasHarness.Chapter29SmoothAmbientSubmersionChart

/-! Exact local zero-fiber charts with the inherited subtype topology.
No global ChartedSpace/IsManifold instance is installed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Topology ContDiff
namespace CannasHarness.Chapter29ActualZeroFiberSliceChart
open CannasHarness.Chapter29SmoothAmbientSubmersionChart
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E→F} {L : E→L[ℝ]F} {a : E} (C : SmoothAmbientSubmersionChart f L a)

/-- A true open subset of the original zero fiber, with its inherited
subtype topology, not a replacement or a quotient topology. -/
def zeroFiberChartSource : TopologicalSpace.Opens {x : E // f x=0} :=
  ⟨Subtype.val ⁻¹' C.coordinates.source,C.coordinates.open_source.preimage continuous_subtype_val⟩

/-- Open transverse coordinates for the literal zero fiber. -/
def zeroFiberChartTarget : TopologicalSpace.Opens L.ker :=
  ⟨(fun y : L.ker ↦ (0,y)) ⁻¹' C.coordinates.target,
    C.coordinates.open_target.preimage (continuous_const.prodMk continuous_id)⟩

/-- The ambient parametrization on this genuinely open kernel domain. -/
def zeroFiberParam (y : L.ker) : E := C.coordinates.symm (0,y)

theorem zeroFiberParam_level {y : L.ker} (hy : y∈zeroFiberChartTarget C) :
    f (zeroFiberParam C y)=0 := by
  have h := congrArg Prod.fst (C.coordinates.right_inv hy)
  simpa only [C.coordinates_value,zeroFiberParam] using h

theorem zeroFiberParam_source {y : L.ker} (hy : y∈zeroFiberChartTarget C) :
    zeroFiberParam C y∈C.coordinates.source := C.coordinates.map_target hy

theorem zeroFiberParam_coordinates {y : L.ker} (hy : y∈zeroFiberChartTarget C) :
    C.coordinates (zeroFiberParam C y)=(0,y) := C.coordinates.right_inv hy

theorem zeroFiber_source_target (x : {x : E // f x=0})
    (hx : x∈zeroFiberChartSource C) :
    (C.coordinates x.val).2∈zeroFiberChartTarget C := by
  have h := C.coordinates.map_source hx
  have hf : (C.coordinates x.val).1=0 := by rw [C.coordinates_value];exact x.property
  change (0,(C.coordinates x.val).2)∈C.coordinates.target
  simpa only [← hf,Prod.mk.eta] using h

/-- The actual original zero fiber is locally homeomorphic to the
native derivative kernel, on genuine open subsets in both spaces. -/
def zeroFiberLocalHomeomorph : zeroFiberChartSource C ≃ₜ zeroFiberChartTarget C where
  toFun x := ⟨(C.coordinates x.val.val).2,zeroFiber_source_target C x.val x.property⟩
  invFun y := ⟨⟨zeroFiberParam C y.val,zeroFiberParam_level C y.property⟩,
    zeroFiberParam_source C y.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change C.coordinates.symm (0,(C.coordinates x.val.val).2)=x.val.val
    have hf : (C.coordinates x.val.val).1=0 := by rw [C.coordinates_value];exact x.val.property
    have hp : (0,(C.coordinates x.val.val).2)=C.coordinates x.val.val := Prod.ext hf.symm rfl
    exact (congrArg C.coordinates.symm hp).trans (C.coordinates.left_inv x.property)
  right_inv y := by
    apply Subtype.ext
    exact congrArg Prod.snd (zeroFiberParam_coordinates C y.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (C.coordinates.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun x↦x.property)).snd
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact C.coordinates.symm.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) (fun y↦y.property)

/-- Native C∞ ambient immersion candidate on the whole actual open
coordinate domain; no smoothness of a preinstalled level manifold is
used or assumed. -/
theorem zeroFiberParam_smooth :
    ContDiffOn ℝ ∞ (zeroFiberParam C) (zeroFiberChartTarget C) := by
  exact C.inverse_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h↦h)

/-- The forward coordinate is the restriction of an actual global
continuous linear projection after translation. -/
theorem zeroFiber_forward_ambient_smooth :
    ContDiff ℝ ∞ (fun x : E ↦ (C.coordinates x).2) := C.forward_smooth.snd

theorem zeroFiber_chart_center_mem (ha : f a=0) :
    (⟨a,ha⟩ : {x : E // f x=0})∈zeroFiberChartSource C := C.center_mem

theorem zeroFiber_target_zero_mem (ha : f a=0) :
    (0 : L.ker)∈zeroFiberChartTarget C := by
  have h := C.coordinates.map_source C.center_mem
  rw [C.center_value,ha] at h
  exact h

theorem zeroFiberParam_zero (ha : f a=0) : zeroFiberParam C 0=a := by
  change C.coordinates.symm (0,0)=a
  rw [← ha,← C.center_value]
  exact C.coordinates.left_inv C.center_mem

/-- The true native slice derivative at its center is the inclusion
of the actual derivative kernel, hence is injective. -/
theorem zeroFiberParam_center_jet (ha : f a=0) :
    HasStrictFDerivAt (zeroFiberParam C) L.ker.subtypeL 0 := by
  have hp : (fun v : L.ker ↦ C.coordinates.symm (f a,v))=zeroFiberParam C := by
    funext v
    change C.coordinates.symm (f a,v)=C.coordinates.symm (0,v)
    rw [ha]
  rw [← hp]
  exact C.slice_jet

/-- Every point of the actual open parameter domain has injective
native derivative: the forward coordinate is a smooth local left
inverse, not merely a set-level or center-only inverse. -/
theorem zeroFiberParam_injective_derivative {y : L.ker}
    (hy : y∈zeroFiberChartTarget C) :
    Function.Injective (fderiv ℝ (zeroFiberParam C) y) := by
  have hParam : DifferentiableAt ℝ (zeroFiberParam C) y :=
    ((zeroFiberParam_smooth C).contDiffAt ((zeroFiberChartTarget C).isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hFwd : DifferentiableAt ℝ (fun x : E ↦ (C.coordinates x).2) (zeroFiberParam C y) :=
    (zeroFiber_forward_ambient_smooth C).differentiable (by simp) |>.differentiableAt
  have hcomp := hFwd.hasFDerivAt.comp y hParam.hasFDerivAt
  have heq : (fun v : L.ker ↦ (C.coordinates (zeroFiberParam C v)).2)=ᶠ[𝓝 y] id := by
    filter_upwards [(zeroFiberChartTarget C).isOpen.mem_nhds hy] with v hv
    exact congrArg Prod.snd (zeroFiberParam_coordinates C hv)
  have hJet : (fderiv ℝ (fun x : E ↦ (C.coordinates x).2) (zeroFiberParam C y)).comp
      (fderiv ℝ (zeroFiberParam C) y)=ContinuousLinearMap.id ℝ L.ker := by
    exact (hcomp.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id y)
  intro u v huv
  have h := congrArg (fderiv ℝ (fun x : E ↦ (C.coordinates x).2) (zeroFiberParam C y)) huv
  have hu := congrArg (fun T : L.ker→L[ℝ]L.ker ↦ T u) hJet
  have hv := congrArg (fun T : L.ker→L[ℝ]L.ker ↦ T v) hJet
  exact hu.symm.trans (h.trans hv)

theorem zeroFiberParam_center_injective_derivative (ha : f a=0) :
    Function.Injective (fderiv ℝ (zeroFiberParam C) 0) := by
  rw [(zeroFiberParam_center_jet C ha).hasFDerivAt.fderiv]
  exact Subtype.val_injective

/-- Both directions: every nearby ORIGINAL zero point is represented,
and every admissible kernel parameter is an ORIGINAL zero point. -/
theorem zeroFiber_exact_slice {x : E} (hx : x∈C.coordinates.source) :
    f x=0 ↔ ∃y∈zeroFiberChartTarget C,zeroFiberParam C y=x := by
  constructor
  · intro hfx
    refine ⟨(C.coordinates x).2,zeroFiber_source_target C ⟨x,hfx⟩ hx,?_⟩
    have hf : (C.coordinates x).1=0 := by rw [C.coordinates_value];exact hfx
    change C.coordinates.symm (0,(C.coordinates x).2)=x
    rw [← hf,Prod.mk.eta]
    exact C.coordinates.left_inv hx
  · rintro ⟨y,hy,rfl⟩
    exact zeroFiberParam_level C hy

end CannasHarness.Chapter29ActualZeroFiberSliceChart
