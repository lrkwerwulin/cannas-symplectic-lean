import CannasHarness.Chapter30ActualFiniteOrbitTransverseComplement
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! An actual smooth slice of the original manifold is produced as
the inverse image of the invariant kernel in the proved finite
stabilizer chart. The native stabilizer action and the derivative
of its true embedding are constructed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000
noncomputable section
open Set Function Filter Topology TopologicalSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30FiniteStabilizerChart

variable {G D E M : Type*} [CommGroup G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

/-- Small universe-polymorphic stock derivative calibration for the
literal open subtype of a normed model. Not a new geometric lemma. -/
private theorem actual_transverse_open_model_inclusion {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Opens V) (x : U) :
    HasMFDerivAt 𝓘(ℝ,V) 𝓘(ℝ,V) (Subtype.val : U→V) x (ContinuousLinearMap.id ℝ V) := by
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  have hx : extChartAt 𝓘(ℝ,V) x x=x.val := rfl
  rw [hx,ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ]
  have h := Opens.chartAt_subtype_val_symm_eventuallyEq (H:=V) U (x:=x)
  have he : writtenInExtChartAt 𝓘(ℝ,V) 𝓘(ℝ,V) x (Subtype.val : U→V)=ᶠ[𝓝 x.val] id := by
    change (Subtype.val ∘ (chartAt V x).symm)=ᶠ[𝓝 x.val] id
    exact h.symm
  exact (hasFDerivAt_id x.val).congr_of_eventuallyEq he

private theorem actual_transverse_center_inverse_jet
    (C : PartialDiffeomorph IE IE M E ∞) {p : M} (hp : p∈C.source)
    (hD : HasMFDerivAt IE IE C p (ContinuousLinearMap.id ℝ E)) :
    HasMFDerivAt IE IE C.symm (C p) (ContinuousLinearMap.id ℝ E) := by
  let B : E→L[ℝ]E := mfderiv IE IE C.symm (C p)
  have hS : HasMFDerivAt IE IE C.symm (C p) B :=
    (C.symm.mdifferentiableAt (by simp) (C.map_source hp)).hasMFDerivAt
  have he : (id : M→M)=ᶠ[𝓝 p] (C.symm : E→M) ∘ (C : M→E) :=
    Filter.eventuallyEq_of_mem (C.open_source.mem_nhds hp) (fun _ hq=>(C.left_inv hq).symm)
  have h := (hS.comp p hD).congr_of_eventuallyEq he
  have hJ : ContinuousLinearMap.id ℝ E=B.comp (ContinuousLinearMap.id ℝ E) :=
    mfderiv_id.symm.trans h.mfderiv
  exact hS.congr_mfderiv ((ContinuousLinearMap.comp_id B).symm.trans hJ.symm)

structure ActualFiniteNativeTransverseData (p : M) where
  projection : E→L[ℝ]D
  left_inverse : projection.comp (actualNativeOrbitJet (G:=G) (D:=D) p)=ContinuousLinearMap.id ℝ D
  projection_invariant : ∀ a : MulAction.stabilizer G p,
    projection.comp (actualStabilizerNativeJet p a)=projection
  chart : PartialDiffeomorph IE IE M E ∞
  center_source : p∈chart.source
  center_value : chart p=0
  center_jet : HasMFDerivAt IE IE chart p (ContinuousLinearMap.id ℝ E)
  inverse_equivariant : ∀ (a : MulAction.stabilizer G p) v, v∈chart.target →
    actualStabilizerNativeJet p a v∈chart.target ∧
      chart.symm (actualStabilizerNativeJet p a v)=a.val • chart.symm v

/-- Construct the transverse data, with only the true original
action and injectivity of its native orbit derivative as input. -/
theorem exists_actual_finite_native_transverse_data
    [FiniteDimensional ℝ E] [IsManifold IE ∞ M]
    (p : M) [Fintype (MulAction.stabilizer G p)]
    (ha : ContMDiff ((ID).prod (IE)) IE ∞ (fun q : G×M=>q.1 • q.2))
    (hL : Injective (actualNativeOrbitJet (G:=G) (D:=D) (E:=E) p)) :
    Nonempty (ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=E) p) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨P,hPL,hPI⟩ := exists_actual_native_orbit_projection p ha hL
  have hS (a : MulAction.stabilizer G p) : ContMDiff IE IE ∞ (fun x : M=>a.val • x) :=
    ha.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨C,hC,h0,_,hCD,_,hCI⟩ := exists_actual_finite_stabilizer_native_chart p hS
  exact ⟨⟨P,hPL,hPI,C,hC,h0,hCD,hCI⟩⟩

namespace ActualFiniteNativeTransverseData
variable {p : M} (A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=E) p)

def normal : Submodule ℝ E := LinearMap.ker A.projection.toLinearMap
local notation "IK" => 𝓘(ℝ,A.normal)

/-- Open subtype in the actual kernel, with its inherited model. -/
def slice : Opens A.normal :=
  ⟨A.normal.subtypeL ⁻¹' A.chart.target,A.chart.open_target.preimage A.normal.subtypeL.continuous⟩

def origin : A.slice :=
  ⟨0,by
    change (0:E)∈A.chart.target
    rw [←A.center_value]
    exact A.chart.map_source A.center_source⟩

def inclusion (v : A.slice) : M := A.chart.symm ((v.val : A.normal):E)

theorem inclusion_origin : A.inclusion A.origin=p := by
  change A.chart.symm (0:E)=p
  rw [←A.center_value]
  exact A.chart.left_inv A.center_source

theorem inclusion_smooth : ContMDiff IK IE ∞ A.inclusion := by
  have h : ContMDiff IK IE ∞ (fun x : A.slice=>(x.val:E)) :=
    A.normal.subtypeL.contDiff.contMDiff.comp (contMDiff_subtype_val (U:=A.slice))
  exact A.chart.symm.contMDiffOn.comp_contMDiff h (fun x=>x.property)

theorem inclusion_has_native_derivative :
    HasMFDerivAt IK IE A.inclusion A.origin A.normal.subtypeL := by
  have hC := actual_transverse_center_inverse_jet A.chart A.center_source A.center_jet
  rw [A.center_value] at hC
  have hOpen := actual_transverse_open_model_inclusion A.slice A.origin
  have hJ : HasMFDerivAt IK IE (fun x : A.slice=>(x.val:E)) A.origin
      A.normal.subtypeL := by
    have h := A.normal.subtypeL.hasFDerivAt.hasMFDerivAt.comp A.origin hOpen
    simpa only [ContinuousLinearMap.comp_id] using! h
  have h := hC.comp A.origin hJ
  simpa only [ContinuousLinearMap.id_comp] using! h

def actionPoint (a : MulAction.stabilizer G p) (v : A.slice) : A.slice := by
  let y : E := actualStabilizerNativeJet p a (v.val:E)
  have hL : A.projection y=0 := (DFunLike.congr_fun (A.projection_invariant a) (v.val:E)).trans
    v.val.property
  exact ⟨⟨y,hL⟩,(A.inverse_equivariant a (v.val:E) v.property).1⟩

theorem actionPoint_coe (a : MulAction.stabilizer G p) (v : A.slice) :
    ((A.actionPoint a v).val:E)=actualStabilizerNativeJet p a (v.val:E) := rfl

@[reducible]
def nativeAction
    (hS : ∀ a : MulAction.stabilizer G p,ContMDiff IE IE ∞ (fun x : M=>a.val • x)) :
    MulAction (MulAction.stabilizer G p) A.slice where
  smul := A.actionPoint
  one_smul v := by
    apply Subtype.ext
    apply Subtype.ext
    change actualStabilizerNativeJet p (1:MulAction.stabilizer G p) (v.val:E)=(v.val:E)
    rw [actual_stabilizer_jet_one]
    rfl
  mul_smul a b v := by
    apply Subtype.ext
    apply Subtype.ext
    change actualStabilizerNativeJet p (a*b) (v.val:E)=
      actualStabilizerNativeJet p a (actualStabilizerNativeJet p b (v.val:E))
    rw [actual_stabilizer_jet_mul p hS]
    rfl

theorem actionPoint_origin (a : MulAction.stabilizer G p) : A.actionPoint a A.origin=A.origin :=
  Subtype.ext (Subtype.ext ((actualStabilizerNativeJet p a).map_zero))

theorem actionPoint_continuous (a : MulAction.stabilizer G p) : Continuous (A.actionPoint a) := by
  have h : Continuous (fun v : A.slice=>actualStabilizerNativeJet p a (v.val:E)) :=
    (actualStabilizerNativeJet p a).continuous.comp
      (A.normal.subtypeL.continuous.comp continuous_subtype_val)
  exact (h.subtype_mk _).subtype_mk _

theorem inclusion_equivariant (a : MulAction.stabilizer G p) (v : A.slice) :
    A.inclusion (A.actionPoint a v)=a.val • A.inclusion v :=
  (A.inverse_equivariant a (v.val:E) v.property).2

end ActualFiniteNativeTransverseData

#print axioms exists_actual_finite_native_transverse_data
#print axioms ActualFiniteNativeTransverseData.inclusion_origin
#print axioms ActualFiniteNativeTransverseData.inclusion_smooth
#print axioms ActualFiniteNativeTransverseData.inclusion_has_native_derivative
#print axioms ActualFiniteNativeTransverseData.actionPoint_origin
#print axioms ActualFiniteNativeTransverseData.actionPoint_continuous
#print axioms ActualFiniteNativeTransverseData.inclusion_equivariant
end CannasHarness.Smooth.Ch30FiniteStabilizerChart
