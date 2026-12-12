import CannasHarness.Chapter29ActualZeroFiberSliceChart
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Fixed-model open charts on the ORIGINAL inherited predicate subtype.
The predicate is only changed by a proved equality with the zero fiber;
no new topology or chart witness is chosen for the subtype. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Topology ContDiff Manifold
namespace CannasHarness.Chapter29FixedPredicateLevelCharts
open CannasHarness.Chapter29SmoothAmbientSubmersionChart
open CannasHarness.Chapter29ActualZeroFiberSliceChart
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E→F} {p : E→Prop} {L : E→L[ℝ]F} {a : E}
  (C : SmoothAmbientSubmersionChart f L a) (A : L.ker≃L[ℝ]H)
  (hp : ∀x,p x↔f x=0) (ha : p a)

/-- Total inverse extension; outside the actual target the original
center is used, never a point with an unproved level membership. -/
def fixedSliceInverse (y : H) : {x : E // p x} := by
  classical
  exact if hy : A.symm y∈zeroFiberChartTarget C then
    ⟨zeroFiberParam C (A.symm y),(hp _).mpr (zeroFiberParam_level C hy)⟩
  else ⟨a,ha⟩

theorem fixedSliceInverse_value {y : H} (hy : A.symm y∈zeroFiberChartTarget C) :
    (fixedSliceInverse C A hp ha y).val=zeroFiberParam C (A.symm y) := by
  simp only [fixedSliceInverse,dif_pos hy]

/-- Native open partial homeomorphism on the given predicate subtype,
which retains its pre-existing inherited topology. -/
def fixedPredicateLevelChart : OpenPartialHomeomorph {x : E // p x} H where
  toFun x := A (C.coordinates x.val).2
  invFun := fixedSliceInverse C A hp ha
  source := Subtype.val ⁻¹' C.coordinates.source
  target := A.symm ⁻¹' (zeroFiberChartTarget C)
  map_source' x hx := by
    change A.symm (A (C.coordinates x.val).2)∈zeroFiberChartTarget C
    rw [A.symm_apply_apply]
    exact zeroFiber_source_target C ⟨x.val,(hp x.val).mp x.property⟩ hx
  map_target' y hy := by
    change (fixedSliceInverse C A hp ha y).val∈C.coordinates.source
    rw [fixedSliceInverse_value C A hp ha hy]
    exact zeroFiberParam_source C hy
  left_inv' x hx := by
    apply Subtype.ext
    have ht : A.symm (A (C.coordinates x.val).2)∈zeroFiberChartTarget C := by
      rw [A.symm_apply_apply]
      exact zeroFiber_source_target C ⟨x.val,(hp x.val).mp x.property⟩ hx
    rw [fixedSliceInverse_value C A hp ha ht,A.symm_apply_apply]
    change C.coordinates.symm (0,(C.coordinates x.val).2)=x.val
    have hf : (C.coordinates x.val).1=0 := by rw [C.coordinates_value];exact (hp x.val).mp x.property
    have hpair : (0,(C.coordinates x.val).2)=C.coordinates x.val := Prod.ext hf.symm rfl
    exact (congrArg C.coordinates.symm hpair).trans (C.coordinates.left_inv hx)
  right_inv' y hy := by
    rw [fixedSliceInverse_value C A hp ha hy,zeroFiberParam_coordinates C hy]
    exact A.apply_symm_apply y
  open_source := C.coordinates.open_source.preimage continuous_subtype_val
  open_target := (zeroFiberChartTarget C).isOpen.preimage A.symm.continuous
  continuousOn_toFun :=
    (A.continuous.comp ((C.forward_smooth.continuous.comp continuous_subtype_val).snd)).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    apply Continuous.subtype_mk
    have hcont : Continuous (fun y : A.symm ⁻¹' (zeroFiberChartTarget C) ↦ zeroFiberParam C (A.symm y.val)) :=
      (zeroFiberParam_smooth C).continuousOn.comp_continuous
        (A.symm.continuous.comp continuous_subtype_val) (fun y↦y.property)
    convert! hcont using 1
    funext y
    exact fixedSliceInverse_value C A hp ha y.property

theorem fixedPredicateLevelChart_value (x : {x : E // p x}) :
    fixedPredicateLevelChart C A hp ha x=A (C.coordinates x.val).2 := rfl

theorem fixedPredicateLevelChart_source :
    (fixedPredicateLevelChart C A hp ha).source=Subtype.val ⁻¹' C.coordinates.source := rfl

theorem fixedPredicateLevelChart_target :
    (fixedPredicateLevelChart C A hp ha).target=A.symm ⁻¹' (zeroFiberChartTarget C) := rfl

theorem fixedPredicateLevelChart_inverse_value {y : H}
    (hy : y∈(fixedPredicateLevelChart C A hp ha).target) :
    ((fixedPredicateLevelChart C A hp ha).symm y).val=zeroFiberParam C (A.symm y) :=
  fixedSliceInverse_value C A hp ha hy

theorem fixedPredicateLevelChart_center_mem :
    (⟨a,ha⟩ : {x : E // p x})∈(fixedPredicateLevelChart C A hp ha).source := C.center_mem

theorem fixedPredicateLevelChart_center_value :
    fixedPredicateLevelChart C A hp ha ⟨a,ha⟩=0 := by
  rw [fixedPredicateLevelChart_value,C.center_value,map_zero]

variable {L' : E→L[ℝ]F} {a' : E}
  (C' : SmoothAmbientSubmersionChart f L' a') (A' : L'.ker≃L[ℝ]H) (ha' : p a')

/-- Actual transitions are smooth by a native ambient smooth formula
on the whole first target, hence on every true chart overlap. -/
theorem fixedPredicateLevelChart_transition_smooth :
    ContDiffOn ℝ ∞
      ((fixedPredicateLevelChart C A hp ha).symm.trans (fixedPredicateLevelChart C' A' hp ha'))
      ((fixedPredicateLevelChart C A hp ha).symm.trans (fixedPredicateLevelChart C' A' hp ha')).source := by
  have hParam : ContDiffOn ℝ ∞ (fun y : H ↦ zeroFiberParam C (A.symm y))
      (fixedPredicateLevelChart C A hp ha).target :=
    (zeroFiberParam_smooth C).comp A.symm.contDiff.contDiffOn (fun _ hy↦hy)
  have hExt : ContDiffOn ℝ ∞ (fun y : H ↦ A' (C'.coordinates (zeroFiberParam C (A.symm y))).2)
      (fixedPredicateLevelChart C A hp ha).target :=
    A'.contDiff.comp_contDiffOn (C'.forward_smooth.snd.comp_contDiffOn hParam)
  apply (hExt.mono (fun _ hy↦hy.1)).congr
  intro y hy
  change A' (C'.coordinates (((fixedPredicateLevelChart C A hp ha).symm y).val)).2=_
  rw [fixedPredicateLevelChart_inverse_value C A hp ha hy.1]

end CannasHarness.Chapter29FixedPredicateLevelCharts
