import CannasHarness.Chapter29OriginalLevelPathConnected
import CannasHarness.Chapter28StrictSelectedFacet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalStrictMomentPoint
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch25InvariantWedge
open CannasHarness.Smooth.Ch25BasicDescent
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29OriginalQuotientCharacteristic
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveCoordinateTorusIntersection
open CannasHarness.Chapter29OriginalKernelLieCalibration
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalComplexStandardForm
open CannasHarness.Chapter29ConstantNativeFormPullback
open CannasHarness.Chapter29OriginalLevelBasicForm
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalFullTorusQuotientAction
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter28FiniteHalfspacesVertices
open CannasHarness.Chapter28ActiveFaceVertex
open CannasHarness.Chapter29OriginalLevelPathConnected

section Interior
variable {V I J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype J] (P : Set V) (C : V≃L[ℝ](J→ℝ)) (p : V) (U : Set V)
  (hU : IsOpen U) (hpU : p∈U) (hGerm : ∀x∈U,x∈P↔∀j,C (x-p) j≤0)

include hU hpU hGerm in
/-- A REAL ambient interior point is constructed from the full
original orthant germ, including dimension0 without an ad hoc case. -/
theorem actualOrthantGerm_interior_nonempty : (interior P).Nonempty := by
  let v : V := C.symm (fun _ : J↦(-1 : ℝ))
  obtain ⟨t,ht,hxU⟩ := actual_positive_ray_in_open U hU p hpU v
  let x := p+t•v
  let A : Set V := {y | ∀j,C (y-p) j<0}
  have hA : IsOpen A := by
    have he : A=⋂j : J,{y : V | C (y-p) j<0} := by ext y;simp [A]
    rw [he]
    exact isOpen_iInter_of_finite (fun j↦isOpen_lt
      ((continuous_apply j).comp (C.continuous.comp (continuous_id.sub continuous_const))) continuous_const)
  have hxA : x∈A := by
    intro j
    change C (p+t•v-p) j<0
    simp only [add_sub_cancel_left,map_smul,Pi.smul_apply,smul_eq_mul]
    change t*(C (C.symm (fun _ : J↦(-1 : ℝ))) j)<0
    rw [C.apply_symm_apply]
    nlinarith
  have hSub : U∩A⊆P := by
    intro y hy
    exact (hGerm y hy.1).mpr (fun j↦(hy.2 j).le)
  exact ⟨x,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset ((hU.inter hA).mem_nhds ⟨hxU,hxA⟩) hSub)⟩

end Interior
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "psi" => actualOriginalKernelZeroSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "hfree" => actualOriginalKernelZeroSmoothAction_free Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts




omit [FiniteDimensional ℝ D] in
include S hCompact hq hCharts in
/-- Actual nonempty AMBIENT interior of the ORIGINAL P, constructed
from an actual original extreme point and its full original germ. -/
theorem actualOriginalCarrier_interior_nonempty : (interior P).Nonempty := by
  obtain ⟨p,hp,_hactive⟩ := actual_active_supports_extend_to_original_vertex
    (actualOriginalNormalEvaluation Gamma normal) bounds P S q hCompact hq
  obtain ⟨A⟩ := hCharts p hp
  exact actualOrthantGerm_interior_nonempty P A.coordinates p A.neighborhood
    A.open_neighborhood A.vertex_mem A.carrier_germ

omit [FiniteDimensional ℝ D] in
include S hCompact hq hCharts in
/-- A genuinely feasible original covector strict at ALL selected
supports, not only at a chosen pivot subset. -/
theorem exists_actual_original_strict_moment_base :
    ∃xi : D→L[ℝ]ℝ,xi∈P∧∀i∈S.indices,xi (normal i).val<bounds i := by
  obtain ⟨xi,hxi⟩ := actualOriginalCarrier_interior_nonempty Gamma normal bounds P S hCompact q hq hCharts
  refine ⟨xi,interior_subset hxi,?_⟩
  intro i hi
  exact CannasHarness.Chapter28StrictSelectedFacet.actual_interior_point_strict_on_selected
    (actualOriginalNormalEvaluation Gamma normal) bounds P S xi hxi i hi

/-- Concrete output of the proved interior/strictness construction;
no interior point or strictly feasible input is supplied. -/
def actualOriginalStrictMomentBase : D→L[ℝ]ℝ :=
  (exists_actual_original_strict_moment_base Gamma normal bounds P S hCompact q hq hCharts).choose
local notation "xi0" => actualOriginalStrictMomentBase Gamma normal bounds P S hCompact q hq hCharts

omit [FiniteDimensional ℝ D] in
theorem actualOriginalStrictMomentBase_spec :
    xi0∈P∧∀i∈S.indices,xi0 (normal i).val<bounds i :=
  (exists_actual_original_strict_moment_base Gamma normal bounds P S hCompact q hq hCharts).choose_spec

/-- ACTUAL original level point with every original complex coordinate
nonzero, from the constructed all-support strict moment value. -/
def actualOriginalNonzeroLevelPoint : Z :=
  actualOriginalSqrtLevelSection Gamma normal bounds P S
    ⟨xi0,(actualOriginalStrictMomentBase_spec Gamma normal bounds P S hCompact q hq hCharts).1⟩
local notation "z0" => actualOriginalNonzeroLevelPoint Gamma normal bounds P S hCompact q hq hCharts

theorem actualOriginalNonzeroLevelPoint_nonzero (i : S.indices) : (z0).val i≠0 := by
  change (Real.sqrt (2*(bounds i.val-xi0 (normal i.val).val)) : ℂ)≠0
  intro hz
  have hR := Complex.ofReal_eq_zero.mp hz
  have hStrict := (actualOriginalStrictMomentBase_spec Gamma normal bounds P S hCompact q hq hCharts).2 i.val i.property
  have hPos : 0<Real.sqrt (2*(bounds i.val-xi0 (normal i.val).val)) :=
    Real.sqrt_pos.mpr (by linarith)
  exact hPos.ne' hR

end CannasHarness.Chapter29OriginalStrictMomentPoint
