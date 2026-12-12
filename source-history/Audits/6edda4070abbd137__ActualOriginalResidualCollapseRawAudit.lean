import CannasHarness.Chapter29OriginalResidualCollapseModel
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace ActualOriginalResidualCollapseRawAudit
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalFullTorusQuotientAction
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalLevelPathConnected
open CannasHarness.Chapter29OriginalResidualActiveStabilizer
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "TD" => (S.indices→Circle)
local notation "TR" => (Fin n→Circle)
local notation "act" => actualFullTorusQuotientAction Gamma normal bounds Z0 P S
local notation "rot" => actualKernelZeroRotation Gamma normal bounds S.indices
local notation "secT" => actualResidualTorusSection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "prT" => actualResidualTorusProjection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muA" => actualResidualAmbientMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "sqrtZ" => actualOriginalSqrtLevelSection Gamma normal bounds P S
local notation "paramZ" => actualOriginalLevelParametrization Gamma normal bounds P S
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

open CannasHarness.Chapter29OriginalResidualOrbitMoment
local notation "muP" => actualOriginalResidualMomentToCarrier Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "sectionQ" => actualOriginalResidualMomentSection Gamma normal bounds Z0 P S
local notation "phaseQ" => actualOriginalResidualPhaseMap Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "AA" => actualOriginalActiveCoordinateTorus Gamma normal bounds P S
local notation "HH" => actualOriginalResidualStabilizer Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "collapseGroup" => (fun xi : P↦(AA xi.val).map prT)

open CannasHarness.Chapter29ActualActivePhaseTorus
open CannasHarness.Chapter29OriginalResidualCollapseModel
local notation "Ix" => ActualOriginalActivePhaseIndex Gamma normal bounds P S
local notation "OR" => actualOriginalResidualOrbitRelation Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "CR" => actualOriginalResidualCollapseSetoid Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "EC" => actualOriginalResidualCollapseHomeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
include h0

example (z : Z) (i : S.indices) : z.val i=0↔muQ (pi0 z) (normal i.val).val=bounds i.val :=
  actualOriginalLevel_zero_iff_residual_active Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z i
example (z : Z) (g : TD) : g∈AA (muQ (pi0 z))↔rot g z=z :=
  actualOriginalActiveCoordinateTorus_iff_rotation_fix Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z g
example (b : Q0) (t : TR) : t∈HH b↔resAct t b=b :=
  actualOriginalResidualStabilizer_mem Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts b t
example (b : Q0) : HH b=(AA (muQ b)).map prT :=
  actualOriginalResidualStabilizer_eq_active_torus_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b
example (xi : D→L[ℝ]ℝ) (hxi : xi∈P) (g : TD) (hg : g∈AA xi) (he : prT g=1) : g=1 :=
  actualOriginalActiveCoordinateTorus_ker_trivial Gamma normal bounds P S hCompact q hq hPrim hCharts xi hxi g hg he
example (b : Q0) : AA (muQ b)≃*HH b :=
  actualOriginalActiveTorusStabilizerEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b
example (b : Q0) : (Ix (muQ b)→Circle)≃ₜ*HH b :=
  actualOriginalResidualStabilizerTopologicalTorus Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b
example (b : Q0) : PathConnectedSpace (HH b) :=
  actualOriginalResidualStabilizer_pathConnected Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b
example : Continuous sectionQ := actualOriginalResidualMomentSection_continuous Gamma normal bounds Z0 P S
example : Function.RightInverse sectionQ muP :=
  actualOriginalResidualMomentSection_rightInverse Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (b c : Q0) : muQ b=muQ c↔∃t : TR,resAct t b=c :=
  actualOriginalResidualMoment_fiber_iff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b c
example : Quotient OR≃ₜP :=
  actualOriginalResidualOrbitMomentHomeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : Function.Surjective phaseQ :=
  actualOriginalResidualPhaseMap_surjective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (x y : P×TR) : phaseQ x=phaseQ y↔x.1=y.1∧y.2⁻¹*x.2∈collapseGroup x.1 :=
  actualOriginalResidualPhaseMap_eq_iff_collapse Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts x y
example : Quotient CR≃ₜQ0 := EC
example (t : TR) (a : Quotient CR) :
    EC (actualOriginalResidualCollapseAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts t a)=
      resAct t (EC a) :=
  actualOriginalResidualCollapseHomeomorph_equivariant Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts t a
example (x : P×TR) : muP (EC (Quotient.mk CR x))=x.1 :=
  actualOriginalResidualCollapseHomeomorph_moment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts x

-- True off-wall calibration:with no active supports the full
-- residual stabilizer is actually trivial,not an assumed free locus.
theorem actual_collapse_strict_stabilizer_trivial (b : Q0)
    (hb : ∀i : S.indices,muQ b (normal i.val).val≠bounds i.val) (t : TR) (ht : resAct t b=b) : t=1 := by
  have hSt := (actualOriginalResidualStabilizer_mem Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts b t).mpr ht
  have hEq := actualOriginalResidualStabilizer_eq_active_torus_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b
  obtain ⟨g,hg,he⟩ := (congrArg (fun H : Subgroup TR↦t∈H) hEq).mp hSt
  have hg1 : g=1 := funext (fun i↦hg i (hb i))
  rw [←he,hg1,map_one]
end ActualOriginalResidualCollapseRawAudit

#print axioms CannasHarness.Chapter29ActualActivePhaseTorus.ActualOriginalActivePhaseIndex
#print axioms CannasHarness.Chapter29ActualActivePhaseTorus.actualOriginalActivePhaseTorusEquiv
#print axioms CannasHarness.Chapter29ActualActivePhaseTorus.actualOriginalActivePhaseTorusEquiv_value
#print axioms CannasHarness.Chapter29ActualActivePhaseTorus.actualOriginalActivePhaseTorusEquiv_continuous
#print axioms CannasHarness.Chapter29ActualActivePhaseTorus.actualOriginalResidualStabilizerTopologicalTorus
#print axioms CannasHarness.Chapter29ActualActivePhaseTorus.actualOriginalResidualStabilizerTopologicalTorus_value
#print axioms CannasHarness.Chapter29ActualActivePhaseTorus.actualOriginalResidualStabilizer_pathConnected
#print axioms CannasHarness.Chapter29OriginalResidualActiveStabilizer.actualOriginalResidualMulAction
#print axioms CannasHarness.Chapter29OriginalResidualActiveStabilizer.actualOriginalResidualStabilizer
#print axioms CannasHarness.Chapter29OriginalResidualActiveStabilizer.actualOriginalResidualStabilizer_mem
#print axioms CannasHarness.Chapter29OriginalResidualActiveStabilizer.actualOriginalActiveCoordinateTorus
#print axioms CannasHarness.Chapter29OriginalResidualActiveStabilizer.actualOriginalLevel_zero_iff_residual_active
#print axioms CannasHarness.Chapter29OriginalResidualActiveStabilizer.actualOriginalActiveCoordinateTorus_iff_rotation_fix
#print axioms CannasHarness.Chapter29OriginalResidualActiveStabilizer.actualOriginalResidualStabilizer_eq_active_torus_image
#print axioms CannasHarness.Chapter29OriginalResidualActiveStabilizer.actualOriginalActiveCoordinateTorus_ker_trivial
#print axioms CannasHarness.Chapter29OriginalResidualActiveStabilizer.actualOriginalActiveTorusStabilizerEquiv
#print axioms CannasHarness.Chapter29OriginalResidualActiveStabilizer.actualOriginalActiveTorusStabilizerEquiv_value
#print axioms CannasHarness.Chapter29OriginalResidualCollapseModel.ActualOriginalResidualCollapse
#print axioms CannasHarness.Chapter29OriginalResidualCollapseModel.actualOriginalResidualPhaseMap_eq_iff_collapse
#print axioms CannasHarness.Chapter29OriginalResidualCollapseModel.actualOriginalResidualCollapseSetoid
#print axioms CannasHarness.Chapter29OriginalResidualCollapseModel.actualOriginalResidualCollapseHomeomorph
#print axioms CannasHarness.Chapter29OriginalResidualCollapseModel.actualOriginalResidualCollapseHomeomorph_value
#print axioms CannasHarness.Chapter29OriginalResidualCollapseModel.actualOriginalResidualCollapseAction
#print axioms CannasHarness.Chapter29OriginalResidualCollapseModel.actualOriginalResidualCollapseHomeomorph_equivariant
#print axioms CannasHarness.Chapter29OriginalResidualCollapseModel.actualOriginalResidualCollapseHomeomorph_moment
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualMomentToCarrier
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualMomentToCarrier_continuous
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualMomentSection
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualMomentSection_continuous
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualMomentSection_rightInverse
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualMomentToCarrier_action
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualPhaseMap
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualPhaseMap_moment
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualPhaseMap_continuous
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.exists_actualOriginalResidualPhase_at_moment
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualPhaseMap_surjective
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualMoment_fiber_iff
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualOrbitRelation
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualOrbitMomentHomeomorph
#print axioms CannasHarness.Chapter29OriginalResidualOrbitMoment.actualOriginalResidualOrbitMomentHomeomorph_value
#print axioms ActualOriginalResidualCollapseRawAudit.actual_collapse_strict_stabilizer_trivial
