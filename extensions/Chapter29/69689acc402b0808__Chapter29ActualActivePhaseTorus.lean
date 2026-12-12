import CannasHarness.Chapter29OriginalResidualActiveStabilizer
import Mathlib.Topology.Algebra.ContinuousMonoidHom
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
namespace CannasHarness.Chapter29ActualActivePhaseTorus
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalResidualActiveStabilizer
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "prT" => actualResidualTorusProjection Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "AA" => actualOriginalActiveCoordinateTorus Gamma normal bounds P S
local notation "HH" => actualOriginalResidualStabilizer Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts

omit [FiniteDimensional ℝ D] in
/-- The selected indices with literal equality at the original value,
not an abstract coordinate number or a chosen regular stratum. -/
abbrev ActualOriginalActivePhaseIndex (xi : D→L[ℝ]ℝ) :=
  {i : S.indices // xi (normal i.val).val=bounds i.val}
local notation "Ix" => ActualOriginalActivePhaseIndex Gamma normal bounds P S

omit [FiniteDimensional ℝ D] in
/-- Fill just the genuine active coordinates,putting1 at every other
ambient phase. The inverse is literal restriction. -/
def actualOriginalActivePhaseTorusEquiv (xi : D→L[ℝ]ℝ) : (Ix xi→Circle)≃*AA xi := by
  classical
  refine {
    toFun := fun g↦⟨fun i↦if hi : xi (normal i.val).val=bounds i.val then g ⟨i,hi⟩ else 1,?_⟩
    invFun := fun g i↦g.val i.val
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_ }
  · intro i hi
    exact dif_neg hi
  · intro g
    funext i
    exact dif_pos i.property
  · intro g
    apply Subtype.ext
    funext i
    by_cases hi : xi (normal i.val).val=bounds i.val
    · exact dif_pos hi
    · exact (dif_neg hi).trans (g.property i hi).symm
  · intro g h
    apply Subtype.ext
    funext i
    by_cases hi : xi (normal i.val).val=bounds i.val <;> simp [hi]

omit [FiniteDimensional ℝ D] in
theorem actualOriginalActivePhaseTorusEquiv_value (xi : D→L[ℝ]ℝ) (g : Ix xi→Circle)
    (i : S.indices) (hi : xi (normal i.val).val=bounds i.val) :
    (actualOriginalActivePhaseTorusEquiv Gamma normal bounds P S xi g).val i=g ⟨i,hi⟩ := by
  classical
  exact dif_pos hi

omit [FiniteDimensional ℝ D] in
theorem actualOriginalActivePhaseTorusEquiv_continuous (xi : D→L[ℝ]ℝ) :
    Continuous (actualOriginalActivePhaseTorusEquiv Gamma normal bounds P S xi) := by
  classical
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  by_cases hi : xi (normal i.val).val=bounds i.val
  · simpa only [actualOriginalActivePhaseTorusEquiv,MulEquiv.coe_mk,Equiv.coe_fn_mk,dif_pos hi]
      using (continuous_apply (⟨i,hi⟩ : Ix xi))
  · simpa only [actualOriginalActivePhaseTorusEquiv,MulEquiv.coe_mk,Equiv.coe_fn_mk,dif_neg hi]
      using (continuous_const (y:= (1 : Circle)))

/-- The full original residual stabilizer is a genuine topological
group product of circles,ONE for EACH actual active support. It is
not just a subgroup with the expected tangent dimension. -/
def actualOriginalResidualStabilizerTopologicalTorus (b : Q0) : (Ix (muQ b)→Circle)≃ₜ*HH b := by
  let A := actualOriginalActivePhaseTorusEquiv Gamma normal bounds P S (muQ b)
  let B := actualOriginalActiveTorusStabilizerEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b
  let e := A.trans B
  let C := actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
  have hc : Continuous prT :=
    literalIntegerTorusMap_continuous (CannasHarness.Chapter28ActualNormalTorusExactness.actualSelectedNormalCoordinates
      Gamma normal C.basis S.indices)
  have he : Continuous e := by
    apply Continuous.subtype_mk
    exact hc.comp (continuous_subtype_val.comp (actualOriginalActivePhaseTorusEquiv_continuous Gamma normal bounds P S (muQ b)))
  let H : (Ix (muQ b)→Circle)≃ₜHH b := Continuous.homeoOfEquivCompactToT2 (f:=e.toEquiv) he
  exact { e with continuous_toFun:=he,continuous_invFun:=H.continuous_invFun }

theorem actualOriginalResidualStabilizerTopologicalTorus_value (b : Q0) (g : Ix (muQ b)→Circle) :
    (actualOriginalResidualStabilizerTopologicalTorus Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b g).val=
      prT ((actualOriginalActivePhaseTorusEquiv Gamma normal bounds P S (muQ b) g).val) := rfl

include h0 in
theorem actualOriginalResidualStabilizer_pathConnected (b : Q0) : PathConnectedSpace (HH b) := by
  letI : PathConnectedSpace (Ix (muQ b)→Circle) := {
    nonempty:=⟨1⟩
    joined:=fun x y↦⟨Path.pi (fun i : Ix (muQ b)↦PathConnectedSpace.somePath (x i) (y i))⟩ }
  let E := actualOriginalResidualStabilizerTopologicalTorus Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b
  exact E.surjective.pathConnectedSpace E.continuous_toFun
end CannasHarness.Chapter29ActualActivePhaseTorus
