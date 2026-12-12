import CannasHarness.Chapter29OriginalResidualOrbitMoment
import CannasHarness.Chapter29ActualActivePhaseTorus
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalResidualCollapseModel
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

/-- The literal quotient of P×T collapses exactly the active-subtorus
cosets over each value;not an arbitrary equal-image definition. -/
def ActualOriginalResidualCollapse (x y : P×TR) : Prop :=
  x.1=y.1∧y.2⁻¹*x.2∈collapseGroup x.1

include h0 in
/-- Full fibers of the genuine phase map,including zero coordinates:
the explicit active torus of the ORIGINAL normal data gives precisely
which phases are identified. -/
theorem actualOriginalResidualPhaseMap_eq_iff_collapse (x y : P×TR) :
    phaseQ x=phaseQ y↔ActualOriginalResidualCollapse Gamma normal bounds P S hCompact q hq hPrim hCharts x y := by
  letI := actualOriginalResidualMulAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
  have hm : muQ (sectionQ x.1)=x.1.val :=
    congrArg Subtype.val (actualOriginalResidualMomentSection_rightInverse Gamma normal bounds
      Z0 R0 h0 P S hCompact q hq hPrim hCharts x.1)
  have hStab : HH (sectionQ x.1)=collapseGroup x.1 := by
    rw [actualOriginalResidualStabilizer_eq_active_torus_image Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts,hm]
  constructor
  · intro h
    have hxy := congrArg muP h
    rw [actualOriginalResidualPhaseMap_moment,actualOriginalResidualPhaseMap_moment] at hxy
    refine ⟨hxy,?_⟩
    have hh : x.2•sectionQ x.1=y.2•sectionQ y.1 := h
    rw [←hxy] at hh
    have hFix : (y.2⁻¹*x.2)•sectionQ x.1=sectionQ x.1 := by
      rw [mul_smul,hh,inv_smul_smul]
    exact (congrArg (fun H : Subgroup TR↦y.2⁻¹*x.2∈H) hStab).mp hFix
  · rintro ⟨hxy,hg⟩
    have hFix : (y.2⁻¹*x.2)•sectionQ x.1=sectionQ x.1 :=
      (congrArg (fun H : Subgroup TR↦y.2⁻¹*x.2∈H) hStab).mpr hg
    change x.2•sectionQ x.1=y.2•sectionQ y.1
    rw [←hxy]
    calc
      x.2•sectionQ x.1=y.2•((y.2⁻¹*x.2)•sectionQ x.1) := by
        rw [←mul_smul,←mul_assoc,mul_inv_cancel,one_mul]
      _=y.2•sectionQ x.1 := congrArg (fun b : Q0↦y.2•b) hFix

/-- The displayed collapse is genuinely an equivalence relation FROM
the explicitly identified phase-map fibers. -/
def actualOriginalResidualCollapseSetoid : Setoid (P×TR) where
  r := ActualOriginalResidualCollapse Gamma normal bounds P S hCompact q hq hPrim hCharts
  iseqv := ⟨
    fun x↦(actualOriginalResidualPhaseMap_eq_iff_collapse Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts x x).mp rfl,
    fun {x y} h↦(actualOriginalResidualPhaseMap_eq_iff_collapse Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts y x).mp ((actualOriginalResidualPhaseMap_eq_iff_collapse
        Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts x y).mpr h).symm,
    fun {x y z} hx hy↦(actualOriginalResidualPhaseMap_eq_iff_collapse Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts x z).mp (((actualOriginalResidualPhaseMap_eq_iff_collapse
        Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts x y).mpr hx).trans
          ((actualOriginalResidualPhaseMap_eq_iff_collapse Gamma normal bounds Z0 R0 h0 P S
            hCompact q hq hPrim hCharts y z).mpr hy))⟩
local notation "CR" => actualOriginalResidualCollapseSetoid Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "CQ" => Quotient CR

/-- An actual homeomorphism from the explicit phase-collapse quotient
to the SAME original reduction,not only orbit-space bijectivity. -/
def actualOriginalResidualCollapseHomeomorph : CQ≃ₜQ0 := by
  have hRespect : ∀x y : P×TR,(CR).r x y→phaseQ x=phaseQ y := by
    intro x y h
    exact (actualOriginalResidualPhaseMap_eq_iff_collapse Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts x y).mpr h
  let f : CQ→Q0 := Quotient.lift phaseQ hRespect
  have hf : Continuous f := (actualOriginalResidualPhaseMap_continuous Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts).quotient_lift hRespect
  have hBij : Function.Bijective f := by
    constructor
    · intro a b h
      induction a using Quotient.inductionOn with
      | h a =>
        induction b using Quotient.inductionOn with
        | h b =>
          exact Quotient.sound ((actualOriginalResidualPhaseMap_eq_iff_collapse Gamma normal bounds Z0 R0 h0 P S
            hCompact q hq hPrim hCharts a b).mp h)
    · intro b
      obtain ⟨x,hx⟩ := actualOriginalResidualPhaseMap_surjective Gamma normal bounds Z0 R0 h0 P S
        hCompact q hq hPrim hCharts b
      exact ⟨Quotient.mk CR x,hx⟩
  let e := Equiv.ofBijective f hBij
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hCompact
  letI : T2Space Q0 := actualOriginalZeroQuotient_T2 Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  exact Continuous.homeoOfEquivCompactToT2 (f:=e) hf
local notation "EC" => actualOriginalResidualCollapseHomeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualOriginalResidualCollapseHomeomorph_value (x : P×TR) :
    EC (Quotient.mk CR x)=phaseQ x := rfl

/-- Residual multiplication on the explicit collapse,with the
actual base value fixed and the actual collapse relation preserved. -/
def actualOriginalResidualCollapseAction (t : TR) : CQ→CQ :=
  Quotient.map (fun x : P×TR↦(x.1,t*x.2)) (by
    intro x y h
    obtain ⟨hxy,hg⟩ := h
    refine ⟨hxy,?_⟩
    change (t*y.2)⁻¹*(t*x.2)∈collapseGroup x.1
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using hg)

theorem actualOriginalResidualCollapseHomeomorph_equivariant (t : TR) (a : CQ) :
    EC (actualOriginalResidualCollapseAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts t a)=
      resAct t (EC a) := by
  induction a using Quotient.inductionOn with
  | h x =>
    letI := actualOriginalResidualMulAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
    change (t*x.2)•sectionQ x.1=t•(x.2•sectionQ x.1)
    exact mul_smul _ _ _

/-- The comparison also preserves the actual moment coordinate,
not just the topological orbit partition. -/
theorem actualOriginalResidualCollapseHomeomorph_moment (x : P×TR) :
    muP (EC (Quotient.mk CR x))=x.1 :=
  actualOriginalResidualPhaseMap_moment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts x
end CannasHarness.Chapter29OriginalResidualCollapseModel
