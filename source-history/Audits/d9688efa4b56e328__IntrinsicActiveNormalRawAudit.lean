import CannasHarness.Chapter29FixedStockIntrinsicStabilizer
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
open scoped Manifold ContDiff
namespace IntrinsicActiveNormalRawAudit
open CannasHarness.Chapter29FixedStockIntrinsicStabilizer
open CannasHarness.Smooth
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalResidualActiveStabilizer
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29BookUnitPeriod
open CannasHarness.Chapter29BoundaryPivotActiveNormalSpan
open CannasHarness.Chapter29ActualResidualIntrinsicStabilizer
open CannasHarness.Chapter29ActiveNormalsPolytopeIntrinsic
open CannasHarness.Chapter29IntegralBasisCircleMarking
open CannasHarness.Chapter29BookFixedStockAction
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "TS" => Fin m→Circle
local notation "BZ" => (actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts).basis
local notation "RR" => actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "rho" => integralBasisCircleMap Gamma Z0 BZ
local notation "resAct" => actualResidualTorusAction Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "psiS" => actualBookFixedStockAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "expS" => fixedBookStockExp R0
local notation "spanA" => actualActiveOriginalNormalSpan Gamma normal bounds P S


local notation "TR" => Fin n→Circle
local notation "HH" => actualOriginalResidualStabilizer Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "expB" => actualBookResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

example (x : D→L[ℝ]ℝ) (hx : x∈P) (u : D→L[ℝ]ℝ) :
    u∈actualTwoSidedAffineDirections P x↔∀i : S.indices,
      x (normal i.val).val=bounds i.val→u (normal i.val).val=0 :=
  actualTwoSidedAffineDirections_iff_active Gamma normal bounds P S x hx u
example (x : D→L[ℝ]ℝ) (hx : x∈P) (u : D→L[ℝ]ℝ) :
    u∈actualTwoSidedAffineDirections P x↔u.toLinearMap∈(spanA x).dualAnnihilator :=
  actualTwoSidedAffineDirections_iff_active_annihilator Gamma normal bounds P S x hx u
example (b : Q0) (t : TR) :
    t∈HH b↔∃v∈spanA (muQ b),expB v 1=t :=
  actualOriginalResidualStabilizer_mem_iff_active_normal_exp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b t
example (b : Q0) :
    (HH b : Set TR)=(fun v : D↦expB v 1) '' (spanA (muQ b) : Set D) :=
  actualOriginalResidualStabilizer_eq_active_normal_exp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b
example (b : Q0) (g : TS) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := standardCircleProductChartedSpace (Fin m)
    (psiS).action g b=b↔∃v∈spanA (muQ b),expS v 1=g :=
  actualBookFixedStockFix_iff_active_normal_exp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b g

section AlternatePresentation
variable {I' : Type*} (Gamma' : AddSubgroup D) (normal' : I'→Gamma') (bounds' : I'→ℝ)
    (S' : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma' normal') bounds' P)
example (x : D→L[ℝ]ℝ) (hx : x∈P) :
    spanA x=actualActiveOriginalNormalSpan Gamma' normal' bounds' P S' x :=
  actualActiveOriginalNormalSpan_presentation_independent Gamma normal bounds P S Gamma' normal' bounds' S' x hx
example (b : Q0) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := standardCircleProductChartedSpace (Fin m)
    {g : TS | (psiS).action g b=b}=
      (fun v : D↦expS v 1) '' (actualActiveOriginalNormalSpan Gamma' normal' bounds' P S' (muQ b) : Set D) :=
  actualBookFixedStockStabilizer_other_presentation Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    Gamma' normal' bounds' S' b
end AlternatePresentation

-- The actual intrinsic normal model forces a true trivial stabilizer
-- away from all selected walls, through the period-one exponential.
theorem canonical_intrinsic_stabilizer_strict (b : Q0) (g : TR)
    (h : ∀i : S.indices,muQ b (normal i.val).val≠bounds i.val) (hg : g∈HH b) : g=1 := by
  obtain ⟨v,hv,he⟩ := (actualOriginalResidualStabilizer_mem_iff_active_normal_exp Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts b g).mp hg
  have hb : spanA (muQ b)≤⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,_⟩
    exact False.elim (h i hi)
  have hz : v=0 := by simpa using (hb hv : v∈(⊥ : Submodule ℝ D))
  rw [←he,hz]
  funext k
  simp only [actualBookResidualParameterExp_value,map_zero,mul_zero,Circle.exp_zero,Pi.one_apply]
end IntrinsicActiveNormalRawAudit

#print axioms CannasHarness.Chapter29ActiveNormalsPolytopeIntrinsic.actualTwoSidedAffineDirections
#print axioms CannasHarness.Chapter29ActiveNormalsPolytopeIntrinsic.actualTwoSidedAffineDirections_iff_active
#print axioms CannasHarness.Chapter29ActiveNormalsPolytopeIntrinsic.actualTwoSidedAffineDirections_iff_active_annihilator
#print axioms CannasHarness.Chapter29ActiveNormalsPolytopeIntrinsic.actualActiveOriginalNormalSpan_presentation_independent
#print axioms CannasHarness.Chapter29ActualResidualIntrinsicStabilizer.actualOriginalResidualStabilizer_mem_iff_active_normal_exp
#print axioms CannasHarness.Chapter29ActualResidualIntrinsicStabilizer.actualOriginalResidualStabilizer_eq_active_normal_exp
#print axioms CannasHarness.Chapter29BoundaryPivotActiveNormalSpan.actualActiveOriginalNormalSpan
#print axioms CannasHarness.Chapter29BoundaryPivotActiveNormalSpan.actualBoundaryPivotRealBasis_normal
#print axioms CannasHarness.Chapter29BoundaryPivotActiveNormalSpan.actualActiveOriginalNormalSpan_iff_pivot_coords
#print axioms CannasHarness.Chapter29BoundaryPivotActiveNormalSpan.actualBoundaryPivotSection_stabilizer_iff
#print axioms CannasHarness.Chapter29FixedStockIntrinsicStabilizer.actualBookFixedStockFix_iff_active_normal_exp
#print axioms CannasHarness.Chapter29FixedStockIntrinsicStabilizer.actualBookFixedStockStabilizer_other_presentation
#print axioms IntrinsicActiveNormalRawAudit.canonical_intrinsic_stabilizer_strict
