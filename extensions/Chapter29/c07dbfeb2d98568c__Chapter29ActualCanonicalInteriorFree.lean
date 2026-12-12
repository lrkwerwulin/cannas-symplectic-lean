import CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
import CannasHarness.Chapter29FixedStockIntrinsicStabilizer
import CannasHarness.Chapter28StrictSelectedFacet
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualCanonicalInteriorFree
open CannasHarness.Chapter28StrictSelectedFacet
open CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
open CannasHarness.Chapter29FixedStockIntrinsicStabilizer
open CannasHarness.Chapter29BoundaryPivotActiveNormalSpan
open CannasHarness.Chapter29BookFixedStockAction
open CannasHarness.Chapter29IntegralBasisCircleMarking
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))

local notation "C0" => (D→L[ℝ]ℝ)
local notation "U0" => (⟨interior P,isOpen_interior⟩ : Opens C0)
local notation "A0" => S.indices→ℂ
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts


local notation "T" => (Fin m→Circle)
local notation "actFixed" => actualBookCanonicalFixedMulAction Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts

/-- Every actual interior orbit is free for the original fixed
book-period action, not just one chosen full-coordinate sample.
The actual intrinsic active normal span vanishes, by strictness of
all selected supports at this interior point. -/
theorem actualCanonicalBookInterior_orbit_map_injective (y : Q0) (hy : muQ y∈interior P) :
    letI := actFixed
    Injective (fun t : T↦t•y) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := standardCircleProductChartedSpace (Fin m)
  letI := actFixed
  have hl := actual_interior_point_strict_on_selected
    (actualOriginalNormalEvaluation Gamma normal) bounds P S (muQ y) hy
  have hSpan : actualActiveOriginalNormalSpan Gamma normal bounds P S (muQ y)=⊥ := by
    unfold actualActiveOriginalNormalSpan
    have he : {v : D | ∃i : S.indices,muQ y (normal i.val).val=bounds i.val ∧
        (normal i.val).val=v}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro v ⟨i,hi,_⟩
      exact (hl i.val i.property).ne hi
    rw [he,Submodule.span_empty]
  intro g h hEq
  change g•y=h•y at hEq
  have hFix : (g⁻¹*h)•y=y := by
    rw [mul_smul,←hEq,inv_smul_smul]
  obtain ⟨v,hv,he⟩ := (actualBookFixedStockFix_iff_active_normal_exp Gamma normal bounds
    Z0 R0 h0 P S hCompact q hq hPrim hCharts y (g⁻¹*h)).mp hFix
  have hv₀ : v=0 := by
    rwa [hSpan,Submodule.mem_bot] at hv
  have hExp : fixedBookStockExp R0 (0:D) 1=1 := by
    funext i
    change Circle.exp (2*Real.pi*1*(R0.coord i 0))=1
    rw [map_zero,mul_zero,Circle.exp_zero]
  have hh : g⁻¹*h=1 := he.symm.trans (hv₀.symm ▸ hExp)
  calc
    g=g*1 := (mul_one _).symm
    _=g*(g⁻¹*h) := congrArg (g*·) hh.symm
    _=h := by simp [←mul_assoc]

end CannasHarness.Chapter29ActualCanonicalInteriorFree
