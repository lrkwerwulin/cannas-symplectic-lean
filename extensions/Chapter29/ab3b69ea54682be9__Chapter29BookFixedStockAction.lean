import CannasHarness.Chapter29IntegralBasisCircleMarking
import CannasHarness.Chapter29ActualBookPeriodLattice
import CannasHarness.Chapter29BookResidualNormalization
import CannasHarness.Chapter29OriginalResidualEffective
import CannasHarness.Chapter27ActualRestrictedMomentMap
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29BookFixedStockAction
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29BookUnitPeriod
open CannasHarness.Chapter29BookResidualNormalization
open CannasHarness.Chapter29ActualBookPeriodLattice
open CannasHarness.Chapter29OriginalResidualEffective
open CannasHarness.Chapter29IntegralBasisCircleMarking
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "IMQ" => actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "TS" => Fin m→Circle
local notation "TR" => Fin n→Circle
local notation "HS" => CircleProductModel (Fin m)
local notation "HR" => CircleProductModel (Fin n)
local notation "BZ" => (actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts).basis
local notation "RR" => actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "rho" => integralBasisCircleMap Gamma Z0 BZ
local notation "ps" => actualResidualTorusSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "omegaB" => actualBookReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muB" => actualBookResidualNativeMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "mu0" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "expB" => actualBookResidualParameterExp Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "genB" => actualBookResidualNativeGenerator Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- Period-one parameter subgroup in the FIXED supplied integer/real
frame, not in whichever pivot basis the quotient algorithm chose. -/
def fixedBookStockExp (v : D) (t : ℝ) : TS := basedNativeCircleExp R0 (2*Real.pi*t) v
local notation "expS" => fixedBookStockExp R0

omit [FiniteDimensional ℝ D] in
theorem fixedBookStockExp_zero (v : D) : expS v 0=1 := by
  funext i
  change Circle.exp (2*Real.pi*0*R0.coord i v)=1
  rw [mul_zero,zero_mul,Circle.exp_zero]

omit [FiniteDimensional ℝ D] in
theorem fixedBookStockExp_contMDiff (v : D) :
    letI := standardCircleProductChartedSpace (Fin m)
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,HS) ∞ (expS v) := by
  letI := standardCircleProductChartedSpace (Fin m)
  apply standardCircleProduct_contMDiff_of_coords (Fin m)
  intro j
  have h : ContDiff ℝ ∞ (fun t : ℝ↦2*Real.pi*t*R0.coord j v) :=
    (contDiff_const.mul (contDiff_id : ContDiff ℝ ∞ (id : ℝ→ℝ))).mul contDiff_const
  exact (contMDiff_circleExp (m:=∞)).comp h.contMDiff

/-- Exact unit-period relation to the previously accepted ORIGINAL
residual exponential, for every direction and every time. -/
theorem fixedBookStockExp_calibration (v : D) (t : ℝ) : rho (expS v t)=expB v t := by
  have hR (k : Fin n) : RR k=((BZ) k).val := actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 BZ k
  rw [show expS v t=basedNativeCircleExp R0 (2*Real.pi*t) v from rfl,
    integralBasisCircleMap_exp Gamma Z0 BZ R0 RR (fun i↦(h0 i).symm) hR]
  funext j
  exact (actualBookResidualParameterExp_value Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v t j).symm

/-- ACTUAL derivative of the stock period-one path at time zero. -/
def fixedBookStockGenerator (v : D) :
    letI := standardCircleProductChartedSpace (Fin m)
    TangentSpace 𝓘(ℝ,HS) (1 : TS) :=
  letI := standardCircleProductChartedSpace (Fin m)
  mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,HS) (expS v) 0 (1 : ℝ)
local notation "genS" => fixedBookStockGenerator R0

theorem fixedBookStockGenerator_push (v : D) :
    letI := standardCircleProductChartedSpace (Fin m)
    letI := standardCircleProductChartedSpace (Fin n)
    restrictionDerivative (D:=HR) (D':=HS) rho (genS v)=genB v := by
  letI := standardCircleProductChartedSpace (Fin m)
  letI := standardCircleProductChartedSpace (Fin n)
  have hF : rho∘expS v=expB v := funext
    (fixedBookStockExp_calibration Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v)
  have hD := mfderiv_comp (0 : ℝ)
    ((integralBasisCircleMap_contMDiff Gamma Z0 BZ).mdifferentiableAt (x:=expS v 0) (by simp))
    ((fixedBookStockExp_contMDiff R0 v).mdifferentiableAt (x:=(0:ℝ)) (by simp))
  rw [hF,fixedBookStockExp_zero] at hD
  exact (congrArg (fun L : ℝ→L[ℝ]HR↦L (1:ℝ)) hD).symm

include h0 hCompact hq hPrim hCharts in
theorem fixedBookStockGenerator_bijective :
    letI := standardCircleProductChartedSpace (Fin m)
    Function.Bijective genS := by
  letI := standardCircleProductChartedSpace (Fin m)
  letI := standardCircleProductChartedSpace (Fin n)
  have hR (k : Fin n) : RR k=((BZ) k).val := actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 BZ k
  let E := integralBasisCircleLieEquiv Gamma Z0 BZ R0 RR (fun i↦(h0 i).symm) hR
  have he : (E : HS→L[ℝ]HR)=restrictionDerivative (D:=HR) (D':=HS) rho :=
    integralBasisCircleLieEquiv_actual_derivative Gamma Z0 BZ R0 RR (fun i↦(h0 i).symm) hR
  have hG : genS=(E).symm∘genB := by
    funext v
    apply (E).injective
    exact (congrArg (fun L : HS→L[ℝ]HR↦L (genS v)) he).trans
      ((fixedBookStockGenerator_push Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts v).trans
        ((E).apply_symm_apply (genB v)).symm)
  rw [hG]
  exact (E).symm.bijective.comp
    (actualBookResidualNativeGenerator_bijective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)

/-- Pull the original native action back to the ACTUAL fixed stock
marking by the checked smooth monomial group equivalence. Same Q,
same symplectic form and same moment carrier in original D*. -/
def actualBookFixedStockAction :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := standardCircleProductChartedSpace (Fin m)
    SmoothAction HS TS HQ Q0 := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := IMQ
  letI := standardCircleProductChartedSpace (Fin m)
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductLieGroup (Fin m)
  letI := standardCircleProductLieGroup (Fin n)
  exact restrictedAction ps rho (integralBasisCircleMap_contMDiff Gamma Z0 BZ)
local notation "psiS" => actualBookFixedStockAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

def actualBookFixedStockMoment : Q0→HS→L[ℝ]ℝ := by
  letI := standardCircleProductChartedSpace (Fin m)
  letI := standardCircleProductChartedSpace (Fin n)
  exact restrictedMoment (D':=HS) muB rho
local notation "muS" => actualBookFixedStockMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualBookFixedStockMoment_calibration (b : Q0) (v : D) : muS b (genS v)=mu0 b v := by
  letI := standardCircleProductChartedSpace (Fin m)
  letI := standardCircleProductChartedSpace (Fin n)
  change muB b (restrictionDerivative (D:=HR) (D':=HS) rho (genS v))=_
  rw [fixedBookStockGenerator_push Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts]
  exact actualBookResidualNativeMoment_calibration Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b v

theorem actualBookFixedStockMoment_isMomentMap :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := IMQ
    letI := standardCircleProductChartedSpace (Fin m)
    letI := standardCircleProductLieGroup (Fin m)
    IsMomentMap psiS omegaB muS := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := IMQ
  letI := standardCircleProductChartedSpace (Fin m)
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductLieGroup (Fin m)
  letI := standardCircleProductLieGroup (Fin n)
  exact restricted_isMomentMap ps rho (integralBasisCircleMap_contMDiff Gamma Z0 BZ) omegaB muB
    (actualBookResidualNativeMoment_isMomentMap Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)

theorem actualBookFixedStockAction_isHamiltonian :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := IMQ
    letI := standardCircleProductChartedSpace (Fin m)
    letI := standardCircleProductLieGroup (Fin m)
    (psiS).IsHamiltonian omegaB := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := IMQ
  letI := standardCircleProductChartedSpace (Fin m)
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductLieGroup (Fin m)
  letI := standardCircleProductLieGroup (Fin n)
  exact ⟨restricted_symplectic ps rho (integralBasisCircleMap_contMDiff Gamma Z0 BZ) omegaB
    (actualBookResidualAction_isHamiltonian Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).1,
    muS,actualBookFixedStockMoment_isMomentMap Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts⟩

theorem actualBookFixedStockAction_injective :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := standardCircleProductChartedSpace (Fin m)
    Function.Injective (fun t : TS↦(psiS).action t) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := standardCircleProductChartedSpace (Fin m)
  have hR (k : Fin n) : RR k=((BZ) k).val := actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 BZ k
  exact (actualResidualTorusAction_injective Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts).comp
    (integralBasisCircleEquiv Gamma Z0 BZ R0 RR (fun i↦(h0 i).symm) hR).injective
end CannasHarness.Chapter29BookFixedStockAction
