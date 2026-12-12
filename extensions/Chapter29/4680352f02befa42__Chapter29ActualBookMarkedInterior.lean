import CannasHarness.Chapter29ActualBookMarkedDualCoordinates
import CannasHarness.Chapter29ActualInteriorMomentSection
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace Function
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualBookMarkedInterior
open CannasHarness.Chapter29ActualInteriorMomentSection
open CannasHarness.Chapter29ActualBookMarkedDualCoordinates
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29StandardCircleProductManifold
variable {D I : Type 0} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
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
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "Tdual" => actualBookMarkedDualCoordinates R0
local notation "νBook" => ((Tdual : (D→L[ℝ]ℝ)→(Fin m→ℝ)) ∘ muQ)
local notation "Iᴺ" => 𝓘(ℝ,HQ)
local notation "Vₛ" => (Fin m→ℝ)
local notation "Poly" => ((Tdual) '' P)
local notation "sQ" => actualInteriorMomentSection Gamma normal bounds Z0 P S

theorem actualCanonicalBookCoordinateMoment_smooth :
    letI := CSQ
    ContMDiff Iᴺ 𝓘(ℝ,Vₛ) ∞ νBook := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact (Tdual).contDiff.contMDiff.comp (actualOriginalResidualMoment_contMDiff Gamma normal bounds
    Z0 R0 h0 P S hCompact q hq hPrim hCharts)

local notation "hν" => actualCanonicalBookCoordinateMoment_smooth Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts

theorem actualCanonicalBookCoordinateMoment_image : range νBook=Poly := by
  exact (range_comp (Tdual) muQ).trans
    (congrArg (fun U : Set (D→L[ℝ]ℝ)↦(Tdual) '' U)
      (actualOriginalResidualMoment_image Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts))

theorem actualCanonicalBookMarkedInterior_submersion (v : Vₛ) (hv : v∈interior Poly) :
    letI := CSQ
    ∃ x : Q0,νBook x=v ∧
      Surjective (mfderiv Iᴺ 𝓘(ℝ,Vₛ) νBook x : HQ→L[ℝ]Vₛ) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  have hInt : (Tdual) '' interior P=interior Poly := (Tdual).toHomeomorph.image_interior P
  have hvi : (Tdual).symm v∈interior P := by
    obtain ⟨u,hu,rfl⟩ := hInt.symm ▸ hv
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  let p : (⟨interior P,isOpen_interior⟩ : Opens (D→L[ℝ]ℝ)) := ⟨(Tdual).symm v,hvi⟩
  have hR := actualInteriorMomentSection_rightInverse Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts p
  have hμx : νBook (sQ p)=v :=
    (congrArg (Tdual) hR).trans ((Tdual).apply_symm_apply v)
  refine ⟨sQ p,hμx,?_⟩
  have hSig := actualInteriorMomentSection_native_submersion Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts p
  have hD := mfderiv_comp (sQ p)
    (((Tdual) : (D→L[ℝ]ℝ)→L[ℝ]Vₛ).hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
    ((actualOriginalResidualMoment_contMDiff Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts).mdifferentiableAt (by simp))
  change (mfderiv Iᴺ 𝓘(ℝ,Vₛ) νBook (sQ p) : HQ→L[ℝ]Vₛ)=
    (mfderiv 𝓘(ℝ,D→L[ℝ]ℝ) 𝓘(ℝ,Vₛ) (Tdual : (D→L[ℝ]ℝ)→Vₛ) (muQ (sQ p)) :
      (D→L[ℝ]ℝ)→L[ℝ]Vₛ).comp
      (mfderiv Iᴺ 𝓘(ℝ,D→L[ℝ]ℝ) muQ (sQ p) : HQ→L[ℝ](D→L[ℝ]ℝ)) at hD
  let C0 := D→L[ℝ]ℝ
  let L : C0→L[ℝ]Vₛ := (Tdual)
  let B : HQ→L[ℝ]C0 := mfderiv Iᴺ 𝓘(ℝ,C0) muQ (sQ p)
  have hLin : (mfderiv 𝓘(ℝ,C0) 𝓘(ℝ,Vₛ) (Tdual : C0→Vₛ) (muQ (sQ p)) : C0→L[ℝ]Vₛ)=L := by
    have hC : HasFDerivAt (Tdual : C0→Vₛ) L (muQ (sQ p)) := L.hasFDerivAt
    exact hC.hasMFDerivAt.mfderiv
  have hTotal : (mfderiv Iᴺ 𝓘(ℝ,Vₛ) νBook (sQ p) : HQ→L[ℝ]Vₛ)=L.comp B :=
    hD.trans (congrArg (fun J : C0→L[ℝ]Vₛ↦J.comp B) hLin)
  intro z
  obtain ⟨a,ha⟩ := (Tdual).surjective z
  obtain ⟨w,hw⟩ := hSig a
  refine ⟨w,?_⟩
  exact (congrArg (fun J : HQ→L[ℝ]Vₛ↦J w) hTotal).trans
    ((congrArg (Tdual) hw).trans ha)

end CannasHarness.Chapter29ActualBookMarkedInterior
