import CannasHarness.Chapter29ActualCanonicalMixedPivotWindows
import CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor
import CannasHarness.Chapter29ActualBoundaryPivotSymplectic
import CannasHarness.Chapter28ActualNativeLocalFormTransport
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualCanonicalMixedChartForm
open CannasHarness.Chapter29ActualCanonicalMixedPivotWindows
open CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor
open CannasHarness.Chapter28ActualBookStockPolarSignedJet
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter29ActualBoundaryPivotSymplectic
open CannasHarness.Chapter29BookResidualNormalization
open CannasHarness.Chapter28ActualNativeLocalFormTransport
open CannasHarness.Smooth
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotGauge
open CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse
open CannasHarness.Chapter29ActualBoundaryPivotQuotientChart
open CannasHarness.Chapter29ActualBoundaryPivotSmoothSection
open CannasHarness.Chapter29ActualBoundarySmoothGaugeRead
open CannasHarness.Chapter29ActualBoundaryPivotDiffeomorph
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter28ActualNativePatchWindow
open CannasHarness.Chapter28ActualCoordinateReindexWindows
open CannasHarness.Chapter28ActualNativeMixedPatchFromComplex
open CannasHarness.Chapter28ActualBookFiniteMixedPolar
open CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph
open CannasHarness.Chapter28ActualUniformMixedOrbitWindow
open CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
variable {D I : Type 0} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
  {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
local notation "X0" => Fin n→ℂ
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
local notation "levWindow" => actualBoundaryLevelWindow Gamma normal bounds P S B
local notation "O" => actualBoundaryAmbientNonzeroWindow Gamma normal bounds P S B
local notation "V" => actualBoundaryQuotientWindow Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "WC" => actualBoundaryPivotComplexOpens Gamma normal bounds Z0 R0 h0 P S B
local notation "VQ" => actualBoundaryPivotQuotientOpens Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "readQ" => actualBoundaryQuotientRead Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "Echart" => actualBoundaryPivotQuotientHomeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B

local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "Aq" => (actualBoundaryPivotQuotientDiffeomorph Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B)

local notation "A" => actualCanonicalActivePivotIndices Gamma normal bounds P S B
local notation "Kₐ" => ↥A
local notation "K𝒻" => ↥(Aᶜ : Set (Fin n))
local instance activePivotFiniteType : Fintype Kₐ := Fintype.ofFinite _
local instance freePivotFiniteType : Fintype K𝒻 := Fintype.ofFinite _
local notation "Cₘ" => ((Kₐ⊕K𝒻)→ℂ)
local notation "Sₘ" => StockMixedCell Kₐ K𝒻
local notation "Hₘ" => ((K𝒻→ℝ)×(Kₐ→ℂ))
local notation "Vₘ" => (CircleProductModel K𝒻×Hₘ)
local notation "Iₘ" => (𝓘(ℝ,CircleProductModel K𝒻).prod 𝓘(ℝ,Hₘ))
local instance freeStockAtlas : ChartedSpace (CircleProductModel K𝒻) (K𝒻→Circle) :=
  standardCircleProductChartedSpace K𝒻
local notation "splt" => actualCanonicalPivotSplit Gamma normal bounds P S B
local notation "bc" => actualCanonicalMixedFreeBounds Gamma normal bounds P S B
local notation "L" => actualComplexCoordinateReindex (splt).symm
local notation "ReW" => actualLinearImageOpen L WC
local notation "OC" => bookMixedPolarComplexDomain (I:=Kₐ) (J:=K𝒻)
local notation "OS" => bookMixedPolarFreeDomain (I:=Kₐ) bc
local notation "ePolar" => bookMixedPolarDiffeomorph (I:=Kₐ) bc
local notation "pivotSplitQuotient" => actualCanonicalReindexedPivotDiffeomorph Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts B
local notation "UMₘ" => actualCanonicalMixedModelOpen Gamma normal bounds Z0 R0 h0 P S B
local notation "Eₘ" => actualCanonicalMixedChart Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B
local notation "IMQ" => actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "OmegaQ" => actualBookReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "qMap" => (pi0 ∘ (fun w : WC↦actualBoundaryPivotZeroSection Gamma normal bounds Z0 R0 h0 P S B w))

/-- Full all-tangent pullback identity for the ACTUAL original reduced
book form by its true mixed chart, at any actual free momentum and at
all collapsed coordinates. No model-form witness is imposed. -/
theorem actualCanonicalMixedChart_book_form_eval (x : UMₘ) (u v : Vₘ) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := IMQ
    Form.eval₂ (OmegaQ).form (Eₘ x).val
      (mfderiv Iₘ 𝓘(ℝ,HQ) (fun x : UMₘ↦(Eₘ x).val) x u)
      (mfderiv Iₘ 𝓘(ℝ,HQ) (fun x : UMₘ↦(Eₘ x).val) x v) =
    (∑i : Kₐ,(2*Real.pi)⁻¹*complexCoordinateArea (u.2.2 i) (v.2.2 i))+
      (∑j : K𝒻,(bookStockCircleAngleJet (x.val.1 j) (bookMixedPolarPairJet j x.val u).1*v.2.1 j-
        u.2.1 j*bookStockCircleAngleJet (x.val.1 j) (bookMixedPolarPairJet j x.val v).1)) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := IMQ
  let R : UMₘ→VQ := Opens.inclusion
    (actualPatchWindow_le (IM:=𝓘(ℝ,HQ)) (INM:=𝓘(ℝ,Cₘ)) pivotSplitQuotient OC) ∘ Eₘ
  let C : UMₘ→WC := Aq ∘ R
  let f : UMₘ→Q0 := fun z↦(Eₘ z).val
  let jC : WC→X0 := Subtype.val
  let jS : UMₘ→Sₘ := Subtype.val
  let pol : Sₘ→Cₘ := actualBookMixedPolarWrite bc
  have hR : ContMDiff Iₘ 𝓘(ℝ,HQ) ∞ R :=
    (contMDiff_inclusion (actualPatchWindow_le (IM:=𝓘(ℝ,HQ)) (INM:=𝓘(ℝ,Cₘ))
      pivotSplitQuotient OC)).comp (Eₘ).contMDiff
  have hC : ContMDiff Iₘ 𝓘(ℝ,X0) ∞ C := (Aq).contMDiff.comp hR
  have hQ : ContMDiff 𝓘(ℝ,X0) 𝓘(ℝ,HQ) ∞ qMap :=
    actualBoundaryPivotSectionToQuotient_contMDiff Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts B
  have hF : qMap ∘ C=f := by
    funext z
    exact congrArg Subtype.val ((Aq).symm_apply_apply (R z))
  have hEq : L ∘ jC ∘ C=pol ∘ jS := funext
    (actualCanonicalMixedChart_pivot_readout Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts B)
  let dC : Vₘ→L[ℝ]X0 := mfderiv Iₘ 𝓘(ℝ,X0) C x
  let dQ : X0→L[ℝ]HQ := mfderiv 𝓘(ℝ,X0) 𝓘(ℝ,HQ) qMap (C x)
  have hFjet : (mfderiv Iₘ 𝓘(ℝ,HQ) f x : Vₘ→L[ℝ]HQ)=dQ.comp dC := by
    rw [←hF]
    exact mfderiv_comp x (hQ.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp))
  have hx : ∀j : K𝒻,x.val.2.1 j<bc j :=
    (Opens.inclusion (actualPatchWindow_le (IM:=Iₘ) (INM:=𝓘(ℝ,Cₘ)) ePolar ReW) x : OS).property
  let y : OS := ⟨x.val,hx⟩
  have hPolC : ContMDiffAt Iₘ 𝓘(ℝ,Cₘ) ∞ pol x.val := by
    have h := ((contMDiff_subtype_val (I:=𝓘(ℝ,Cₘ)) (U:=OC)).comp
      (bookMixedPolarWrite_smooth (I:=Kₐ) bc)).contMDiffAt (x:=y)
    exact (contMDiffAt_subtype_iff (x:=y) (f:=pol)).mp h
  have hSjet : (mfderiv Iₘ Iₘ jS x : Vₘ→L[ℝ]Vₘ)=ContinuousLinearMap.id ℝ Vₘ := by
    letI : ChartedSpace Vₘ Sₘ :=
      inferInstanceAs (ChartedSpace (ModelProd (CircleProductModel K𝒻) Hₘ) Sₘ)
    have h := actualNativeOpenSubtype_mfderiv (E:=Vₘ) (M:=Sₘ) UMₘ x
    rwa [modelWithCornersSelf_prod] at h
  have hCjet : (mfderiv Iₘ 𝓘(ℝ,X0) (jC ∘ C) x : Vₘ→L[ℝ]X0)=dC := by
    have hf : ContMDiff 𝓘(ℝ,X0) 𝓘(ℝ,X0) ∞ jC := contMDiff_subtype_val
    have h := mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp))
    change (mfderiv Iₘ 𝓘(ℝ,X0) (jC ∘ C) x : Vₘ→L[ℝ]X0) =
      (mfderiv 𝓘(ℝ,X0) 𝓘(ℝ,X0) jC (C x) : X0→L[ℝ]X0).comp dC at h
    rw [actualNativeOpenSubtype_mfderiv WC (C x)] at h
    exact h.trans (ContinuousLinearMap.id_comp dC)
  let LC : X0→L[ℝ]Cₘ := (L).toContinuousLinearMap
  have hLjet : (mfderiv Iₘ 𝓘(ℝ,Cₘ) (L ∘ jC ∘ C) x : Vₘ→L[ℝ]Cₘ)=LC.comp dC := by
    have hL : HasMFDerivAt 𝓘(ℝ,X0) 𝓘(ℝ,Cₘ) LC ((jC∘C) x) LC :=
      LC.hasFDerivAt.hasMFDerivAt
    have h := mfderiv_comp x hL.mdifferentiableAt
      (((contMDiff_subtype_val (I:=𝓘(ℝ,X0)) (U:=WC)).comp hC).mdifferentiableAt (by simp))
    rwa [hL.mfderiv,hCjet] at h
  let dP : Vₘ→L[ℝ]Cₘ := mfderiv Iₘ 𝓘(ℝ,Cₘ) pol x.val
  have hPJ : (mfderiv Iₘ 𝓘(ℝ,Cₘ) (pol ∘ jS) x : Vₘ→L[ℝ]Cₘ)=dP := by
    have hf : ContMDiff Iₘ Iₘ ∞ jS := contMDiff_subtype_val
    have h := mfderiv_comp x (hPolC.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    change (mfderiv Iₘ 𝓘(ℝ,Cₘ) (pol ∘ jS) x : Vₘ→L[ℝ]Cₘ) =
      dP.comp (mfderiv Iₘ Iₘ jS x : Vₘ→L[ℝ]Vₘ) at h
    rw [hSjet] at h
    exact h.trans (ContinuousLinearMap.comp_id dP)
  have hD : LC.comp dC=dP := by
    rw [←hLjet,hEq,hPJ]
  have he₀ : qMap (C x)=f x := congrFun hF x
  have hBook := actualBoundaryPivotBookForm_eval Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    B (C x) (dC u) (dC v)
  have hRight : Form.eval₂ (Form.pullback (E:=X0) (F:=X0) jC (actualPivotStandardTupleForm n))
      (C x) (dC u) (dC v) = complexEuclideanSymplecticTensor (dC u) (dC v) := by
    change (Form.pullback (E:=X0) (F:=X0) (Subtype.val : WC→X0)
      (actualPivotStandardTupleForm n) (C x)) ![dC u,dC v] = _
    rw [actualNativeForm_openSubtype_pullback WC (C x)]
    exact actualPivotStandardTupleForm_eval n (C x).val (dC u) (dC v)
  change Form.eval₂ (Form.pullback qMap (OmegaQ).form) (C x) (dC u) (dC v) =
    (2*Real.pi)⁻¹ * Form.eval₂ (Form.pullback (E:=X0) (F:=X0) jC (actualPivotStandardTupleForm n))
      (C x) (dC u) (dC v) at hBook
  rw [hRight] at hBook
  change (OmegaQ).form (qMap (C x)) (fun k↦dQ (![dC u,dC v] k)) =
    (2*Real.pi)⁻¹ * complexEuclideanSymplecticTensor (dC u) (dC v) at hBook
  have hv : (fun k↦dQ (![dC u,dC v] k))=![dQ (dC u),dQ (dC v)] := by
    funext k
    fin_cases k <;> rfl
  rw [he₀,hv] at hBook
  have hArea : complexEuclideanSymplecticTensor (dC u) (dC v)=
      complexEuclideanSymplecticTensor (dP u) (dP v) := by
    rw [←(actualComplexCoordinateReindex_tensor (splt).symm (dC u) (dC v))]
    have hu := congrArg (fun T : Vₘ→L[ℝ]Cₘ↦T u) hD
    have hv := congrArg (fun T : Vₘ→L[ℝ]Cₘ↦T v) hD
    exact congrArg₂ complexEuclideanSymplecticTensor hu hv
  change Form.eval₂ (OmegaQ).form (f x)
    (mfderiv Iₘ 𝓘(ℝ,HQ) f x u) (mfderiv Iₘ 𝓘(ℝ,HQ) f x v)=_
  rw [hFjet]
  exact hBook.trans ((congrArg (fun s : ℝ↦(2*Real.pi)⁻¹*s) hArea).trans
    (bookMixedPolarWrite_full_signed_tensor bc x.val hx u v))

end CannasHarness.Chapter29ActualCanonicalMixedChartForm
