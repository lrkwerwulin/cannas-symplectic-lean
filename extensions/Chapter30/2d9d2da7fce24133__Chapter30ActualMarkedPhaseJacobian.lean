import CannasHarness.Chapter30ActualMarkedTorusUnitHaar
import CannasHarness.Chapter30ActualCoareaBorelChangeOfVariables
import CannasHarness.Chapter30ActualOpenSmoothPartialInverse

/-! The actual marked period coordinates have the genuine
left-trivialized phase Jacobian one in the same coarea factor.
Their arbitrary point restrictions are true smooth charts.
There is no hidden 2π multiplying the dual moment clock. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Topology Filter MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseHaar
open Ch30ActualPhaseCoarea Ch30ActualNativeOrbitWindow Ch30NativeOpenInverse
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I]
local notation "V" => (I→ℝ)
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "ID" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "E" => (actualStockMarkedPhaseJet (I:=I))
local notation "φ" => (actualStockMarkedPhase (I:=I))
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local instance : LieGroup ID ∞ G := standardCircleProductLieGroup I

def actualStockPhaseMulSmooth :
    ContMDiff ((ID).prod (ID)) ID ∞ (fun p : G×G=>p.1*p.2) := contMDiff_mul ID ∞

local notation "hMul" => (actualStockPhaseMulSmooth (I:=I))

theorem actual_stock_marked_phase_smooth : ContMDiff ID ID ∞ φ :=
  (actualStockPeriodExp_native_smooth (K:=I)).comp (E).symm.toContinuousLinearMap.contDiff.contMDiff

theorem actual_stock_marked_phase_zero : φ 0 = (1:G) := by
  change actualStockPeriodExp ((E).symm 0)=1
  rw [map_zero,actualStockPeriodExp_zero]

theorem actual_stock_marked_phase_add (x y : D) : φ (x+y)=φ x*φ y := by
  change actualStockPeriodExp ((E).symm (x+y))=actualStockPeriodExp ((E).symm x)*actualStockPeriodExp ((E).symm y)
  rw [map_add,actualStockPeriodExp_add]

theorem actual_stock_marked_phase_jet_zero :
    HasMFDerivAt ID ID φ 0 (ContinuousLinearMap.id ℝ D) := by
  let L := E
  have h₁ : HasMFDerivAt ID IV (L.symm : D→V) 0 L.symm.toContinuousLinearMap :=
    L.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have h₂ : HasMFDerivAt IV ID actualStockPeriodExp (L.symm (0:D)) L.toContinuousLinearMap := by
    rw [map_zero]
    exact (actualStockPeriodExp_native_smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have h := h₂.comp (0:D) h₁
  have he : L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ D :=
    DFunLike.ext _ _ L.apply_symm_apply
  change HasMFDerivAt ID ID φ 0
    (L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap) at h
  rwa [he] at h

theorem actual_stock_marked_phase_jet (t : D) :
    HasMFDerivAt ID ID φ t (actualCoareaLeftPhaseJet hMul (φ t)).toContinuousLinearMap := by
  let T : D→D := (t+·)
  let L := actualNativeGroupLeftTranslation (φ t) hMul
  let J : D→L[ℝ]D := (actualCoareaLeftPhaseJet hMul (φ t)).toContinuousLinearMap
  have hT : HasMFDerivAt ID ID T 0 (ContinuousLinearMap.id ℝ D) := by
    have h : HasFDerivAt T (ContinuousLinearMap.id ℝ D) (0:D) := by
      have hh := (hasFDerivAt_const (𝕜:=ℝ) t (0:D)).add (hasFDerivAt_id (𝕜:=ℝ) (0:D))
      change HasFDerivAt T ((0 : D→L[ℝ]D)+ContinuousLinearMap.id ℝ D) 0 at hh
      simpa only [zero_add] using hh
    exact h.hasMFDerivAt
  have hL : HasMFDerivAt ID ID L (φ 0) J := by
    rw [actual_stock_marked_phase_zero]
    exact (L.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have he : φ∘T=L∘φ := funext fun z=>actual_stock_marked_phase_add t z
  have hA := (((actual_stock_marked_phase_smooth (I:=I)).mdifferentiableAt
    (x:=T 0) (by simp)).hasMFDerivAt.comp (0:D) hT).mfderiv
  have hB := (hL.comp (0:D) (actual_stock_marked_phase_jet_zero (I:=I))).mfderiv
  have h0 : T 0=t := add_zero t
  change (mfderiv ID ID (φ∘T) (0:D) : D→L[ℝ]D) =
    (mfderiv ID ID φ (T 0) : D→L[ℝ]D).comp (ContinuousLinearMap.id ℝ D) at hA
  change (mfderiv ID ID (L∘φ) (0:D) : D→L[ℝ]D) = J.comp (ContinuousLinearMap.id ℝ D) at hB
  rw [he,h0,ContinuousLinearMap.comp_id] at hA
  rw [ContinuousLinearMap.comp_id] at hB
  have hh : (mfderiv ID ID φ t : D→L[ℝ]D)=J := hA.symm.trans hB
  have hF : HasMFDerivAt ID ID φ t (mfderiv ID ID φ t : D→L[ℝ]D) :=
    ((actual_stock_marked_phase_smooth (I:=I)).mdifferentiableAt (by simp)).hasMFDerivAt
  show HasMFDerivAt ID ID φ t J
  exact hh ▸ hF

theorem actual_stock_marked_phase_unit_density_in_true_chart
    (P : PartialDiffeomorph 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,CircleProductModel I)
      (CircleProductModel I) (I→Circle) ∞)
    (hP : EqOn (P : D→G) φ P.source) (t : D) (ht : t∈P.source) :
    actualCoareaPhaseCoordinateDensity P hMul t = 1 := by
  have hE : (P : D→G)=ᶠ[𝓝 t] φ :=
    Filter.eventuallyEq_of_mem (P.open_source.mem_nhds ht) fun z hz=>hP hz
  let L := actualCoareaLeftPhaseJet hMul (P t)
  let A := actualCoareaChartPhaseJet P t ht
  have hA : A.toContinuousLinearMap = L.toContinuousLinearMap := by
    change (mfderiv ID ID (P:D→G) t : D→L[ℝ]D) =
      (actualCoareaLeftPhaseJet hMul (P t)).toContinuousLinearMap
    exact (hE.mfderiv_eq (I:=ID) (I':=ID)).trans
      (((actual_stock_marked_phase_jet t).mfderiv).trans
        (congrArg (fun x : G=>(actualCoareaLeftPhaseJet hMul x).toContinuousLinearMap) (hP ht).symm))
  have hId : A.trans L.symm = ContinuousLinearEquiv.refl ℝ D := by
    apply ContinuousLinearEquiv.ext
    funext z
    change L.symm (A z)=z
    have hz : A z=L z := DFunLike.congr_fun hA z
    exact (congrArg L.symm hz).trans (L.symm_apply_apply z)
  unfold actualCoareaPhaseCoordinateDensity
  rw [dif_pos ht]
  change ENNReal.ofReal |LinearMap.det (A.trans L.symm).toLinearEquiv.toLinearMap|=1
  rw [hId]
  change ENNReal.ofReal |LinearMap.det (LinearMap.id : D→ₗ[ℝ]D)|=1
  rw [LinearMap.det_id,abs_one,ENNReal.ofReal_one]

/-- One true local marked chart exists at each native parameter.
No chart, inverse, or phase volume is provided as a hypothesis. -/
theorem exists_actual_stock_marked_phase_unit_density_chart (t : D)
    (U : Set D) (hU : IsOpen U) (ht : t∈U) :
    ∃ P : PartialDiffeomorph ID ID D G ∞, t∈P.source ∧ P.source⊆U ∧
      EqOn (P : D→G) φ P.source ∧
      ∀ z∈P.source,actualCoareaPhaseCoordinateDensity P hMul z=1 := by
  obtain ⟨P,hP,hPU,hEq⟩ := exists_actual_native_open_partial_inverse φ hU ht
    actual_stock_marked_phase_smooth.contMDiffOn (actualCoareaLeftPhaseJet hMul (φ t))
    (actual_stock_marked_phase_jet t)
  exact ⟨P,hP,hPU,hEq,fun z hz=>actual_stock_marked_phase_unit_density_in_true_chart P hEq z hz⟩

#print axioms actual_stock_marked_phase_jet_zero
#print axioms actual_stock_marked_phase_jet
#print axioms actual_stock_marked_phase_unit_density_in_true_chart
#print axioms exists_actual_stock_marked_phase_unit_density_chart
end CannasHarness.Smooth.Ch30ActualPhaseHaar
