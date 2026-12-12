import CannasHarness.Chapter11HoferNativeCompactAdaptedInverse
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Actual transport into one fixed legitimate target chart. Only
charted coefficients are used for continuity of tangent matrices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "F" => ℝ×E

def nativeHoferTargetDChart (anchor p : M) : E→L[ℝ]E :=
  mfderiv IE IE (extChartAt IE anchor) p

def nativeHoferTargetChartProduct (anchor p : M) : F→L[ℝ]F :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (nativeHoferTargetDChart (E:=E) anchor p)

def nativeHoferTargetChartInverseProduct (anchor p : M) : F→L[ℝ]F :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (nativeHoferTargetDChart (E:=E) anchor p).inverse

theorem actual_native_hofer_chart_product_left_inverse (anchor p : M)
    (hp : p∈(extChartAt IE anchor).source) :
    LeftInverse (nativeHoferTargetChartInverseProduct (E:=E) anchor p)
      (nativeHoferTargetChartProduct (E:=E) anchor p) := by
  have hD : (nativeHoferTargetDChart (E:=E) anchor p).IsInvertible :=
    isInvertible_mfderiv_extChartAt hp
  intro v
  exact Prod.ext rfl (hD.inverse_apply_self v.2)

theorem actual_native_hofer_chart_product_right_inverse (anchor p : M)
    (hp : p∈(extChartAt IE anchor).source) :
    RightInverse (nativeHoferTargetChartInverseProduct (E:=E) anchor p)
      (nativeHoferTargetChartProduct (E:=E) anchor p) := by
  have hD : (nativeHoferTargetDChart (E:=E) anchor p).IsInvertible :=
    isInvertible_mfderiv_extChartAt hp
  intro v
  exact Prod.ext rfl (hD.self_apply_inverse v.2)

def nativeHoferChartedCylindricalJ (α : Form E M 1) (R : SmoothVectorField E M)
    (J : M→E→L[ℝ]E) (anchor p : M) : F→L[ℝ]F :=
  (nativeHoferTargetChartProduct (E:=E) anchor p).comp
    ((nativeCylindricalJAt α R J p).comp (nativeHoferTargetChartInverseProduct (E:=E) anchor p))

theorem actual_native_hofer_chart_conjugates_cylinder_J
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E) (anchor p : M)
    (hp : p∈(extChartAt IE anchor).source) (w : F) :
    nativeHoferChartedCylindricalJ α R J anchor p (nativeHoferTargetChartProduct (E:=E) anchor p w)=
      nativeHoferTargetChartProduct (E:=E) anchor p (nativeCylindricalJAt α R J p w) := by
  unfold nativeHoferChartedCylindricalJ
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      actual_native_hofer_chart_product_left_inverse anchor p hp w]

def nativeHoferChartDiskDerivative (anchor : M) (ι : P→M) (height : ℝ) (p : P) : P→L[ℝ]F :=
  fderiv ℝ (fun x : P=>(height,extChartAt IE anchor (ι x))) p

theorem actual_native_hofer_chart_disk_derivative (anchor : M) (ι : P→M) (height : ℝ) (p w : P)
    (hp : ι p∈(extChartAt IE anchor).source) (hι : MDifferentiableAt IP IE ι p) :
    nativeHoferChartDiskDerivative (E:=E) anchor ι height p w=
      nativeHoferTargetChartProduct (E:=E) anchor (ι p)
        (mfderiv IP (ModelWithCorners.prod IR IE) (nativeHeightDiskLift ι height) p w) := by
  have hp' : ι p∈(chartAt E anchor).source := by simpa only [extChartAt_source] using hp
  let c := (extChartAt IE anchor : M→E)
  let D := (nativeHoferTargetDChart (E:=E) anchor (ι p)).comp (nativeCharacteristicDiskDerivative (E:=E) ι p)
  have hC : HasMFDerivAt IE IE c (ι p) (nativeHoferTargetDChart (E:=E) anchor (ι p)) :=
    (mdifferentiableAt_extChartAt (I:=IE) hp').hasMFDerivAt
  have hComp : HasFDerivAt (c∘ι) D p := (hC.comp p hι.hasMFDerivAt).hasFDerivAt
  have hPair : HasFDerivAt (fun x : P=>(height,c (ι x))) ((0 : P→L[ℝ]ℝ).prod D) p :=
    (hasFDerivAt_const height p).prodMk hComp
  have hh : nativeHoferChartDiskDerivative (E:=E) anchor ι height p=
    (0 : P→L[ℝ]ℝ).prod D := hPair.fderiv
  rw [hh,native_height_disk_lift_actual_derivative ι height p w hι]
  rfl

theorem actual_native_hofer_chart_disk_derivative_continuousOn
    (anchor : M) (ι : P→M) (height : ℝ) {U : Set P} (hU : IsOpen U)
    (hι : ContMDiffOn IP IE ∞ ι U) (hMaps : MapsTo ι U (extChartAt IE anchor).source) :
    ContinuousOn (nativeHoferChartDiskDerivative (E:=E) anchor ι height) U := by
  have hc : ContMDiffOn IE IE ∞ (extChartAt IE anchor) (chartAt E anchor).source := contMDiffOn_extChartAt
  have hm : MapsTo ι U (chartAt E anchor).source := by simpa only [extChartAt_source] using hMaps
  have hComp := (hc.comp hι hm).contDiffOn
  have hF : ContDiffOn ℝ ∞ (fun x : P=>(height,extChartAt IE anchor (ι x))) U :=
    contDiffOn_const.prodMk hComp
  exact hF.continuousOn_fderiv_of_isOpen hU (by simp)

#print axioms actual_native_hofer_chart_product_left_inverse
#print axioms actual_native_hofer_chart_product_right_inverse
#print axioms actual_native_hofer_chart_conjugates_cylinder_J
#print axioms actual_native_hofer_chart_disk_derivative
#print axioms actual_native_hofer_chart_disk_derivative_continuousOn
end CannasHarness.Smooth.Ch11HoferNativeBoundary
