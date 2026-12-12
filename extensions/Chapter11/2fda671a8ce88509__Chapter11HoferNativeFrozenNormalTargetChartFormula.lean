import CannasHarness.Chapter11HoferNativeCompactRegularTargetChart

/-! An actual nonlinear boundary-coordinate map: freeze only the
complementary J-image direction at the center, never differentiate
the merely continuous field J. The real slice remains the real disk. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "Z" => P×P
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "F" => ℝ×E

def nativeHoferChartedHeightDisk (anchor : M) (ι : P→M) (height : ℝ) (p : P) : F :=
  (height,extChartAt IE anchor (ι p))

def nativeHoferFrozenNormalChart
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P) (v : Z) : F :=
  nativeHoferChartedHeightDisk anchor ι height (p+v.1)+
    nativeHoferChartedCylindricalJ α R J anchor (ι p)
      (nativeHoferChartDiskDerivative (E:=E) anchor ι height p v.2)

theorem native_hofer_charted_height_disk_contDiffOn
    (anchor : M) (ι : P→M) (height : ℝ) {U : Set P}
    (hι : ContMDiffOn IP IE ∞ ι U) (hMaps : MapsTo ι U (extChartAt IE anchor).source) :
    ContDiffOn ℝ ∞ (nativeHoferChartedHeightDisk (E:=E) anchor ι height) U := by
  have hc : ContMDiffOn IE IE ∞ (extChartAt IE anchor) (chartAt E anchor).source := contMDiffOn_extChartAt
  have hm : MapsTo ι U (chartAt E anchor).source := by simpa only [extChartAt_source] using hMaps
  exact contDiffOn_const.prodMk (hc.comp hι hm).contDiffOn

theorem native_hofer_frozen_normal_chart_slice
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) (p s : P) :
    nativeHoferFrozenNormalChart α R J anchor ι height p (s,0)=
      nativeHoferChartedHeightDisk (E:=E) anchor ι height (p+s) := by
  unfold nativeHoferFrozenNormalChart
  simp only [map_zero,add_zero]

theorem native_hofer_frozen_normal_chart_hasFDerivAt
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P) (v : Z)
    (h : DifferentiableAt ℝ (nativeHoferChartedHeightDisk (E:=E) anchor ι height) (p+v.1)) :
    HasFDerivAt (nativeHoferFrozenNormalChart α R J anchor ι height p)
      ((nativeHoferChartDiskDerivative (E:=E) anchor ι height (p+v.1)).coprod
        ((nativeHoferChartedCylindricalJ α R J anchor (ι p)).comp
          (nativeHoferChartDiskDerivative (E:=E) anchor ι height p))) v := by
  let B := (nativeHoferChartedCylindricalJ α R J anchor (ι p)).comp
    (nativeHoferChartDiskDerivative (E:=E) anchor ι height p)
  let L := nativeHoferChartDiskDerivative (E:=E) anchor ι height (p+v.1)
  have hz : HasFDerivAt (fun w : Z=>p+w.1) (ContinuousLinearMap.fst ℝ P P) v :=
    (ContinuousLinearMap.fst ℝ P P).hasFDerivAt.const_add p
  have hL : HasFDerivAt (nativeHoferChartedHeightDisk (E:=E) anchor ι height) L (p+v.1) := h.hasFDerivAt
  have hd := (hL.comp v hz).add ((B.comp (ContinuousLinearMap.snd ℝ P P)).hasFDerivAt (x:=v))
  rw [ContinuousLinearMap.comp_fst_add_comp_snd] at hd
  exact hd

theorem native_hofer_frozen_normal_chart_contDiffAt
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P) (v : Z)
    (h : ContDiffAt ℝ ∞ (nativeHoferChartedHeightDisk (E:=E) anchor ι height) (p+v.1)) :
    ContDiffAt ℝ ∞ (nativeHoferFrozenNormalChart α R J anchor ι height p) v := by
  let B := (nativeHoferChartedCylindricalJ α R J anchor (ι p)).comp
    (nativeHoferChartDiskDerivative (E:=E) anchor ι height p)
  have hz : ContDiffAt ℝ ∞ (fun w : Z=>p+w.1) v :=
    (contDiff_const.add (ContinuousLinearMap.fst ℝ P P).contDiff).contDiffAt
  exact (h.comp v hz).add (B.comp (ContinuousLinearMap.snd ℝ P P)).contDiff.contDiffAt

theorem native_hofer_frozen_normal_chart_center_derivative
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P)
    (h : DifferentiableAt ℝ (nativeHoferChartedHeightDisk (E:=E) anchor ι height) p) :
    fderiv ℝ (nativeHoferFrozenNormalChart α R J anchor ι height p) 0 =
      nativeHoferChartAdaptedMatrix α R J anchor ι height p := by
  have h0 : DifferentiableAt ℝ (nativeHoferChartedHeightDisk (E:=E) anchor ι height) (p+(0:Z).1) := by
    simpa only [Prod.fst_zero,add_zero] using h
  have hD := (native_hofer_frozen_normal_chart_hasFDerivAt α R J anchor ι height p 0 h0).fderiv
  simpa only [Prod.fst_zero,add_zero,nativeHoferChartAdaptedMatrix] using hD

theorem native_hofer_frozen_normal_chart_derivative_remainder
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P) (v : Z)
    (h : DifferentiableAt ℝ (nativeHoferChartedHeightDisk (E:=E) anchor ι height) (p+v.1)) :
    ‖fderiv ℝ (nativeHoferFrozenNormalChart α R J anchor ι height p) v -
      nativeHoferChartAdaptedMatrix α R J anchor ι height p‖≤
    ‖nativeHoferChartDiskDerivative (E:=E) anchor ι height (p+v.1) -
      nativeHoferChartDiskDerivative (E:=E) anchor ι height p‖ := by
  let L := nativeHoferChartDiskDerivative (E:=E) anchor ι height (p+v.1)
  let L₀ := nativeHoferChartDiskDerivative (E:=E) anchor ι height p
  let B := (nativeHoferChartedCylindricalJ α R J anchor (ι p)).comp L₀
  have hD := (native_hofer_frozen_normal_chart_hasFDerivAt α R J anchor ι height p v h).fderiv
  rw [hD]
  change ‖L.coprod B-L₀.coprod B‖≤‖L-L₀‖
  have hEq : L.coprod B-L₀.coprod B=(L-L₀).comp (ContinuousLinearMap.fst ℝ P P) := by
    apply ContinuousLinearMap.ext
    intro z
    change L z.1+B z.2-(L₀ z.1+B z.2)=L z.1-L₀ z.1
    abel
  rw [hEq]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  exact ((L-L₀).le_opNorm z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _))

#print axioms native_hofer_charted_height_disk_contDiffOn
#print axioms native_hofer_frozen_normal_chart_hasFDerivAt
#print axioms native_hofer_frozen_normal_chart_center_derivative
#print axioms native_hofer_frozen_normal_chart_derivative_remainder
end CannasHarness.Smooth.Ch11HoferNativeBoundary
