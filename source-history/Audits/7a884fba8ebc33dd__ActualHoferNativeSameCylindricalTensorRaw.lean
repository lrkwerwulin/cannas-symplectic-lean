import CannasHarness.Chapter11HoferNativeSameCylindricalJAlignedReflection

/-! Independent audit of the actual original cylindrical J block and
of the exact (not only sufficient) horizontal smoothness hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Manifold
open scoped ContDiff Manifold
namespace ActualHoferNativeSameCylindricalTensorRaw
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferNativeBoundary

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "F" => ℝ×E

theorem actual_block_and_exact_smoothness
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (J : M→E→L[ℝ]E) (anchor : M) :
    let C := nativeHoferAmbientCoordinateJ α R J anchor
    let T := (extChartAt IE anchor).target
    let a := nativeHoferChartCovector α anchor
    let r := nativeHoferChartReeb R anchor
    let B := nativeHoferChartHorizontalAction α R J anchor
    let G := nativeHoferTargetExit (E:=E) anchor
    ContDiffOn ℝ ∞ a T ∧ ContDiffOn ℝ ∞ r T ∧
    (∀ h : ℝ,∀ y∈T,∀ s : ℝ,∀ v : E,C (h,y) (s,v)=(-a y v,s • r y+B y v)) ∧
    (ContDiffOn ℝ ∞ C G.source ↔ ContDiffOn ℝ ∞ B T) := by
  let C := nativeHoferAmbientCoordinateJ α R J anchor
  let T := (extChartAt IE anchor).target
  let a := nativeHoferChartCovector α anchor
  let r := nativeHoferChartReeb R anchor
  let B := nativeHoferChartHorizontalAction α R J anchor
  let G := nativeHoferTargetExit (E:=E) anchor
  have hBlock (h : ℝ) (y : E) (hy : y∈T) (s : ℝ) (v : E) :
      C (h,y) (s,v)=(-a y v,s • r y+B y v) := by
    change nativeHoferAmbientCoordinateJ α R J anchor (h,y) (s,v)=_
    rw [actual_native_hofer_ambient_J_equals_horizontal_block α R J anchor (h,y) ⟨mem_univ _,hy⟩]
    rfl
  refine ⟨actual_native_hofer_chart_covector_contDiffOn α hα anchor,
    actual_native_hofer_chart_Reeb_contDiffOn R anchor,hBlock,?_⟩
  change ContDiffOn ℝ ∞ C G.source ↔ ContDiffOn ℝ ∞ B T
  refine ⟨?_,actual_native_hofer_cylindrical_J_smooth_of_horizontal_action α hα R J anchor⟩
  intro hC
  let I : E→L[ℝ]F := ContinuousLinearMap.inr ℝ ℝ E
  let S : F→L[ℝ]E := ContinuousLinearMap.snd ℝ ℝ E
  have hMaps : MapsTo I T G.source := fun _ hy=>⟨mem_univ _,hy⟩
  have h := (contDiffOn_const (c:=S)).clm_comp
    ((hC.comp I.contDiff.contDiffOn hMaps).clm_comp (contDiffOn_const (c:=I)))
  refine h.congr ?_
  intro y hy
  apply ContinuousLinearMap.ext
  intro v
  change B y v=(C (0,y) (0,v)).2
  rw [hBlock 0 y hy 0 v]
  change B y v=(0:ℝ) • r y+B y v
  rw [zero_smul,zero_add]

#check actual_native_hofer_same_cylindrical_J_smooth_aligned_reflection
#print axioms actual_block_and_exact_smoothness
end ActualHoferNativeSameCylindricalTensorRaw
