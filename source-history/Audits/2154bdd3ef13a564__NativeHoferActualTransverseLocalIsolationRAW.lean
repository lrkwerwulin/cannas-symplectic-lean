import CannasHarness.Chapter11HoferNativeActualCommonTargetDifference
import CannasHarness.Chapter11HoferNativeBishopRescaledFamily

/-! Independent literal original round-disk check. The supplied
two actual immersed transverse rows are restricted to their
real open interiors without assuming a ready local inverse. -/
set_option autoImplicit false
set_option warningAsError true
open Set Function Manifold
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeDisk
open CannasHarness.Smooth.Ch11HoferNativeBubble
open CannasHarness.Smooth.Ch11HoferNativeBoundary
open CannasHarness.Smooth.Ch11HoferCharacteristicDisk
open CannasHarness.Smooth.Ch11HoferNativeIntersection
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => ModelWithCorners.prod IR IE
variable {α : Form E M 1} {R : SmoothVectorField E M} {J : M→E→L[ℝ]E}
variable {r : ℝ} {ι κ : P→M} {K L : Set P}

theorem rawHoferActualTwoRoundDiskTransverseIntersectionIsolated
    (hDim : Module.finrank ℝ E=3)
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K)
    (G : NativeFixedCharacteristicBishopFamily α R J r κ L) (n m : ℕ)
    (x y : P) (hx : x∈nativeHoferRoundDisk r) (hy : y∈nativeHoferRoundDisk r)
    (hSame : (F.height n x,F.projection n x)=(G.height m y,G.projection m y))
    (hI : Injective (mfderiv IP IV (fun w=>(F.height n w,F.projection n w)) x))
    (hJ : Injective (mfderiv IP IV (fun w=>(G.height m w,G.projection m w)) y))
    (hTr : Disjoint (mfderiv IP IV (fun w=>(F.height n w,F.projection n w)) x).toLinearMap.range
      (mfderiv IP IV (fun w=>(G.height m w,G.projection m w)) y).toLinearMap.range) :
    ∃ U : Set (P×P),IsOpen U ∧ (x,y)∈U ∧
      U⊆nativeHoferRoundDisk r×ˢnativeHoferRoundDisk r ∧
      ∀ q∈U, (F.height n q.1,F.projection n q.1)=(G.height m q.2,G.projection m q.2)↔q=(x,y) := by
  have hS := native_hofer_round_disk_isOpen r
  have hF := (native_hofer_round_disk_subset_closed r).trans (F.roundClosed_subset n)
  have hG := (native_hofer_round_disk_subset_closed r).trans (G.roundClosed_subset m)
  obtain ⟨e,he,heSub,_,_,_,heUnique⟩ :=
    actual_native_hofer_two_transverse_lifted_disks_unique_real_local_intersection hDim hS hS
      (F.height n) (G.height m) (F.projection n) (G.projection m) x y hx hy
      ((F.height_smooth n).mono hF) ((G.height_smooth m).mono hG)
      ((F.projection_smooth n).mono hF) ((G.projection_smooth m).mono hG) hSame hI hJ hTr
  exact ⟨e.source,e.open_source,he,fun q hq=>⟨(heSub hq).1.1,(heSub hq).2.1⟩,
    fun q hq=>(heUnique q hq).2⟩
end

#print axioms rawHoferActualTwoRoundDiskTransverseIntersectionIsolated
#print axioms native_hofer_actual_lift_in_true_meeting_chart_derivative
