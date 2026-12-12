import CannasHarness.Chapter28ActualNativePatchWindow
import CannasHarness.Chapter28ActualCoordinateReindexWindows
import CannasHarness.Chapter28ActualUniformMixedOrbitWindow
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace RawActualCanonicalMixedPivotWindows
open CannasHarness.Chapter28ActualNativePatchWindow
open CannasHarness.Chapter28ActualCoordinateReindexWindows
open CannasHarness.Chapter28ActualUniformMixedOrbitWindow
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter28ActualMixedSeamPhaseCoefficients
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback

def rawLeftWindow : Opens ℝ := ⟨Ioo (-3) 3,isOpen_Ioo⟩
def rawRightWindow : Opens ℝ := ⟨Ioo 1 4,isOpen_Ioo⟩
def rawLeftDiffeomorph : Diffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) rawLeftWindow rawLeftWindow ∞ :=
  Diffeomorph.refl (I:=𝓘(ℝ,ℝ)) (M:=rawLeftWindow) (n:=∞)

theorem raw_proper_original_inherited_open :
    ∃ x : actualPatchWindow rawLeftDiffeomorph rawRightWindow, x.val=(2:ℝ) ∧
      (actualPatchWindowDiffeomorph rawLeftDiffeomorph rawRightWindow x:ℝ)=(2:ℝ) ∧
      (0:ℝ)∉actualPatchWindow rawLeftDiffeomorph rawRightWindow := by
  let y : rawLeftWindow := ⟨2,by norm_num [rawLeftWindow]⟩
  have hp : (rawLeftDiffeomorph y:ℝ)∈rawRightWindow := by
    change (2:ℝ)∈Ioo 1 4
    norm_num
  let x : actualPatchWindow rawLeftDiffeomorph rawRightWindow :=
    ⟨2,(actualPatchWindow_mem_iff rawLeftDiffeomorph rawRightWindow y).mpr hp⟩
  refine ⟨x,rfl,rfl,?_⟩
  intro h
  let z : rawLeftWindow := ⟨0,by norm_num [rawLeftWindow]⟩
  have hn := (actualPatchWindow_mem_iff rawLeftDiffeomorph rawRightWindow z).mp h
  change (0:ℝ)∈Ioo 1 4 at hn
  norm_num at hn

/-- Full tori, not a sector: every angle is included in a real window
with negative free momentum centered at -1 and zero complex radius. -/
theorem raw_uniform_full_torus_over_negative_center :
    ∃ U : Set (Unit→ℝ),IsOpen U ∧ (fun _ : Unit↦(-1:ℝ))∈U ∧ ∃ r : ℝ,0<r ∧
      actualMixedSeamWindow (I:=Unit) U r ⊆
        {x : StockMixedCell Unit Unit | x.2.1 ()∈Ioo (-2) 0 ∧ ‖x.2.2 ()‖<1} := by
  let W : Set (StockMixedCell Unit Unit) :=
    {x | x.2.1 ()∈Ioo (-2) 0 ∧ ‖x.2.2 ()‖<1}
  have hW : IsOpen W := by
    exact (isOpen_Ioo.preimage ((continuous_apply ()).comp (continuous_fst.comp continuous_snd))).inter
      (isOpen_lt (((continuous_apply ()).comp (continuous_snd.comp continuous_snd)).norm) continuous_const)
  apply exists_actualUniformMixedOrbitWindow W hW
  intro _
  change (-1:ℝ)∈Ioo (-2) 0 ∧ ‖(0:ℂ)‖<1
  norm_num

theorem raw_actual_reindex_standard_tensor :
    let e : Fin 2≃Fin 2 := Equiv.swap 0 1
    let u : Fin 2→ℂ := fun i↦if i=0 then 1 else 2
    let v : Fin 2→ℂ := fun i↦if i=0 then Complex.I else 3*Complex.I
    complexEuclideanSymplecticTensor (actualComplexCoordinateReindex e u)
      (actualComplexCoordinateReindex e v) = (7:ℝ) := by
  dsimp only
  rw [actualComplexCoordinateReindex_tensor]
  norm_num [complexEuclideanSymplecticTensor,complexCoordinateArea,Fin.sum_univ_two,Complex.mul_im]
end RawActualCanonicalMixedPivotWindows

#print axioms CannasHarness.Chapter28ActualCoordinateReindexWindows.actualLinearImageOpen
#print axioms CannasHarness.Chapter28ActualCoordinateReindexWindows.actualLinearOpenDiffeomorph
#print axioms CannasHarness.Chapter28ActualCoordinateReindexWindows.actualLinearOpenDiffeomorph_value
#print axioms CannasHarness.Chapter28ActualCoordinateReindexWindows.actualLinearOpenDiffeomorph_inverse_value
#print axioms CannasHarness.Chapter28ActualCoordinateReindexWindows.actualComplexCoordinateReindex
#print axioms CannasHarness.Chapter28ActualCoordinateReindexWindows.actualComplexCoordinateReindex_value
#print axioms CannasHarness.Chapter28ActualCoordinateReindexWindows.actualComplexCoordinateReindex_inverse_value
#print axioms CannasHarness.Chapter28ActualCoordinateReindexWindows.actualComplexCoordinateReindex_tensor
#print axioms CannasHarness.Chapter28ActualNativePatchWindow.actualPatchWindow
#print axioms CannasHarness.Chapter28ActualNativePatchWindow.actualPatchWindow_le
#print axioms CannasHarness.Chapter28ActualNativePatchWindow.actualPatchWindow_mem_iff
#print axioms CannasHarness.Chapter28ActualNativePatchWindow.actualPatchWindowDiffeomorph
#print axioms CannasHarness.Chapter28ActualNativePatchWindow.actualPatchWindowDiffeomorph_value
#print axioms CannasHarness.Chapter28ActualNativePatchWindow.actualPatchWindowDiffeomorph_inverse_value
#print axioms CannasHarness.Chapter28ActualNativePatchWindow.actualInfWindowComm
#print axioms CannasHarness.Chapter28ActualUniformMixedOrbitWindow.exists_actualUniformMixedOrbitWindow
#print axioms RawActualCanonicalMixedPivotWindows.raw_proper_original_inherited_open
#print axioms RawActualCanonicalMixedPivotWindows.raw_uniform_full_torus_over_negative_center
#print axioms RawActualCanonicalMixedPivotWindows.raw_actual_reindex_standard_tensor
