import CannasHarness.Chapter16ActualFSAlternatingCyclicBridge
import CannasHarness.Chapter16ActualAmbientFSClosed
import CannasHarness.Chapter16ActualProjectiveFSNondegeneracy
import CannasHarness.Chapter17ActualKahlerSplitHermitian

/-! The same normalized real form, with its exact inverse chart readouts,
inhabits the existing Cannas native Kähler tensor record on genuine CP. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1580000
noncomputable section

open Set Function ChartedSpace ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace CannasHarness.Ch16HW12Log

open Chapter24ActualOrdinaryProjectivePivots Chapter24ActualOrdinaryProjectiveAtlas
open Ch17ActualKahlerProduct

variable {n : ℕ}
local notation "H" => Fin (n+1+1)
local notation "V" => HW12ChartCoord n
local notation "Q" => ActualOrdinaryProjective (n+1)
local notation "IR" => 𝓘(ℝ,V)
local notation "Fs" => (hw12ActualProjectiveGlobalPointwiseFS n)

local instance (n : ℕ) : ChartedSpace (HW12ChartCoord n) (ActualOrdinaryProjective (n+1)) :=
  actualOrdinaryProjectiveChartedSpace (n+1)

variable (n) in
def hw12ActualProjectiveFSNativePairing : NativePairing V Q :=
  fun q => hw12ActualAltTwoAsPairingL V
    (show V [⋀^Fin 2]→L[ℝ] ℝ from Fs q)

theorem hw12ActualProjectiveFSNativePairing_eval (q : Q) (u v : TangentSpace IR q) :
    hw12ActualProjectiveFSNativePairing n q u v = Fs q ![u,v] :=
  hw12ActualAltTwoAsPairingL_eval (E := V) (Fs q) u v

theorem hw12ActualProjectiveFSNativePairing_pivot (i : H) (z : V) :
    let e := ordinaryStdChart i
    let D : V →L[ℝ] V := mfderiv IR IR (e.symm : V → Q) z
    (hw12ActualProjectiveFSNativePairing n (e.symm z)).bilinearComp D D =
      hw12ActualAltTwoAsPairingL V (hw12ActualAmbientFS z) := by
  let e := ordinaryStdChart i
  let D : V →L[ℝ] V := mfderiv IR IR (e.symm : V → Q) z
  change (hw12ActualAltTwoAsPairingL V (Fs (e.symm z))).bilinearComp D D = _
  rw [← hw12ActualAltTwoAsPairingL_pullback]
  exact congrArg (hw12ActualAltTwoAsPairingL V) (hw12ActualProjective_global_FS_inverse_pivot_readout i z)

theorem hw12ActualProjectiveFSNativePairing_chartAt (a : Q) :
    nativeChartPairing (hw12ActualProjectiveFSNativePairing n) a =
      fun z : V => hw12ActualAltTwoAsPairingL V (hw12ActualAmbientFS z) := by
  have hc : chartAt V a ∈ atlas V Q := chart_mem_atlas V a
  obtain ⟨i,hi⟩ := hc
  funext z
  unfold nativeChartPairing
  rw [← hi]
  exact hw12ActualProjectiveFSNativePairing_pivot i z

variable (n) in
theorem hw12ActualProjectiveFSNativePairing_smooth :
    NativeChartSmooth (hw12ActualProjectiveFSNativePairing n) := by
  intro a
  rw [hw12ActualProjectiveFSNativePairing_chartAt a]
  let L : (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] RealPairing V := hw12ActualAltTwoAsPairingL V
  have hL : ContDiff ℝ ∞ (L : (V [⋀^Fin 2]→L[ℝ] ℝ) → RealPairing V) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V [⋀^Fin 2]→L[ℝ] ℝ) (F := RealPairing V) (n := ∞) L
  exact (hL.comp (hw12ActualAmbientFS_smooth (n := n))).contDiffOn

variable (n) in
theorem hw12ActualProjectiveFSNativePairing_closed :
    NativeChartClosed (hw12ActualProjectiveFSNativePairing n) := by
  intro a z _ u v w
  rw [hw12ActualProjectiveFSNativePairing_chartAt a,
    hw12ActualAltTwoAsPairingL_cyclic_exterior _ z u v w
      ((hw12ActualAmbientFS_smooth (n := n)).differentiable (by simp) z)]
  exact DFunLike.congr_fun (hw12ActualAmbientFS_chart_d_zero z) ![u,v,w]

/- Genuine projective realization in the existing chartwise native
Kähler data interface, with no ambient metric, class, or integral supplied. -/
variable (n) in
def hw12ActualNativeProjectiveFSTensor : NativeKahlerTensor V Q where
  complexAtlas := actualOrdinaryProjective_isManifold (n+1)
  omega := hw12ActualProjectiveFSNativePairing n
  smooth := hw12ActualProjectiveFSNativePairing_smooth n
  closed := hw12ActualProjectiveFSNativePairing_closed n
  skew q u v := hw12ActualAltTwoAsPairingL_skew (E := V) (Fs q) u v
  J_invariant q u v := by
    rw [hw12ActualProjectiveFSNativePairing_eval, hw12ActualProjectiveFSNativePairing_eval]
    exact hw12ActualProjective_global_FS_nativeJ_invariant q u v
  positive q u hu := by
    rw [hw12ActualProjectiveFSNativePairing_eval]
    exact hw12ActualProjective_global_FS_positive q u hu

theorem hw12ActualNativeProjectiveFSTensor_omega_eval (q : Q) (u v : TangentSpace IR q) :
    (hw12ActualNativeProjectiveFSTensor n).omega q u v = Fs q ![u,v] :=
  hw12ActualProjectiveFSNativePairing_eval q u v

#print axioms hw12ActualProjectiveFSNativePairing
#print axioms hw12ActualProjectiveFSNativePairing_eval
#print axioms hw12ActualProjectiveFSNativePairing_pivot
#print axioms hw12ActualProjectiveFSNativePairing_chartAt
#print axioms hw12ActualProjectiveFSNativePairing_smooth
#print axioms hw12ActualProjectiveFSNativePairing_closed
#print axioms hw12ActualNativeProjectiveFSTensor
#print axioms hw12ActualNativeProjectiveFSTensor_omega_eval

end CannasHarness.Ch16HW12Log
