import CannasHarness.Chapter16ActualNativeProjectiveFSTensor
import CannasHarness.Chapter17ActualKahlerChartHermitian

/-! Genuine positive Gram tensor of the same native projective FS field
and its exact real and complex chart coefficient readouts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1580000
noncomputable section

open Set Function ContinuousAlternatingMap
open scoped ContDiff Manifold ComplexConjugate
namespace CannasHarness.Ch16HW12Log

open Chapter24ActualOrdinaryProjectivePivots Chapter24ActualOrdinaryProjectiveAtlas
open Ch17ActualKahlerProduct Ch17ActualKahlerChart

variable {n : ℕ}
local notation "H" => Fin (n+1+1)
local notation "V" => HW12ChartCoord n
local notation "Q" => ActualOrdinaryProjective (n+1)
local notation "IR" => 𝓘(ℝ,V)
local notation "Fs" => (hw12ActualProjectiveGlobalPointwiseFS n)

local instance (n : ℕ) : ChartedSpace (HW12ChartCoord n) (ActualOrdinaryProjective (n+1)) :=
  actualOrdinaryProjectiveChartedSpace (n+1)

local notation "Kf" => (hw12ActualNativeProjectiveFSTensor n)

theorem hw12ActualProjectiveFS_gram_eval (q : Q) (u v : TangentSpace IR q) :
    (Kf).gram q u v = Fs q ![u,tangentJ q v] :=
  ((Kf).gram_eval q u v).trans (hw12ActualNativeProjectiveFSTensor_omega_eval q u (tangentJ q v))

theorem hw12ActualProjectiveFS_gram_positive_symmetric (q : Q) (u v : TangentSpace IR q)
    (hu : u ≠ 0) :
    0 < (Kf).gram q u u ∧ (Kf).gram q u v = (Kf).gram q v u ∧
      (Kf).gram q (tangentJ q u) (tangentJ q v) = (Kf).gram q u v :=
  ⟨(Kf).gram_positive q u hu, (Kf).gram_symm q u v, (Kf).gram_J_invariant q u v⟩

variable (n) in
theorem hw12ActualProjectiveFS_gram_smooth : NativeChartSmooth (Kf).gram :=
  (Kf).gram_smooth

theorem hw12ActualProjectiveFS_hermitian_eval (q : Q) (u v : TangentSpace IR q) :
    ((Kf).hermitian q u v).re = Fs q ![u,tangentJ q v] ∧
      ((Kf).hermitian q u v).im = Fs q ![u,v] :=
  ⟨hw12ActualProjectiveFS_gram_eval q u v, hw12ActualNativeProjectiveFSTensor_omega_eval q u v⟩

theorem hw12ActualProjectiveFS_hermitian_chart_coeff_smooth (a : Q) (u v : V) :
    ContDiffOn ℝ ∞ (fun z => nativeChartHermitian Kf a z u v) (chartAt V a).target :=
  nativeChartHermitian_smooth Kf a u v

theorem hw12ActualProjectiveFS_hermitian_chart_identities (a : Q) (z : V)
    (hz : z ∈ (chartAt V a).target) (u v : V) (c : ℂ) :
    conj (nativeChartHermitian Kf a z v u) = nativeChartHermitian Kf a z u v ∧
      nativeChartHermitian Kf a z u (c • v) = c * nativeChartHermitian Kf a z u v ∧
      nativeChartHermitian Kf a z (c • u) v = conj c * nativeChartHermitian Kf a z u v := by
  refine ⟨nativeChartHermitian_conj Kf a z u v,
    nativeChartHermitian_complex_smul_right Kf a z hz u v c, ?_⟩
  rw [← nativeChartHermitian_conj Kf a z (c • u) v,
    nativeChartHermitian_complex_smul_right Kf a z hz v u c, map_mul,
    nativeChartHermitian_conj Kf a z u v]

theorem hw12ActualProjectiveFS_hermitian_chart_additive (a : Q) (z u v w : V) :
    nativeChartHermitian Kf a z u (v+w) =
        nativeChartHermitian Kf a z u v + nativeChartHermitian Kf a z u w ∧
      nativeChartHermitian Kf a z (u+v) w =
        nativeChartHermitian Kf a z u w + nativeChartHermitian Kf a z v w := by
  refine ⟨nativeChartHermitian_add_right Kf a z u v w, ?_⟩
  rw [← nativeChartHermitian_conj Kf a z (u+v) w,
    nativeChartHermitian_add_right, map_add,
    nativeChartHermitian_conj Kf a z u w, nativeChartHermitian_conj Kf a z v w]

theorem hw12ActualProjectiveFS_hermitian_chart_positive (a : Q) (z : V)
    (hz : z ∈ (chartAt V a).target) (u : V) (hu : u ≠ 0) :
    0 < (nativeChartHermitian Kf a z u u).re :=
  nativeChartHermitian_positive Kf a z hz u hu

theorem hw12ActualProjectiveInversePivotTangentJ (i : H) (z : V) (u : V) :
    let e := ordinaryStdChart i
    let q := e.symm z
    let B := mfderiv IR IR (e.symm : V → Q) z
    tangentJ q (B u) = B (modelJ V u) := by
  let e := ordinaryStdChart i
  let q := e.symm z
  let B := mfderiv IR IR (e.symm : V → Q) z
  let D := mfderiv IR IR (e : Q → V) q
  have hz : z ∈ e.target := by rw [ordinaryStdChart_target i]; exact mem_univ z
  have hq : q ∈ e.source := e.map_target hz
  have hDB (v : V) : D (B v) = v := DFunLike.congr_fun
    (hw12ActualProjectivePivot_forward_comp_inverse_mfderiv i z) v
  have hJ : D (tangentJ q (B u)) = modelJ V (D (B u)) :=
    hw12ActualProjectiveTangentJ_pivot i q hq (B u)
  apply hw12ActualProjectiveForwardDerivative_injective i q hq
  change D (tangentJ q (B u)) = D (B (modelJ V u))
  calc
    _ = modelJ V (D (B u)) := hJ
    _ = modelJ V u := congrArg (modelJ V) (hDB u)
    _ = _ := (hDB (modelJ V u)).symm

def hw12ActualFSAffineGram (z : V) : RealPairing V :=
  pairingPullbackL (ContinuousLinearMap.id ℝ V) (modelJ V)
    (hw12ActualAltTwoAsPairingL V (hw12ActualAmbientFS z))

theorem hw12ActualFSAffineGram_smooth : ContDiff ℝ ∞ (hw12ActualFSAffineGram (n := n)) := by
  let P : RealPairing V →L[ℝ] RealPairing V :=
    pairingPullbackL (ContinuousLinearMap.id ℝ V) (modelJ V)
  let L : (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] RealPairing V := hw12ActualAltTwoAsPairingL V
  have hP : ContDiff ℝ ∞ (P : RealPairing V → RealPairing V) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := RealPairing V) (F := RealPairing V) (n := ∞) P
  have hL : ContDiff ℝ ∞ (L : (V [⋀^Fin 2]→L[ℝ] ℝ) → RealPairing V) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := V [⋀^Fin 2]→L[ℝ] ℝ) (F := RealPairing V) (n := ∞) L
  exact hP.comp (hL.comp (hw12ActualAmbientFS_smooth (n := n)))

theorem hw12ActualProjectiveFS_gram_pivot_literal (i : H) (z : V) :
    let e := ordinaryStdChart i
    let B : V →L[ℝ] V := mfderiv IR IR (e.symm : V → Q) z
    ((Kf).gram (e.symm z)).bilinearComp B B = hw12ActualFSAffineGram z := by
  let e := ordinaryStdChart i
  let q := e.symm z
  let B : V →L[ℝ] V := mfderiv IR IR (e.symm : V → Q) z
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change (Kf).gram q (B u) (B v) =
    hw12ActualAltTwoAsPairingL V (hw12ActualAmbientFS z) u (modelJ V v)
  have hJ : tangentJ q (B v) = B (modelJ V v) := hw12ActualProjectiveInversePivotTangentJ i z v
  rw [(Kf).gram_eval, hJ]
  change hw12ActualProjectiveFSNativePairing n q (B u) (B (modelJ V v)) = _
  exact congrArg (fun P : RealPairing V => P u (modelJ V v))
    (hw12ActualProjectiveFSNativePairing_pivot i z)

theorem hw12ActualProjectiveFS_gram_pivot_smooth (i : H) :
    ContDiff ℝ ∞ (fun z : V =>
      let e := ordinaryStdChart i
      let B : V →L[ℝ] V := mfderiv IR IR (e.symm : V → Q) z
      let g : RealPairing V := (Kf).gram (e.symm z)
      g.bilinearComp B B) := by
  let M : V → RealPairing V := fun z =>
    let e := ordinaryStdChart i
    let B : V →L[ℝ] V := mfderiv IR IR (e.symm : V → Q) z
    let g : RealPairing V := (Kf).gram (e.symm z)
    g.bilinearComp B B
  change ContDiff ℝ ∞ M
  have he : M = hw12ActualFSAffineGram := funext (hw12ActualProjectiveFS_gram_pivot_literal i)
  rw [he]
  exact hw12ActualFSAffineGram_smooth

#print axioms hw12ActualProjectiveFS_gram_eval
#print axioms hw12ActualProjectiveFS_gram_positive_symmetric
#print axioms hw12ActualProjectiveFS_gram_smooth
#print axioms hw12ActualProjectiveFS_hermitian_eval
#print axioms hw12ActualProjectiveFS_hermitian_chart_coeff_smooth
#print axioms hw12ActualProjectiveFS_hermitian_chart_identities
#print axioms hw12ActualProjectiveFS_hermitian_chart_additive
#print axioms hw12ActualProjectiveFS_hermitian_chart_positive
#print axioms hw12ActualProjectiveInversePivotTangentJ
#print axioms hw12ActualFSAffineGram_smooth
#print axioms hw12ActualProjectiveFS_gram_pivot_literal
#print axioms hw12ActualProjectiveFS_gram_pivot_smooth

end CannasHarness.Ch16HW12Log
