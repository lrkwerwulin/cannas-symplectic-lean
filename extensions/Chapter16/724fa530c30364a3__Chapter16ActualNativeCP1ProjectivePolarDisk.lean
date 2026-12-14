import CannasHarness.Chapter16ActualCP1FSPolarDiskMesh
import CannasHarness.Chapter16ActualNativeProjectiveFSTensor

/-! The same actual projective Kähler tensor in the first affine chart,
on the genuine polar disk map and with the exact omitted point. The
normalization comparison is to the literal old kernel, not to its
unavailable legacy typed projective measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1840000
noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology
namespace CannasHarness.Ch16HW12Log

open Chapter24ActualOrdinaryProjectivePivots Chapter24ActualOrdinaryProjectiveAtlas

local notation "V" => HW12ChartCoord 0
local notation "Q" => ActualOrdinaryProjective 1
local notation "IR" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,ℝ × ℝ)
local notation "P0" => (ordinaryStdChart (0 : Fin 2))
local notation "P1" => (ordinaryStdChart (1 : Fin 2))

local instance hw12CP1CurrentCharted : ChartedSpace V Q := actualOrdinaryProjectiveChartedSpace 1

def hw12NativeCP1Infinity : Q := (P1).symm 0

theorem hw12NativeCP1InverseOne_mem_zero_iff (z : V) :
    (P1).symm z ∈ (P0).source ↔ z 0 ≠ 0 := by
  have h := hw12ActualProjectiveTransition_source (n := 0) (1 : Fin 2) (0 : Fin 2) z
  have hskip : (1 : Fin 2).succAbove (0 : Fin 1) = (0 : Fin 2) := by decide
  have hs : (hw12AllPivotSlice (n := 0) (1 : Fin 2) z).val 0 = z 0 :=
    hskip ▸ hw12AllPivotSlice_skip (n := 0) (1 : Fin 2) z (0 : Fin 1)
  rw [hs] at h
  change z ∈ (P1).target ∧ (P1).symm z ∈ (P0).source ↔ z 0 ≠ 0 at h
  have hz : z ∈ (P1).target := by rw [ordinaryStdChart_target (1 : Fin 2)]; exact mem_univ z
  exact ⟨fun hz₀ => h.mp ⟨hz,hz₀⟩, fun hz₀ => (h.mpr hz₀).2⟩

theorem hw12NativeCP1ZeroChart_compl :
    (P0).sourceᶜ = {hw12NativeCP1Infinity} := by
  ext q
  change q ∉ (P0).source ↔ q = hw12NativeCP1Infinity
  constructor
  · intro hq
    have h1 : q ∈ (P1).source := by
      obtain ⟨i,hi⟩ := ordinaryStdChart_covers q
      fin_cases i
      · exact (hq hi).elim
      · exact hi
    let z := P1 q
    have hqz : (P1).symm z = q := (P1).left_inv h1
    have hz : z 0 = 0 := by
      by_contra hne
      exact hq (hqz ▸ (hw12NativeCP1InverseOne_mem_zero_iff z).mpr hne)
    have he : z = 0 := by
      funext k
      have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
      rw [hk]
      exact hz
    exact hqz.symm.trans (congrArg ((P1).symm : V → Q) he)
  · rintro rfl
    intro h
    exact ((hw12NativeCP1InverseOne_mem_zero_iff (0 : V)).mp h) rfl

theorem hw12NativeCP1FirstChartKahlerReadout (z u v : V) :
    let B : V →L[ℝ] V := mfderiv IR IR ((P0).symm : V → Q) z
    (hw12ActualNativeProjectiveFSTensor 0).omega ((P0).symm z) (B u) (B v) =
      hw12ActualAmbientFS z ![u,v] := by
  let B : V →L[ℝ] V := mfderiv IR IR ((P0).symm : V → Q) z
  change (hw12ActualNativeProjectiveFSTensor 0).omega ((P0).symm z) (B u) (B v) = _
  rw [hw12ActualNativeProjectiveFSTensor_omega_eval]
  have hc := DFunLike.congr_fun (hw12ActualProjective_global_FS_inverse_pivot_readout (0 : Fin 2) z)
    (![u,v] : Fin 2 → V)
  change ((hw12ActualProjectiveGlobalPointwiseFS 0 ((P0).symm z)).compContinuousLinearMap B)
      ![u,v] = hw12ActualAmbientFS z ![u,v] at hc
  have ht : B ∘ (![u,v] : Fin 2 → V) = ![B u,B v] := by
    funext k
    fin_cases k
    · rfl
    · rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hc
  have hv := congrArg (fun w : Fin 2 → V =>
    (hw12ActualProjectiveGlobalPointwiseFS 0 ((P0).symm z)) w) ht
  exact hv.symm.trans hc

/-- Equality with the literal scalar kernel used by the old chart
calculation, not an identification of its projective area measure. -/
theorem hw12NativeCP1FirstChart_literal_legacy_kernel (z : ℂ) :
    let z' : V := fun _ => z
    let B : V →L[ℝ] V := mfderiv IR IR ((P0).symm : V → Q) z'
    (hw12ActualNativeProjectiveFSTensor 0).omega ((P0).symm z')
      (B (fun _ => 1)) (B (fun _ => Complex.I)) =
        (((‖z‖^2 + 1)^2)⁻¹ : ℝ) := by
  let z' : V := fun _ => z
  let B : V →L[ℝ] V := mfderiv IR IR ((P0).symm : V → Q) z'
  change (hw12ActualNativeProjectiveFSTensor 0).omega ((P0).symm z')
    (B (fun _ => 1)) (B (fun _ => Complex.I)) = _
  refine (hw12NativeCP1FirstChartKahlerReadout z' (fun _ => 1) (fun _ => Complex.I)).trans ?_
  rw [hw12CP1FS_eval]
  have hd : hw12CP1den z' = ‖z‖^2 + 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change z.re^2 + z.im^2 + 1 = z.re*z.re + z.im*z.im + 1
    ring
  rw [hd]
  change (1 * 1 - 0 * 0) / (‖z‖^2 + 1)^2 = _
  norm_num [div_eq_mul_inv]

def hw12NativeCP1ProjectivePolarMap (p : ℝ × ℝ) : Q := (P0).symm (hw12CP1PolarPoint p)

theorem hw12NativeCP1ProjectivePolarMap_disk (R : ℝ) :
    hw12NativeCP1ProjectivePolarMap '' (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi) =
      ((P0).symm : V → Q) '' {z : V | ‖z 0‖ ≤ R} := by
  change (((P0).symm : V → Q) ∘ hw12CP1PolarPoint) '' _ = _
  rw [image_comp, hw12CP1PolarPoint_disk_image]

def hw12NativeCP1ProjectiveSignedPolarCoefficient (p : ℝ × ℝ) : ℝ :=
  let B : (ℝ × ℝ) →L[ℝ] V := mfderiv IP IR hw12NativeCP1ProjectivePolarMap p
  (hw12ActualNativeProjectiveFSTensor 0).omega (hw12NativeCP1ProjectivePolarMap p)
    (B (1,0)) (B (0,1))

theorem hw12NativeCP1ProjectiveSignedPolarCoefficient_eq (p : ℝ × ℝ) :
    hw12NativeCP1ProjectiveSignedPolarCoefficient p = hw12CP1AmbientSignedPolarDensity p := by
  let z := hw12CP1PolarPoint p
  let B : V →L[ℝ] V := mfderiv IR IR ((P0).symm : V → Q) z
  let A := fderiv ℝ hw12CP1PolarPoint p
  have hf : MDifferentiableAt IP IR hw12CP1PolarPoint p :=
    (hw12CP1PolarPoint_hasFDerivAt p).differentiableAt.mdifferentiableAt
  have hg : MDifferentiableAt IR IR ((P0).symm : V → Q) z :=
    (hw12ActualProjectivePivot_inverse_contMDiff (0 : Fin 2)).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp p hg hf
  rw [mfderiv_eq_fderiv] at h
  have hD : (mfderiv IP IR hw12NativeCP1ProjectivePolarMap p : (ℝ × ℝ) →L[ℝ] V) =
      B.comp A := h
  unfold hw12NativeCP1ProjectiveSignedPolarCoefficient
  rw [hD]
  change (hw12ActualNativeProjectiveFSTensor 0).omega ((P0).symm z)
    (B (A (1,0))) (B (A (0,1))) = _
  rw [hw12NativeCP1FirstChartKahlerReadout]
  unfold hw12CP1AmbientSignedPolarDensity
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have ht : A ∘ (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) = ![A (1,0), A (0,1)] := by
    funext k
    fin_cases k
    · rfl
    · rfl
  rw [ht]

theorem hw12NativeCP1ProjectiveSignedPolarRectangleMesh_tendsto (R : ℝ) :
    Tendsto (fun n : ℕ => hw12CP1SignedPolarRectangleMesh
      hw12NativeCP1ProjectiveSignedPolarCoefficient R (n+1))
      atTop (𝓝 (Real.pi * R^2 / (R^2+1))) := by
  rw [show hw12NativeCP1ProjectiveSignedPolarCoefficient = hw12CP1AmbientSignedPolarDensity from
    funext hw12NativeCP1ProjectiveSignedPolarCoefficient_eq]
  exact hw12CP1AmbientSignedPolarRectangleMesh_tendsto R

#print axioms hw12NativeCP1InverseOne_mem_zero_iff
#print axioms hw12NativeCP1ZeroChart_compl
#print axioms hw12NativeCP1FirstChartKahlerReadout
#print axioms hw12NativeCP1FirstChart_literal_legacy_kernel
#print axioms hw12NativeCP1ProjectivePolarMap_disk
#print axioms hw12NativeCP1ProjectiveSignedPolarCoefficient_eq
#print axioms hw12NativeCP1ProjectiveSignedPolarRectangleMesh_tendsto

end CannasHarness.Ch16HW12Log
