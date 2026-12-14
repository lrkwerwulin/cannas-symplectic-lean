import CannasHarness.Chapter16ActualComplexOverlapJacobian
import CannasHarness.Chapter16ActualKahlerRealTopWedgeComparison

/-! Correct overlap transformation of the same actual real Kähler
top tensor and equality of its orientation with the genuine
complex-atlas orientation of the real tangent. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1350000

noncomputable section
open Set Function Module
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Ch16KahlerOverlap
open Ch16KahlerTop Ch17ActualKahlerChart Ch17ActualKahlerProduct Chapter14ActualComplexification

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
local notation "V" => KahlerCoord n
local notation "Slots" => PairIndex n
local notation "IR" => 𝓘(ℝ,V)
local notation "C" => kahlerChartComplexOrientationBasis n

variable [IsManifold 𝓘(ℂ,KahlerCoord n) 1 M]

omit [IsManifold 𝓘(ℂ,KahlerCoord n) 1 M] in
theorem kahlerNativeInverseChart_uses_actual_atlas (a x : M) :
    (mfderiv IR IR ((chartAt V a).symm : V → M) (chartAt V a x) :
      V →L[ℝ] TangentSpace IR x) =
      cxRealChartDInv V M a x := by
  have hu : Set.range (IR : V → V) = Set.univ := by
    rw [modelWithCornersSelf_coe,Set.range_id]
  unfold cxRealChartDInv
  rw [hu,mfderivWithin_univ,cx_real_extended_chart_inverse_function V M a,
    congrFun (cx_real_extended_chart_function V M a) x]

theorem kahlerActualOverlap_inverse_change (a b x : M)
    (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source)
    (u : V) :
    cxRealChartDInv V M a x u =
      cxRealChartDInv V M b x (fderiv ℝ (cxActualAtlasOverlap V M a b : V → V)
        (chartAt V a x) u) := by
  rw [cx_real_chart_overlap_fderiv V M a b x ha hb]
  exact (DFunLike.congr_fun (cx_real_chart_deriv_left V M b x hb)
    (cxRealChartDInv V M a x u)).symm

theorem kahlerActualChartPairing_overlap (A : NativePairing V M) (a b x : M)
    (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source) (u v : V) :
    let L := fderiv ℝ (cxActualAtlasOverlap V M a b : V → V) (chartAt V a x)
    nativeChartPairing A a (chartAt V a x) u v =
      nativeChartPairing A b (chartAt V b x) (L u) (L v) := by
  dsimp only
  rw [nativeChartPairing_eval,nativeChartPairing_eval,(chartAt V a).left_inv ha,
    (chartAt V b).left_inv hb,kahlerNativeInverseChart_uses_actual_atlas,
    kahlerNativeInverseChart_uses_actual_atlas]
  exact congrArg₂ (fun s t : TangentSpace IR x => A x s t)
    (kahlerActualOverlap_inverse_change a b x ha hb u)
    (kahlerActualOverlap_inverse_change a b x ha hb v)

theorem nativeKahlerRealTopExterior_actual_overlap (K : NativeKahlerTensor V M) (a b x : M)
    (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source) (u : Slots → V) :
    let L := fderiv ℝ (cxActualAtlasOverlap V M a b : V → V) (chartAt V a x)
    nativeKahlerRealTopExterior K a (chartAt V a x) u =
      nativeKahlerRealTopExterior K b (chartAt V b x) (L ∘ u) := by
  dsimp only
  rw [nativeKahlerRealTopExterior_eq_actual_wedge _ _ _ ((chartAt V a).map_source ha),
    nativeKahlerRealTopExterior_eq_actual_wedge _ _ _ ((chartAt V b).map_source hb)]
  unfold kahlerRealLiteralTopWedgeValue
  simp only [Function.comp_apply,kahlerActualChartPairing_overlap K.omega a b x ha hb]

omit [IsManifold 𝓘(ℂ,KahlerCoord n) 1 M] in
theorem nativeKahlerTop_actual_basis_scale
    (K : NativeKahlerTensor V M) (a : M) (z : V) (u : Slots → V) :
    nativeKahlerRealTopExterior K a z u = nativeKahlerRealTopExterior K a z C * (C).det u := by
  have h := (nativeKahlerRealTopExterior K a z).eq_smul_basis_det C
  exact (congrArg (fun F : V [⋀^Slots]→ₗ[ℝ] ℝ => F u) h).trans (by rfl)

theorem nativeKahlerTop_actual_overlap_density (K : NativeKahlerTensor V M) (a b x : M)
    (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source) :
    let J := (fderiv ℝ (cxActualAtlasOverlap V M a b : V → V) (chartAt V a x)).toLinearMap.det
    (nativeBookHermitian K a (chartAt V a x)).det.re =
      J * (nativeBookHermitian K b (chartAt V b x)).det.re := by
  dsimp only
  let L := (fderiv ℝ (cxActualAtlasOverlap V M a b : V → V) (chartAt V a x)).toLinearMap
  have h : nativeKahlerRealTopExterior K a (chartAt V a x) C =
      nativeKahlerRealTopExterior K b (chartAt V b x) (L ∘ C) :=
    nativeKahlerRealTopExterior_actual_overlap K a b x ha hb C
  rw [nativeKahlerTop_actual_basis_scale K b _ (L ∘ C),Basis.det_comp,
    Basis.det_self,mul_one,nativeKahlerRealTopExterior_frame_value,
    nativeKahlerRealTopExterior_frame_value] at h
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  apply mul_left_cancel₀ hfac
  change (Nat.factorial n : ℝ) * (nativeBookHermitian K a (chartAt V a x)).det.re =
    (Nat.factorial n : ℝ) * (L.det * (nativeBookHermitian K b (chartAt V b x)).det.re)
  exact h.trans (by ring)

theorem nativeKahlerTop_same_actual_orientation (K : NativeKahlerTensor V M) (a b x : M)
    (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source)
    (v : Slots → TangentSpace IR x) :
    (0 < nativeKahlerRealTopExterior K a (chartAt V a x) (cxRealChartD V M a x ∘ v) ↔
      0 < (C).det (cxRealChartD V M b x ∘ v)) := by
  rw [nativeKahlerTop_actual_basis_scale,
    mul_pos_iff_of_pos_left (nativeKahlerRealTopExterior_positive_orientation K a _
      ((chartAt V a).map_source ha))]
  exact kahlerActualOverlap_positive_frame_iff a b x ha hb v

#print axioms kahlerNativeInverseChart_uses_actual_atlas
#print axioms kahlerActualOverlap_inverse_change
#print axioms kahlerActualChartPairing_overlap
#print axioms nativeKahlerRealTopExterior_actual_overlap
#print axioms nativeKahlerTop_actual_basis_scale
#print axioms nativeKahlerTop_actual_overlap_density
#print axioms nativeKahlerTop_same_actual_orientation

end CannasHarness.Ch16KahlerOverlap
