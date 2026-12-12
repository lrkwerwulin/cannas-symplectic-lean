import CannasHarness.Chapter11HoferNativeCRSameSmoothedMapDefectBounds

/-! Same operator, actual inhomogeneous source, and a real C¹
rectangle cutoff. One elliptic energy absorption, not a bootstrap. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14900000
set_option synthInstance.maxHeartbeats 830000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def NativeHoferCRInhomogeneousCutoffBound
    (A : P→O) (g Z : P→W) (χ : P→ℝ) (a b c d : ℝ) : Prop :=
  nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare (fun z=>χ z • g z))≤
    4*nativeHoferCRRectIntegral a b c d
      (fun z=>nativeHoferCRCoordSquare (χ z • Z z+nativeHoferCRTestCutoffError A χ g z))

theorem native_hofer_CR_actual_inhomogeneous_cutoff_L2
    (A : P→O) (g Z : P→W) (χ : P→ℝ) (a b c d : ℝ)
    (hχ : ContDiff ℝ 1 χ) (hg : ContDiff ℝ 1 g)
    (hχS : tsupport χ⊆Ioo a b×ˢIoo c d)
    (hA : ContinuousOn A (nativeHoferCRClosedRectangle a b c d))
    (hSmall : ∀ z∈nativeHoferCRClosedRectangle a b c d,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ))
    (hEq : EqOn (nativeHoferCRTestResidual A g) Z (nativeHoferCRClosedRectangle a b c d)) :
    NativeHoferCRInhomogeneousCutoffBound A g Z χ a b c d := by
  let w := fun z=>χ z • g z
  have hw : ContDiff ℝ 1 w := hχ.smul hg
  have hSW : tsupport w⊆Ioo a b×ˢIoo c d := (tsupport_smul_subset_left χ g).trans hχS
  have hB := actual_native_hofer_CR_C1_compact_rectangle_L2_absorption A w a b c d hw hSW hA hSmall
  have hE : nativeHoferCRRectIntegral a b c d (nativeHoferCRTestResidualSquare A w)=
      nativeHoferCRRectIntegral a b c d
        (fun z=>nativeHoferCRCoordSquare (χ z • Z z+nativeHoferCRTestCutoffError A χ g z)) := by
    unfold nativeHoferCRRectIntegral
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (native_hofer_CR_rectangle_measurable a b c d)] with z hz
    have hZ : nativeHoferCRTestResidual A g z=Z z :=
      hEq (native_hofer_CR_rectangle_subset_closed a b c d hz)
    change nativeHoferCRCoordSquare (nativeHoferCRTestResidual A (fun z=>χ z • g z) z)=_
    rw [native_hofer_CR_test_cutoff_residual A χ g z
      (hχ.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z),hZ]
    congr 1
    unfold nativeHoferCRTestCutoffError
    abel
  unfold NativeHoferCRInhomogeneousCutoffBound
  rw [←hE]
  exact hB

theorem native_hofer_CR_unit_kernel_sources_square_bound
    (U : NativeHoferCRMollifierSequence) (n : ℕ) (p : P) (ε δ : ℝ)
    (q : P→W) (hq : MemLp q 2 (Measure.restrict ν (ball p ε))) :
    NativeHoferCRLocalSquareBound (ball p δ) (nativeHoferCRLocalSmoothKernel p ε q (U.kernel n))
      (∫ y in ball p ε,‖q y‖^2 ∂ν) := by
  let η := U.kernel n
  have hηc : HasCompactSupport η :=
    (isCompact_closedBall (0:P) (U.radius n)).of_isClosed_subset (isClosed_tsupport η)
      ((U.support_bound n).trans ball_subset_closedBall)
  have hUnit : (∫ y,‖η y‖ ∂ν)=1 := by
    change (∫ y,‖U.kernel n y‖ ∂ν)=1
    simp_rw [Real.norm_of_nonneg (U.nonneg n _)]
    exact U.unit_integral n
  obtain ⟨_hS,hL,hB,_hRt⟩ :=
    native_hofer_CR_local_normalized_kernel_whole_contraction p ε q hq η (U.smooth n) hηc hUnit
  refine ⟨hL.mono_measure Measure.restrict_le_self,?_⟩
  exact (setIntegral_le_integral (MemLp.integrable_norm_pow (p:=2) hL (by decide))
    (ae_of_all _ (fun _=>sq_nonneg _))).trans hB

theorem native_hofer_CR_same_map_base_and_jet_cutoff_energy
    (p : P) (ε δ : ℝ) (A : P→O) (f : P→W) (H : Fin 2→Fin 2→P→W)
    (F : Fin 2→P→W) {K : NNReal} (η : P→ℝ) {ρ : ℝ}
    (hD : NativeHoferCRSameMapDefectBounds p ε δ A f H F K η ρ)
    (hu : ContDiff ℝ ∞ (nativeHoferCRLocalSmoothKernel p ε f η))
    (a b c d : ℝ) (hRect : nativeHoferCRClosedRectangle a b c d⊆ball p δ)
    (hA : ContinuousOn A (ball p δ))
    (hSmall : ∀ z∈ball p δ,‖A z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ))
    (χ : P→ℝ) (hχ : ContDiff ℝ 1 χ) (hχS : tsupport χ⊆Ioo a b×ˢIoo c d) :
    let u := nativeHoferCRLocalSmoothKernel p ε f η
    NativeHoferCRInhomogeneousCutoffBound A u
      (nativeHoferCRLocalKernelCommutator p ε A (nativeHoferCRWeakFirst f 0) η) χ a b c d ∧
    ∀ i,NativeHoferCRInhomogeneousCutoffBound A (nativeHoferCRWeakFirst u i)
      (fun z=>nativeHoferCRLocalSmoothKernel p ε (F i) η z+
        nativeHoferCRLocalKernelCommutator p ε A (H i 0) η z) χ a b c d := by
  dsimp only
  let u := nativeHoferCRLocalSmoothKernel p ε f η
  have h₁ : ContDiff ℝ 1 u := hu.of_le (by simp)
  refine ⟨native_hofer_CR_actual_inhomogeneous_cutoff_L2 A u _ χ a b c d hχ h₁ hχS
    (hA.mono hRect) (fun z hz=>hSmall z (hRect hz)) (fun _ hz=>hD.base_eq (hRect hz)),?_⟩
  intro i
  have hg : ContDiff ℝ 1 (nativeHoferCRWeakFirst u i) :=
    (native_hofer_CR_smooth_actual_partial u hu i).of_le (by simp)
  apply native_hofer_CR_actual_inhomogeneous_cutoff_L2 A _ _ χ a b c d hχ hg hχS
    (hA.mono hRect) (fun z hz=>hSmall z (hRect hz))
  intro x hx
  have hX := hD.jet_eq i (hRect hx)
  change nativeHoferCRTestResidual A (nativeHoferCRWeakFirst u i) x-
    nativeHoferCRLocalSmoothKernel p ε (F i) η x=
      nativeHoferCRLocalKernelCommutator p ε A (H i 0) η x at hX
  change nativeHoferCRTestResidual A (nativeHoferCRWeakFirst u i) x=_
  rw [sub_eq_iff_eq_add] at hX
  exact hX.trans (add_comm _ _)

#print axioms native_hofer_CR_actual_inhomogeneous_cutoff_L2
#print axioms native_hofer_CR_unit_kernel_sources_square_bound
#print axioms native_hofer_CR_same_map_base_and_jet_cutoff_energy
end CannasHarness.Smooth.Ch11HoferNativeBoundary
