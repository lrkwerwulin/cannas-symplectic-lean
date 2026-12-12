import CannasHarness.Chapter11HoferNativeCRLocalSmoothKernel

/-! Use the actual translated kernel as a genuine weak test.
Its whole support stays in the original ball; the source
translation has derivative minus identity in the test variable. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 720000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRTranslatedKernelTest (η : P→ℝ) (x : P) : P→ℝ := fun y=>η (x-y)

theorem native_hofer_CR_kernel_support_controls_distance
    (η : P→ℝ) (ρ : ℝ) (hs : tsupport η⊆closedBall (0:P) ρ) (x y : P)
    (h : x-y∈tsupport η) :
    dist y x≤ρ := by
  have hh : ‖x-y‖≤ρ := by simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hs h
  simpa only [dist_comm y x,dist_eq_norm] using hh

theorem native_hofer_CR_translated_kernel_test_support
    (p x : P) (ε ρ : ℝ) (hx : dist x p+ρ<ε)
    (η : P→ℝ) (hs : tsupport η⊆closedBall (0:P) ρ) :
    tsupport (nativeHoferCRTranslatedKernelTest η x)⊆ball p ε := by
  have hc : Continuous (fun y : P=>x-y) := continuous_const.sub continuous_id
  have hpre : support (nativeHoferCRTranslatedKernelTest η x)⊆(fun y=>x-y) ⁻¹' tsupport η := by
    intro y hy
    exact subset_tsupport η hy
  have hcl : tsupport (nativeHoferCRTranslatedKernelTest η x)⊆(fun y=>x-y) ⁻¹' tsupport η :=
    closure_minimal hpre ((isClosed_tsupport η).preimage hc)
  intro y hy
  have hdist := native_hofer_CR_kernel_support_controls_distance η ρ hs x y (hcl hy)
  exact mem_ball.mpr ((dist_triangle y x p).trans_lt (by linarith))

theorem native_hofer_CR_translated_kernel_test_C1
    (η : P→ℝ) (hη : ContDiff ℝ 1 η) (x : P) :
    ContDiff ℝ 1 (nativeHoferCRTranslatedKernelTest η x) :=
  hη.comp (contDiff_const.sub contDiff_id)

theorem native_hofer_CR_translated_kernel_test_jet
    (η : P→ℝ) (hη : ContDiff ℝ 1 η) (x y e : P) :
    fderiv ℝ (nativeHoferCRTranslatedKernelTest η x) y e= -(fderiv ℝ η (x-y) e) := by
  have hAff : HasFDerivAt (fun y : P=>x-y) (-(ContinuousLinearMap.id ℝ P)) y := by
    exact (hasFDerivAt_id y).const_sub x
  have hComp : HasFDerivAt (nativeHoferCRTranslatedKernelTest η x)
      ((fderiv ℝ η (x-y)).comp (-(ContinuousLinearMap.id ℝ P))) y :=
    (hη.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y hAff
  rw [hComp.fderiv]
  change fderiv ℝ η (x-y) (-e)=_
  exact map_neg _ _

theorem native_hofer_CR_interior_weak_kernel_derivative
    (p : P) (ε : ℝ) (q H : P→W) (hq : MemLp q 2 (Measure.restrict ν (ball p ε))) (e : P)
    (hWeak : ∀ ψ : P→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) q H ψ e)
    (η : P→ℝ) (hη : ContDiff ℝ 1 η) (ρ : ℝ)
    (hηS : tsupport η⊆closedBall (0:P) ρ) (x : P) (hx : dist x p+ρ<ε) :
    fderiv ℝ (nativeHoferCRLocalSmoothKernel p ε q η) x e=nativeHoferCRLocalSmoothKernel p ε H η x := by
  let μ := Measure.restrict ν (ball p ε)
  let ψ := nativeHoferCRTranslatedKernelTest η x
  have hηc : HasCompactSupport η :=
    (isCompact_closedBall (0:P) ρ).of_isClosed_subset (isClosed_tsupport η) hηS
  have hW := hWeak ψ (native_hofer_CR_translated_kernel_test_C1 η hη x)
    (native_hofer_CR_translated_kernel_test_support p x ε ρ hx η hηS)
  have hT := hW.2.2
  change (∫ y,ψ y • H y ∂μ)= -(∫ y,fderiv ℝ ψ y e • q y ∂μ) at hT
  have hEq : (fun y=>fderiv ℝ ψ y e • q y)=(fun y=> -(fderiv ℝ η (x-y) e • q y)) := by
    funext y
    rw [native_hofer_CR_translated_kernel_test_jet η hη x y e,neg_smul]
  rw [hEq,integral_neg,neg_neg] at hT
  exact (native_hofer_CR_kernel_derivative_on_kernel p ε q hq η hη hηc x e).trans
    (hT.symm.trans (native_hofer_CR_kernel_eq_actual_restricted_integral p ε H η x).symm)

#print axioms native_hofer_CR_translated_kernel_test_support
#print axioms native_hofer_CR_translated_kernel_test_jet
#print axioms native_hofer_CR_interior_weak_kernel_derivative
end CannasHarness.Smooth.Ch11HoferNativeBoundary
