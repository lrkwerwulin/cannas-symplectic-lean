import CannasHarness.Chapter11HoferNativeReflectedCRUniformTangentialForcing

/-! Approximate one true L² weak-vector jet by one actual smooth map
and both of its actual derivatives. Only interior tests of the
mollification are used to identify the derivatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17400000
set_option synthInstance.maxHeartbeats 970000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

structure NativeHoferCRWeakPairMollifiedJets
    (η : NativeHoferCRMollifierSequence) (p : P) (ε δ : ℝ)
    (q : P→W) (H : Fin 2→P→W) : Prop where
  smooth : ∀ n,ContDiff ℝ ∞ (nativeHoferCRLocalSmoothKernel p ε q (η.kernel n))
  value : NativeHoferCRLocalStrongL2 (ball p δ)
    (fun n=>nativeHoferCRLocalSmoothKernel p ε q (η.kernel n)) q
  derivatives : ∀ i,NativeHoferCRLocalStrongL2 (ball p δ)
    (fun n=>nativeHoferCRWeakFirst (nativeHoferCRLocalSmoothKernel p ε q (η.kernel n)) i) (H i)

theorem native_hofer_CR_weak_pair_actual_mollified_jets
    (η : NativeHoferCRMollifierSequence) (p : P) (ε δ : ℝ) (hδε : δ<ε)
    (q : P→W) (H : Fin 2→P→W)
    (hq : MemLp q 2 (Measure.restrict ν (ball p ε)))
    (hH : ∀ i,MemLp (H i) 2 (Measure.restrict ν (ball p ε)))
    (hW : ∀ (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) q (H i) φ (nativeHoferCRWeakAxis i)) :
    NativeHoferCRWeakPairMollifiedJets η p ε δ q H := by
  let g := fun n=>nativeHoferCRLocalSmoothKernel p ε q (η.kernel n)
  have hS (n : ℕ) : tsupport (η.kernel n)⊆closedBall (0:P) (η.radius n) :=
    (η.support_bound n).trans ball_subset_closedBall
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    native_hofer_CR_kernel_smooth_of_L2 p ε q hq (η.kernel n) (η.smooth n)
      ((isCompact_closedBall (0:P) (η.radius n)).of_isClosed_subset (isClosed_tsupport _) (hS n))
  have hr := (tendsto_order.mp η.radius_decay).2 _ (sub_pos.mpr hδε)
  have hμ := Measure.restrict_mono_set ν (ball_subset_ball (x:=p) hδε.le)
  refine ⟨hg,native_hofer_CR_restricted_kernel_strong_L2_on_subball η p ε δ hδε.le q hq,?_⟩
  intro j
  refine native_hofer_CR_local_strong_L2_eventual_congr (ball p δ) measurableSet_ball _ _ (H j)
    (native_hofer_CR_restricted_kernel_strong_L2_on_subball η p ε δ hδε.le (H j) (hH j))
    (fun n=>(native_hofer_CR_continuous_map_memLp_two_on_ball _
      (native_hofer_CR_smooth_actual_partial (g n) (hg n) j).continuous p δ).sub
      ((hH j).mono_measure hμ)) ?_
  filter_upwards [hr] with n hn
  intro z hz
  exact native_hofer_CR_interior_weak_kernel_derivative p ε q (H j) hq _ (hW j) (η.kernel n)
    ((η.smooth n).of_le (by simp)) (η.radius n) (hS n) z (by linarith [mem_ball.mp hz])

theorem native_hofer_CR_strong_L2_limit_of_ae_eq
    (S : Set P) (g : ℕ→P→W) (q Q : P→W)
    (h : NativeHoferCRLocalStrongL2 S g q) (hEq : q=ᵐ[Measure.restrict ν S] Q) :
    NativeHoferCRLocalStrongL2 S g Q := by
  refine ⟨fun n=>?_,h.2.congr ?_⟩
  · exact (memLp_congr_ae (hEq.mono (fun x hx=>
      show g n x-q x=g n x-Q x from congrArg (fun y=>g n x-y) hx))).mp (h.1 n)
  · intro n
    apply integral_congr_ae
    exact hEq.mono (fun x hx=>congrArg (fun y=>‖g n x-y‖^2) hx)

#print axioms native_hofer_CR_weak_pair_actual_mollified_jets
#print axioms native_hofer_CR_strong_L2_limit_of_ae_eq
end CannasHarness.Smooth.Ch11HoferNativeBoundary
