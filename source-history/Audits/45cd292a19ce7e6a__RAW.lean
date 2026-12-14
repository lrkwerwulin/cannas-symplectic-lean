import CannasHarness.Chapter30ActualMovingKernelNativeVectorBundle

namespace Cannas.ActualMovingKernel.NativeBundleRaw

open Set Topology Bundle
open scoped Cannas.ActualMovingKernel

section Literal

variable {X E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (P : X → E →L[ℝ] E) (U : Set X)
  (hU : IsOpen U) (hP : ContinuousOn P U)
  (idem : ∀ x ∈ U, P x * P x = P x)
  (mark : ∀ b : U, kernelBundleFiber P U b ≃L[ℝ] F)

example :
    Bundle.TotalSpace F (fun b : U => ↥(P b.1).ker) ≃ₜ {w : U × E // P w.1.1 w.2 = 0} :=
  kernelBundleAsSubset P U F

example (q : kernelBundleTotal P U F) :
    (kernelBundleAsSubset P U F q).1 = (q.proj, q.2.1) := rfl

example (b : U) :
    IsInducing (@Bundle.TotalSpace.mk U F (kernelBundleFiber P U) b) :=
  kernelBundleMk_isInducing P U F b

example (a : U) :
    (kernelBundleTrivialization P U a hU hP idem (mark a)).baseSet =
      (Subtype.val : U → X) ⁻¹' (U ∩ {x | IsUnit (P x * P a.1 + (1-P x) * (1-P a.1))}) :=
  rfl

example (a b : U) :
    ContinuousOn (fun z =>
      ((kernelBundleTrivialization P U a hU hP idem (mark a)).coordChangeL ℝ
        (kernelBundleTrivialization P U b hU hP idem (mark b)) z : F →L[ℝ] F))
      (kernelBundleWindow P U a ∩ kernelBundleWindow P U b) :=
  kernelBundleCoordChange_continuousOn P U hU hP idem mark a b

example (a b z : U) (hz : z ∈ kernelBundleWindow P U a ∩ kernelBundleWindow P U b) :
    ((kernelBundleTrivialization P U a hU hP idem (mark a)).coordChangeL ℝ
      (kernelBundleTrivialization P U b hU hP idem (mark b)) z : F →L[ℝ] F) =
      ((mark b : kernelBundleFiber P U b →L[ℝ] F).comp
        (kernelChange P a.1 b.1 (idem b.1 b.2) z.1)).comp
          ((mark a).symm : F →L[ℝ] kernelBundleFiber P U a) :=
  kernelBundleCoordChange_exact P U hU hP idem mark a b z hz

noncomputable example : FiberBundle F (kernelBundleFiber P U) :=
  kernelBundleFiberBundle P U hU hP idem mark

example :
    letI := kernelBundleFiberBundle P U hU hP idem mark
    VectorBundle ℝ F (kernelBundleFiber P U) :=
  kernelBundleVectorBundle P U hU hP idem mark

end Literal

section GenuinelyMoving

private abbrev V := ℝ × ℝ

private noncomputable def A (x : ℝ) : V →L[ℝ] V :=
  (ContinuousLinearMap.inl ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ ℝ ℝ + x • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem A_apply (x : ℝ) (v : V) :
    A x v = (v.1 + x * v.2, 0) := by
  simp [A, smul_eq_mul]

private theorem A_idem (x : ℝ) : A x * A x = A x := by
  apply ContinuousLinearMap.ext
  intro v
  change A x (A x v) = A x v
  simp [A_apply]

private theorem A_smooth : ContDiff ℝ ⊤ A :=
  contDiff_const.clm_comp (contDiff_const.add (contDiff_id.smul contDiff_const))

private abbrev U₀ := (Set.univ : Set ℝ)

local instance : PreconnectedSpace U₀ :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_univ

private def a₀ : U₀ := ⟨0,mem_univ 0⟩

example :
    letI := kernelConnectedFiberBundle A U₀ isOpen_univ A_smooth.continuous.continuousOn
      (fun x _ => A_idem x) a₀
    VectorBundle ℝ (kernelBundleFiber A U₀ a₀) (kernelBundleFiber A U₀) :=
  kernelConnectedVectorBundle A U₀ isOpen_univ A_smooth.continuous.continuousOn (fun x _ => A_idem x) a₀

example : A 1 (0,1) ≠ 0 := by
  intro h
  have h' := congrArg Prod.fst h
  simp [A_apply] at h'

end GenuinelyMoving

#print axioms actualKernelBundleTopology
#print axioms kernelBundlePoint_isInducing
#print axioms kernelBundleMk_isInducing
#print axioms kernelBundleAsSubset
#print axioms kernelBundleEquivOn
#print axioms kernelBundleOut_mk
#print axioms kernelBundleIn_mk
#print axioms kernelBundleOut_continuousOn
#print axioms kernelBundleIn_continuousOn
#print axioms kernelBundleTrivialization
#print axioms kernelBundleTrivialization_isLinear
#print axioms kernelBundleFiberBundle
#print axioms kernelBundleMarkedCoefficient_continuousOn
#print axioms kernelBundleCoordChange_exact
#print axioms kernelBundleCoordChange_continuousOn
#print axioms kernelBundleVectorBundle
#print axioms kernelConnectedModelMarking
#print axioms kernelConnectedFiberBundle
#print axioms kernelConnectedVectorBundle

end Cannas.ActualMovingKernel.NativeBundleRaw
