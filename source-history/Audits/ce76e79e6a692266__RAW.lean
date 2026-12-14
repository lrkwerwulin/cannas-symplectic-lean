import CannasHarness.Chapter30ActualMovingKernelNativeSmoothBundle

namespace Cannas.ActualMovingKernel.NativeSmoothRaw

open Set Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Cannas.ActualMovingKernel

section Literal

variable {X E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (P : X → E →L[ℝ] E) (U : Opens X) (hs : ContDiffOn ℝ ∞ P (U : Set X))
  (idem : ∀ x ∈ (U : Set X), P x * P x = P x)
  (mark : ∀ a : U, kernelBundleFiber P (U : Set X) a ≃L[ℝ] F)

example (a b : U) : ContDiffOn ℝ ∞
    (fun z : X => ((mark b : kernelBundleFiber P (U : Set X) b →L[ℝ] F).comp
      (kernelChange P a.1 b.1 (idem b.1 b.2) z)).comp
      ((mark a).symm : F →L[ℝ] kernelBundleFiber P (U : Set X) a))
    (kernelWindow P (U : Set X) a.1 ∩ kernelWindow P (U : Set X) b.1) :=
  kernelMarkedCoefficient_contDiffOn P U hs idem mark a b

example (a b : U) :
    ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, F →L[ℝ] F) ∞
      (fun z : U =>
        ((kernelBundleTrivialization P (U : Set X) a U.2 hs.continuousOn idem (mark a)).coordChangeL
          ℝ (kernelBundleTrivialization P (U : Set X) b U.2 hs.continuousOn idem (mark b)) z :
            F →L[ℝ] F))
      (kernelBundleWindow P (U : Set X) a ∩ kernelBundleWindow P (U : Set X) b) :=
  kernelNativeCoordChange_contMDiffOn P U hs idem mark a b

example :
    letI := kernelBundleOpensChartedSpace U
    letI : TopologicalSpace (Bundle.TotalSpace F (fun a : U => ↥(P a.1).ker)) :=
      actualKernelBundleTopology P (U : Set X) F
    letI : FiberBundle F (fun a : U => ↥(P a.1).ker) :=
      kernelBundleFiberBundle P (U : Set X) U.2 hs.continuousOn idem mark
    letI : VectorBundle ℝ F (fun a : U => ↥(P a.1).ker) :=
      kernelBundleVectorBundle P (U : Set X) U.2 hs.continuousOn idem mark
    ContMDiffVectorBundle ∞ F (fun a : U => ↥(P a.1).ker) 𝓘(ℝ, X) :=
  kernelBundleContMDiffVectorBundle P U hs idem mark

example :
    letI := kernelBundleOpensChartedSpace U
    letI : TopologicalSpace (Bundle.TotalSpace F (fun a : U => ↥(P a.1).ker)) :=
      actualKernelBundleTopology P (U : Set X) F
    letI : FiberBundle F (fun a : U => ↥(P a.1).ker) :=
      kernelBundleFiberBundle P (U : Set X) U.2 hs.continuousOn idem mark
    IsManifold (𝓘(ℝ, X).prod 𝓘(ℝ, F)) ∞
      (Bundle.TotalSpace F (fun a : U => ↥(P a.1).ker)) :=
  kernelBundleTotal_isManifold P U hs idem mark

example (a : U) :
    letI := kernelBundleOpensChartedSpace U
    letI := kernelBundleFiberBundle P (U : Set X) U.2 hs.continuousOn idem mark
    letI := kernelBundleVectorBundle P (U : Set X) U.2 hs.continuousOn idem mark
    letI := kernelBundleContMDiffVectorBundle P U hs idem mark
    trivializationAt F (kernelBundleFiber P (U : Set X)) a =
      kernelBundleTrivialization P (U : Set X) a U.2 hs.continuousOn idem (mark a) :=
  rfl

example :
    letI := kernelBundleOpensChartedSpace U
    letI := kernelBundleFiberBundle P (U : Set X) U.2 hs.continuousOn idem mark
    letI := kernelBundleVectorBundle P (U : Set X) U.2 hs.continuousOn idem mark
    ContMDiff 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F)) ∞
      (zeroSection F (kernelBundleFiber P (U : Set X))) := by
  letI := kernelBundleOpensChartedSpace U
  letI := kernelBundleFiberBundle P (U : Set X) U.2 hs.continuousOn idem mark
  letI := kernelBundleVectorBundle P (U : Set X) U.2 hs.continuousOn idem mark
  exact contMDiff_zeroSection ℝ (kernelBundleFiber P (U : Set X))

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

private theorem A_smooth : ContDiff ℝ ∞ A :=
  contDiff_const.clm_comp (contDiff_const.add (contDiff_id.smul contDiff_const))

private def U₀ : Opens ℝ := ⟨univ, isOpen_univ⟩

local instance : PreconnectedSpace U₀ :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_univ

private def a₀ : U₀ := ⟨0,mem_univ 0⟩

example :
    letI := kernelBundleOpensChartedSpace U₀
    letI : PreconnectedSpace ↥(U₀ : Set ℝ) := inferInstanceAs (PreconnectedSpace U₀)
    letI := kernelConnectedFiberBundle A (U₀ : Set ℝ) U₀.2 A_smooth.continuous.continuousOn
      (fun x _ => A_idem x) a₀
    letI := kernelConnectedVectorBundle A (U₀ : Set ℝ) U₀.2 A_smooth.continuous.continuousOn
      (fun x _ => A_idem x) a₀
    ContMDiffVectorBundle ∞ (kernelBundleFiber A (U₀ : Set ℝ) a₀)
      (kernelBundleFiber A (U₀ : Set ℝ)) 𝓘(ℝ, ℝ) :=
  kernelConnectedContMDiffVectorBundle A U₀ A_smooth.contDiffOn (fun x _ => A_idem x) a₀

example : A 1 (0,1) ≠ 0 := by
  intro h
  have h' := congrArg Prod.fst h
  simp [A_apply] at h'

end GenuinelyMoving

#print axioms kernelMarkedCoefficient_contDiffOn
#print axioms kernelNativeCoordChange_contMDiffOn
#print axioms kernelBundleContMDiffVectorBundle
#print axioms kernelBundleTotal_isManifold
#print axioms kernelConnectedContMDiffVectorBundle

end Cannas.ActualMovingKernel.NativeSmoothRaw
