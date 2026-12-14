import CannasHarness.Chapter30ActualMovingKernelVectorTrivialization
import CannasHarness.Chapter30ActualMovingKernelRank
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A stock topological real vector bundle, on the actual kernel subset

The atlas is built on the inherited topology already fixed by the actual
base and ambient vector. The transition used by the *stock* VectorBundle
field is compared to the exact earlier operator product, in operator norm.
-/

namespace Cannas.ActualMovingKernel

open Set Topology Bundle
open scoped Ring ContDiff Cannas.ActualMovingKernel

variable {X E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (P : X → E →L[ℝ] E) (U : Set X)
  (hU : IsOpen U) (hP : ContinuousOn P U)
  (idem : ∀ x ∈ U, P x * P x = P x)
  (mark : ∀ a : U, kernelBundleFiber P U a ≃L[ℝ] F)

@[implicit_reducible]
noncomputable def kernelBundleFiberBundle : FiberBundle F (kernelBundleFiber P U) where
  totalSpaceMk_isInducing' := kernelBundleMk_isInducing P U F
  trivializationAtlas' := Set.range (fun a => kernelBundleTrivialization P U a hU hP idem (mark a))
  trivializationAt' a := kernelBundleTrivialization P U a hU hP idem (mark a)
  mem_baseSet_trivializationAt' a := kernelBundleWindow_mem P U a idem
  trivialization_mem_atlas' a := ⟨a, rfl⟩

noncomputable def kernelBundleMarkedCoefficient (a b : U) (x : X) : F →L[ℝ] F :=
  ((mark b : kernelBundleFiber P U b →L[ℝ] F).comp
    (kernelChange P a.1 b.1 (idem b.1 b.2) x)).comp
    ((mark a).symm : F →L[ℝ] kernelBundleFiber P U a)

include hP in
theorem kernelBundleMarkedCoefficient_continuousOn (a b : U) :
    ContinuousOn (kernelBundleMarkedCoefficient P U idem mark a b)
      (kernelOverlap P U a.1 b.1) :=
  ((contDiffOn_const.clm_comp
    (kernelChange_contDiffOn P U a.1 b.1 (contDiffOn_zero.mpr hP)
      (idem b.1 b.2))).clm_comp contDiffOn_const).continuousOn

/-- Comparing the actual stock coordinate change with the old operator
product; only the two fixed identifications of the reference fibres surround it. -/
theorem kernelBundleCoordChange_exact (a b z : U)
    (hz : z ∈ kernelBundleWindow P U a ∩ kernelBundleWindow P U b) :
    ((kernelBundleTrivialization P U a hU hP idem (mark a)).coordChangeL ℝ
      (kernelBundleTrivialization P U b hU hP idem (mark b)) z : F →L[ℝ] F)
        = kernelBundleMarkedCoefficient P U idem mark a b z.1 := by
  apply ContinuousLinearMap.ext
  intro v
  change (kernelBundleTrivialization P U a hU hP idem (mark a)).coordChangeL ℝ
    (kernelBundleTrivialization P U b hU hP idem (mark b)) z v =
      mark b (kernelChange P a.1 b.1 (idem b.1 b.2) z.1 ((mark a).symm v))
  rw [Trivialization.coordChangeL_apply' _ _ hz v]
  change (kernelBundleOut P U b idem (mark b)
    (kernelBundleIn P U a idem (mark a) (z,v))).2 = _
  rw [kernelBundleIn_mk P U a idem (mark a) hz.1 v, kernelBundleOut_mk P U b idem (mark b) hz.2]
  apply congrArg (fun y : kernelBundleFiber P U b => mark b y)
  apply Subtype.ext
  exact (kernelChange_value P U a.1 b.1 (idem a.1 a.2) (idem b.1 b.2) idem
    ⟨hz.1,hz.2⟩ ((mark a).symm v)).symm

theorem kernelBundleCoordChange_continuousOn (a b : U) :
    ContinuousOn (fun z =>
      ((kernelBundleTrivialization P U a hU hP idem (mark a)).coordChangeL ℝ
        (kernelBundleTrivialization P U b hU hP idem (mark b)) z : F →L[ℝ] F))
      (kernelBundleWindow P U a ∩ kernelBundleWindow P U b) := by
  have h := (kernelBundleMarkedCoefficient_continuousOn P U hP idem mark a b).comp
    (continuous_subtype_val.continuousOn (s := kernelBundleWindow P U a ∩ kernelBundleWindow P U b))
    (fun _ hz => hz)
  exact h.congr (fun z hz => kernelBundleCoordChange_exact P U hU hP idem mark a b z hz)

/-- The actual native vector-bundle structure on the inherited topology. -/
theorem kernelBundleVectorBundle :
    letI := kernelBundleFiberBundle P U hU hP idem mark
    VectorBundle ℝ F (kernelBundleFiber P U) := by
  letI := kernelBundleFiberBundle P U hU hP idem mark
  refine { trivialization_linear' := ?linearity, continuousOn_coordChange' := ?transition }
  case linearity =>
    intro e he
    have hm : e ∈ Set.range (fun a => kernelBundleTrivialization P U a hU hP idem (mark a)) :=
      he.out
    obtain ⟨a,rfl⟩ := hm
    exact kernelBundleTrivialization_isLinear P U a hU hP idem (mark a)
  case transition =>
    intro e e' he he'
    have hm : e ∈ Set.range (fun a => kernelBundleTrivialization P U a hU hP idem (mark a)) :=
      he.out
    have hm' : e' ∈ Set.range (fun a => kernelBundleTrivialization P U a hU hP idem (mark a)) :=
      he'.out
    obtain ⟨a,rfl⟩ := hm
    obtain ⟨b,rfl⟩ := hm'
    exact kernelBundleCoordChange_continuousOn P U hU hP idem mark a b

section ConnectedModel

variable [FiniteDimensional ℝ E] [PreconnectedSpace U] (a₀ : U)

/-- Pick only pointwise identifications of the fixed kernels. The common
dimension is a consequence of the actual rank theorem on the base. No
choice of a smooth or continuous family of fibre identifications is used. -/
noncomputable def kernelConnectedModelMarking (b : U) :
    kernelBundleFiber P U b ≃L[ℝ] kernelBundleFiber P U a₀ := by
  have hdim := IsLocallyConstant.apply_eq_of_preconnectedSpace
    (kernelFinrank_isLocallyConstant P U hP idem) b a₀
  exact (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim).some.toContinuousLinearEquiv

@[implicit_reducible]
noncomputable def kernelConnectedFiberBundle :
    FiberBundle (kernelBundleFiber P U a₀) (kernelBundleFiber P U) :=
  kernelBundleFiberBundle P U hU hP idem (kernelConnectedModelMarking P U hP idem a₀)

theorem kernelConnectedVectorBundle :
    letI := kernelConnectedFiberBundle P U hU hP idem a₀
    VectorBundle ℝ (kernelBundleFiber P U a₀) (kernelBundleFiber P U) :=
  kernelBundleVectorBundle P U hU hP idem (kernelConnectedModelMarking P U hP idem a₀)

end ConnectedModel

end Cannas.ActualMovingKernel
