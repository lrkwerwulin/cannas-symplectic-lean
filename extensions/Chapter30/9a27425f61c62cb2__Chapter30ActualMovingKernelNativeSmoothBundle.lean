import CannasHarness.Chapter30ActualMovingKernelNativeVectorBundle
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The actual kernel bundle with its unchanged native atlas is C^n

The given projection family is C^n on one actual open normed model.
We enrich the exact earlier vector bundle with the stock smoothness
mixin; no topology, atlas, fibres, or coordinate changes are replaced.
-/

namespace Cannas.ActualMovingKernel

open Set Topology Bundle TopologicalSpace
open scoped ContDiff Manifold Cannas.ActualMovingKernel

/-- The stock Opens atlas, displayed on the same underlying set subtype used
by the earlier topological bundle. No chart data are chosen here. -/
@[implicit_reducible]
noncomputable def kernelBundleOpensChartedSpace {X : Type*} [TopologicalSpace X] (U : Opens X) :
    ChartedSpace X ↥(U : Set X) :=
  TopologicalSpace.Opens.instChartedSpace (H := X) U

variable {X E F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (P : X → E →L[ℝ] E) (U : Opens X) {n : ℕ∞ω}
  (hP : ContDiffOn ℝ n P (U : Set X))
  (idem : ∀ x ∈ (U : Set X), P x * P x = P x)
  (mark : ∀ a : U, kernelBundleFiber P (U : Set X) a ≃L[ℝ] F)

include hP in
theorem kernelMarkedCoefficient_contDiffOn (a b : U) :
    ContDiffOn ℝ n (kernelBundleMarkedCoefficient P (U : Set X) idem mark a b)
      (kernelOverlap P (U : Set X) a.1 b.1) :=
  (contDiffOn_const.clm_comp
    (kernelChange_contDiffOn P (U : Set X) a.1 b.1 hP (idem b.1 b.2))).clm_comp contDiffOn_const

/-- The native coordinate change on the actual opens-manifold base. -/
theorem kernelNativeCoordChange_contMDiffOn (a b : U) :
    ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, F →L[ℝ] F) n
      (fun z : U =>
        ((kernelBundleTrivialization P (U : Set X) a U.2 hP.continuousOn idem (mark a)).coordChangeL
          ℝ (kernelBundleTrivialization P (U : Set X) b U.2 hP.continuousOn idem (mark b)) z :
            F →L[ℝ] F))
      (kernelBundleWindow P (U : Set X) a ∩ kernelBundleWindow P (U : Set X) b) := by
  have hc := (kernelMarkedCoefficient_contDiffOn P U hP idem mark a b).contMDiffOn
  have hVal : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, X) n (Subtype.val : U → X) :=
    contMDiff_subtype_val
  exact (hc.comp hVal.contMDiffOn (fun _ hz => hz)).congr
    (fun z hz => kernelBundleCoordChange_exact P (U : Set X) U.2 hP.continuousOn idem mark a b z hz)

/-- The exact earlier fibre bundle and the exact earlier vector bundle,
with the stock C^n mixin (in particular n = infinity). -/
theorem kernelBundleContMDiffVectorBundle :
    letI := kernelBundleOpensChartedSpace U
    letI := kernelBundleFiberBundle P (U : Set X) U.2 hP.continuousOn idem mark
    letI := kernelBundleVectorBundle P (U : Set X) U.2 hP.continuousOn idem mark
    ContMDiffVectorBundle n F (kernelBundleFiber P (U : Set X)) 𝓘(ℝ, X) := by
  letI := kernelBundleOpensChartedSpace U
  letI := kernelBundleFiberBundle P (U : Set X) U.2 hP.continuousOn idem mark
  letI := kernelBundleVectorBundle P (U : Set X) U.2 hP.continuousOn idem mark
  constructor
  intro e e' he he'
  have hm : e ∈ Set.range
      (fun a : U => kernelBundleTrivialization P (U : Set X) a U.2 hP.continuousOn idem (mark a)) :=
    he.out
  have hm' : e' ∈ Set.range
      (fun a : U => kernelBundleTrivialization P (U : Set X) a U.2 hP.continuousOn idem (mark a)) :=
    he'.out
  obtain ⟨a,rfl⟩ := hm
  obtain ⟨b,rfl⟩ := hm'
  exact kernelNativeCoordChange_contMDiffOn P U hP idem mark a b

/-- The usual stock total-space manifold uses the actual inherited topology
and exactly the earlier native bundle atlas. -/
theorem kernelBundleTotal_isManifold :
    letI := kernelBundleOpensChartedSpace U
    letI := kernelBundleFiberBundle P (U : Set X) U.2 hP.continuousOn idem mark
    IsManifold (𝓘(ℝ, X).prod 𝓘(ℝ, F)) n (kernelBundleTotal P (U : Set X) F) := by
  letI := kernelBundleOpensChartedSpace U
  letI := kernelBundleFiberBundle P (U : Set X) U.2 hP.continuousOn idem mark
  letI := kernelBundleVectorBundle P (U : Set X) U.2 hP.continuousOn idem mark
  letI := kernelBundleContMDiffVectorBundle P U hP idem mark
  letI : IsManifold 𝓘(ℝ, X) n ↥(U : Set X) := inferInstanceAs (IsManifold 𝓘(ℝ, X) n U)
  exact Bundle.TotalSpace.isManifold F (kernelBundleFiber P (U : Set X))

/-- Finite-dimensional, preconnected instance with the actual kernel at a₀
as model. The model identifications again come from the true rank result. -/
theorem kernelConnectedContMDiffVectorBundle [FiniteDimensional ℝ E] [PreconnectedSpace U] (a₀ : U) :
    letI := kernelBundleOpensChartedSpace U
    letI := kernelConnectedFiberBundle P (U : Set X) U.2 hP.continuousOn idem a₀
    letI := kernelConnectedVectorBundle P (U : Set X) U.2 hP.continuousOn idem a₀
    ContMDiffVectorBundle n (kernelBundleFiber P (U : Set X) a₀)
      (kernelBundleFiber P (U : Set X)) 𝓘(ℝ, X) :=
  kernelBundleContMDiffVectorBundle P U hP idem
    (kernelConnectedModelMarking P (U : Set X) hP.continuousOn idem a₀)

end Cannas.ActualMovingKernel
