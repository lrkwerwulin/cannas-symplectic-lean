import CannasHarness.Chapter28ActualRelativeSmoothPhaseCoboundary
import CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue
import CannasHarness.Chapter29StandardCircleProductManifold
import Mathlib.Geometry.Manifold.Diffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualGeneratingPhaseGlobalMomentGlue
variable {D E H M K : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

def actualNativeMomentOpen (μ : M→E) (hμ : Continuous μ) (U : Set E) (hU : IsOpen U) :
    TopologicalSpace.Opens M := ⟨μ ⁻¹' U,hU.preimage hμ⟩

theorem actualRelativeCircleProductPhase_continuousOn
    (τ : E→K→Circle) (S : Set E) (hτ : ∀ k,ContDiffOn ℝ ∞ (fun x=>(τ x k:ℂ)) S) :
    ContinuousOn τ S := by
  apply continuousOn_pi.mpr
  intro k
  rw [continuousOn_iff_continuous_restrict]
  exact (continuousOn_iff_continuous_restrict.mp (hτ k).continuousOn).subtype_mk
    (fun x=>(τ x k).property)

variable [Fintype K]
variable (IM : ModelWithCorners ℝ D H) [IsManifold IM ∞ M]

/-- Smooth relative complex-valued phase pulls back to a genuine native
Circle-product-valued smooth map on the actual open original moment
patch. Uses the STOCK sphere and product charts, including all relative
boundary points of the original moment base. -/
theorem actualRelativeCircleProductPhase_native_moment_pullback
    (μ : M→E) (hμ : ContMDiff IM 𝓘(ℝ,E) ∞ μ)
    (S U : Set E) (hU : IsOpen U) (hS : ∀ x,μ x∈S)
    (τ : E→K→Circle) (hτ : ∀ k,ContDiffOn ℝ ∞ (fun x=>(τ x k:ℂ)) (S∩U)) :
    letI := standardCircleProductChartedSpace K
    ContMDiff IM 𝓘(ℝ,CircleProductModel K) ∞
      (fun x : actualNativeMomentOpen μ hμ.continuous U hU=>τ (μ x)) := by
  letI := standardCircleProductChartedSpace K
  let V := actualNativeMomentOpen μ hμ.continuous U hU
  apply standardCircleProduct_contMDiff_of_coords K IM
  intro k
  let m (x:V) := μ (x:M)
  have hm : ContMDiff IM 𝓘(ℝ,E) ∞ m := hμ.comp contMDiff_subtype_val
  have hMaps : MapsTo m univ (S∩U) := fun x _=>⟨hS x,x.property⟩
  have hC : ContMDiff IM 𝓘(ℝ,ℂ) ∞ (fun x:V=>(τ (m x) k:ℂ)) :=
    contMDiffOn_univ.mp ((hτ k).contMDiffOn.comp hm.contMDiffOn hMaps)
  letI := finrank_real_complex_fact'
  exact hC.codRestrict_sphere (fun x=>(τ (m x) k).property)

variable [MulAction (K→Circle) M] [ContinuousSMul (K→Circle) M]

/-- Actual original moment gauge with both native smooth directions:
a homeomorphism between the literal open patch subtype and itself,
upgraded to the identical stock native diffeomorphism. -/
theorem actualNativeRelativeMomentTargetGauge_smooth
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (𝓘(ℝ,CircleProductModel K).prod IM) IM ∞
         (fun p : (K→Circle)×M=>p.1•p.2))
    (μ : M→E) (hμ : ContMDiff IM 𝓘(ℝ,E) ∞ μ) (hInv : ∀ a : K→Circle,∀ x,μ (a•x)=μ x)
    (S U : Set E) (hU : IsOpen U) (hS : ∀ x,μ x∈S)
    (τ : E→K→Circle) (hτ : ∀ k,ContDiffOn ℝ ∞ (fun x=>(τ x k:ℂ)) (S∩U)) :
    let V := actualNativeMomentOpen μ hμ.continuous U hU
    let A : V≃ₜV := actualMomentTargetGauge μ hμ.continuous hInv S U hS τ
      (actualRelativeCircleProductPhase_continuousOn τ (S∩U) hτ)
    ContMDiff IM IM ∞ A ∧ ContMDiff IM IM ∞ A.symm := by
  letI := standardCircleProductChartedSpace K
  letI := standardCircleProductLieGroup K
  let V := actualNativeMomentOpen μ hμ.continuous U hU
  let A : V≃ₜV := actualMomentTargetGauge μ hμ.continuous hInv S U hS τ
    (actualRelativeCircleProductPhase_continuousOn τ (S∩U) hτ)
  have hT := actualRelativeCircleProductPhase_native_moment_pullback IM μ hμ S U hU hS τ hτ
  have hId : ContMDiff IM IM ∞ (Subtype.val : V→M) := contMDiff_subtype_val
  change ContMDiff IM IM ∞ A ∧ ContMDiff IM IM ∞ A.symm
  refine ⟨(ContMDiff.subtypeVal_comp_iff V A).mp ?_,(ContMDiff.subtypeVal_comp_iff V A.symm).mp ?_⟩
  · change ContMDiff IM IM ∞ (fun x:V=>(τ (μ (x:M)))⁻¹ • (x:M))
    exact hAct.comp (hT.inv.prodMk hId)
  · change ContMDiff IM IM ∞ (fun x:V=>τ (μ (x:M)) • (x:M))
    exact hAct.comp (hT.prodMk hId)

end CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
