import CannasHarness.Chapter28ActualStockPeriodActionJet
import CannasHarness.CodexAIGCMomentMaps
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockPeriodScalarCurve
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (K→Circle) M]
local notation "V₀" => K→ℝ
local notation "T₀" => K→Circle
local notation "Iᵀ" => 𝓘(ℝ,CircleProductModel K)
local notation "Iᴹ" => 𝓘(ℝ,E)

theorem actualStockPeriodGenerator_eq_scalar_curve
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (Iᵀ.prod Iᴹ) Iᴹ ∞ (fun p : T₀×M↦p.1•p.2))
    (r : V₀) (x : M) :
    actualStockPeriodGenerator (K:=K) (E:=E) x r =
      mfderiv 𝓘(ℝ,ℝ) Iᴹ (fun t : ℝ↦actualStockPeriodExp (t•r)•x) 0 (1:ℝ) := by
  letI := standardCircleProductChartedSpace K
  let F : V₀→M := fun v↦actualStockPeriodExp v•x
  let L : ℝ→L[ℝ]V₀ := ContinuousLinearMap.toSpanSingleton ℝ r
  have hF : ContMDiff 𝓘(ℝ,V₀) Iᴹ ∞ F :=
    (actualStockPeriodAction_native_smooth (K:=K) hAct).comp (contMDiff_id.prodMk contMDiff_const)
  have hL : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V₀) L 0 L := L.hasFDerivAt.hasMFDerivAt
  have hh := mfderiv_comp (0:ℝ) (hF.mdifferentiableAt (x:=L 0) (by simp)) hL.mdifferentiableAt
  change (mfderiv 𝓘(ℝ,ℝ) Iᴹ (F ∘ L) 0 : ℝ→L[ℝ]E)=
    (mfderiv 𝓘(ℝ,V₀) Iᴹ F (L 0) : V₀→L[ℝ]E).comp
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V₀) L 0 : ℝ→L[ℝ]V₀) at hh
  rw [hL.mfderiv,map_zero] at hh
  have h := congrArg (fun U : ℝ→L[ℝ]E↦U (1:ℝ)) hh
  change mfderiv 𝓘(ℝ,ℝ) Iᴹ (F ∘ L) 0 (1:ℝ)=mfderiv 𝓘(ℝ,V₀) Iᴹ F 0 (L 1) at h
  rw [show L 1=r from ContinuousLinearMap.toSpanSingleton_apply_one ℝ r] at h
  exact h.symm

end CannasHarness.Chapter28ActualStockPeriodScalarCurve
