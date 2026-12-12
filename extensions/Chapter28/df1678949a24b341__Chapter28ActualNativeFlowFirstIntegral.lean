import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeFlowFirstIntegral

local notation "J" => Ioo (0:ℝ) 1
local notation "K" => Icc (0:ℝ) 1

/-- Closed-interval constancy from actual open-strip differentiation.
No derivative assertion at either endpoint is needed. -/
theorem scalarUnitTimeConstant (f:ℝ→ℝ) (hC:ContinuousOn f K)
    (hD:∀s∈J,HasDerivAt f 0 s) :
    ∀t∈K,f t=f 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hz|hP
  · exact congrArg f hz.symm
  have hCC : Icc (0:ℝ) t⊆K := Icc_subset_Icc_right ht.2
  have hOO : Ioo (0:ℝ) t⊆J := Ioo_subset_Ioo_right ht.2
  obtain ⟨s,_,he⟩ := exists_hasDerivAt_eq_slope f (fun _↦(0:ℝ)) hP
    (hC.mono hCC) (fun z hz↦hD z (hOO hz))
  have hh : (f t-f 0)/(t-0)=0 := he.symm
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh).resolve_right (sub_ne_zero.mpr hP.ne'))

variable {E M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

/-- Conservation of a true native first-integral component for one
complete path in the original time collar. Uses the actual
manifold differential and normalizes the tangent of time to one. -/
theorem actualNativeFirstIntegral_preserved
    (path:ℝ→M) (hPath:ContMDiff IR IE ∞ path)
    (H:M→ℝ) (hH:ContMDiff IE IR ∞ H) (vel:ℝ→M→E)
    (hODE:∀t∈K,(mfderiv IR IE path t:ℝ→L[ℝ]E) (1:ℝ)=vel t (path t))
    (hTang:∀t∈K,(mfderiv IE IR H (path t):E→L[ℝ]ℝ) (vel t (path t))=0) :
    ∀t∈K,H (path t)=H (path 0) := by
  have hCont : Continuous (H ∘ path) := hH.continuous.comp hPath.continuous
  refine scalarUnitTimeConstant (H ∘ path) hCont.continuousOn ?_
  intro t ht
  have hK : t∈K := ⟨ht.1.le,ht.2.le⟩
  have dPath := hPath.mdifferentiable (by simp) t
  have dH := hH.mdifferentiable (by simp) (path t)
  have hDiff := (dH.comp t dPath).hasMFDerivAt
  have hFr := hDiff.hasFDerivAt.hasDerivAt
  have hVal : (mfderiv IR IR (H ∘ path) t : ℝ→L[ℝ]ℝ) (1:ℝ)=0 := by
    rw [mfderiv_comp t dH dPath]
    change (mfderiv IE IR H (path t):E→L[ℝ]ℝ) ((mfderiv IR IE path t:ℝ→L[ℝ]E) (1:ℝ))=0
    rw [hODE t hK,hTang t hK]
  exact hFr.congr_deriv hVal

#print axioms scalarUnitTimeConstant
#print axioms actualNativeFirstIntegral_preserved
end CannasHarness.Chapter28ActualNativeFlowFirstIntegral
