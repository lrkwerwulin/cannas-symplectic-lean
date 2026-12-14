import CannasHarness.Chapter24ActualNativeSliceParameter
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Use the true derivative of the original group quotient at one,
and the verified native chart centering on the original group. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualNormalGroupQuotientSlice

open Ch24NativeNormalResidualDual Ch24ActualNativeSliceParameter

variable {C D H G : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  (N : Subgroup G) [N.Normal] [ChartedSpace C N]
  [ChartedSpace H (G ⧸ N)] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)]
  (e : NativeNormalExactDifferential N C D H)

local notation "ID" => 𝓘(ℝ,D)
local notation "IH" => 𝓘(ℝ,H)
local notation "p" => (QuotientGroup.mk' N : G →* (G ⧸ N))
local notation "T" => quotientIdentitySection N e.surjProjection

/-- The literal canonical chart on G, centered using the true
continuous linear section of the original quotient derivative. -/
def actualNormalGroupQuotientSlice : H → G := nativeSliceParameter (1 : G) T

local notation "σ" => actualNormalGroupQuotientSlice N e

omit [LieGroup 𝓘(ℝ,D) ∞ G] [N.Normal] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)] in
theorem actual_normalGroupQuotientSlice_center : σ 0 = 1 :=
  native_slice_parameter_zero (1 : G) T

omit [N.Normal] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)] in
theorem actual_normalGroupQuotientSlice_smoothAt : ContMDiffAt IH ID ∞ σ (0 : H) :=
  (native_slice_parameter_smoothOn (1 : G) T 0 (native_slice_zero_mem (1 : G) T)).contMDiffAt
    ((nativeSliceDomain (1 : G) T).isOpen.mem_nhds (native_slice_zero_mem (1 : G) T))

omit [LieGroup 𝓘(ℝ,D) ∞ G] [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)] in
theorem actual_normalGroupQuotientSlice_projection_center : p (σ 0) = 1 := by
  rw [actual_normalGroupQuotientSlice_center,map_one]

omit [LieGroup 𝓘(ℝ,H) ∞ (G ⧸ N)] in
theorem actual_normalGroupQuotientSlice_projection_derivative :
    (mfderiv IH IH (p ∘ σ) (0 : H) : H →L[ℝ] H) = ContinuousLinearMap.id ℝ H := by
  have hs := actual_normalGroupQuotientSlice_smoothAt N e
  have hp : ContMDiff ID IH ∞ (p : G → G ⧸ N) := e.smoothProjection
  have hD := mfderiv_comp (I := IH) (I' := ID) (I'' := IH) (0 : H)
    (hp.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  have hσ : (mfderiv IH ID σ (0 : H) : H →L[ℝ] D) = T :=
    native_slice_parameter_derivative (1 : G) T
  rw [actual_normalGroupQuotientSlice_center,hσ] at hD
  refine hD.trans ?_
  apply ContinuousLinearMap.ext
  intro t
  exact quotientIdentitySection_rightInverse N e.surjProjection t

#print axioms actual_normalGroupQuotientSlice_center
#print axioms actual_normalGroupQuotientSlice_smoothAt
#print axioms actual_normalGroupQuotientSlice_projection_derivative
end CannasHarness.Smooth.Ch24ActualNormalGroupQuotientSlice
