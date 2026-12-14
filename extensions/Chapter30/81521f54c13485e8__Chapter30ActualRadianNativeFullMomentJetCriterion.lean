import CannasHarness.Chapter30ActualRadianMarkedScalarMomentJet
import CannasHarness.Chapter30ActualFiniteRealCoordinateCLMCriterion

/-! Upgrade all true scalar jets to the actual native moment jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

variable {ι M E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Y" => (ι → ℝ)
local notation "IY" => 𝓘(ℝ,ι→ℝ)
local notation "IE" => 𝓘(ℝ,E)

/-- A family of actual scalar moment jets at one point implies
surjectivity of the same full native mfderiv of the smooth μ.
No rank, coordinate proxy derivative, or right inverse is given. -/
theorem book_native_full_moment_jet_surjective_of_scalar_onto
    (μ : M → Y) (hSmooth : ContMDiff IE IY ∞ μ) (x : M)
    (hScalar : ∀ a : Y, a ≠ 0 →
      Surjective (bookRadianMarkedScalarMomentJet (E:=E) μ a x)) :
    HasMFDerivAt IE IY μ x (mfderiv IE IY μ x) ∧
      Surjective (mfderiv IE IY μ x : E →L[ℝ] Y) := by
  let D : E →L[ℝ] Y := mfderiv IE IY μ x
  change HasMFDerivAt IE IY μ x D ∧ Surjective D
  refine ⟨(hSmooth.mdifferentiableAt (by simp)).hasMFDerivAt,?_⟩
  apply (book_clm_real_coordinates_surjective_iff_scalar_onto D).2
  intro a ha t
  obtain ⟨v,hv⟩ := hScalar a ha t
  refine ⟨v,?_⟩
  have hEval : bookRadianMarkedScalarMomentJet (E:=E) μ a x v =
      ∑ i, a i * D v i := by
    rw [book_radian_marked_scalar_moment_jet_factor (E:=E) μ hSmooth a x]
    change bookRadianMomentCovector a (D v) = ∑ i, a i * D v i
    exact book_radian_moment_covector_apply a (D v)
  exact hEval.symm.trans hv

end Cannas.ActualBookNearbyFree
