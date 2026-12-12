import CannasHarness.Chapter22ActualHW17CoadjointOrbitTangentForm

/-! Audit the genuine quotient tangent: every nonzero tangent is detected
by an actual group generator, and the actual ambient derivative has the
printed coadjoint sign. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch22HW17.NativeGroup
open scoped CannasHarness.Smooth.Ch22HW17.NativeGroup
namespace CannasHW17NativeFormRAW

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "R[" η "]" => OrbitHorzAt I η (1 : G)
local notation "𝔤" => GroupLieAlgebra I G

theorem rawNativeTangentDetectedByOriginalGroupGenerator (ξ : D) (v : R[ξ]) (hv : v ≠ 0) :
    ∃ X : 𝔤, actualNativeInitialKksForm (G := G) I ξ v
      (actualNativeInitialProjectionDerivative (G := G) I ξ X) ≠ 0 := by
  by_contra hc
  apply hv
  apply actualNativeInitialKksForm_nondegenerate (G := G) I ξ
  intro w
  obtain ⟨X,rfl⟩ := actualNativeInitialProjectionDerivative_surjective (G := G) I ξ w
  by_contra hX
  exact hc ⟨X,hX⟩

theorem rawGenuineOrbitTangentInOriginalDualSign (ξ : D) (X Y : 𝔤) :
    actualNativeInitialValueDerivative (G := G) I ξ
      (actualNativeInitialProjectionDerivative (G := G) I ξ X) Y =
      ξ (show E from (⁅Y,X⁆ : 𝔤)) := by
  have h := congrArg (fun A : E →L[ℝ] D => A X Y)
    (actualNativeInitialDerivative_transport (G := G) I ξ)
  exact h.symm.trans (homework17_2_actual_coadjoint_generator I ξ X Y)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem rawNativeQuotientBaseReallyOriginalCovector (ξ : D) :
    nativeOrbitValue (G := G) I ξ (nativeOrbitProjection I ξ 1) = ξ := by
  rw [nativeOrbitValue_projection,actualCoadjoint_one]

#print axioms rawNativeTangentDetectedByOriginalGroupGenerator
#print axioms rawGenuineOrbitTangentInOriginalDualSign
#print axioms rawNativeQuotientBaseReallyOriginalCovector
end CannasHW17NativeFormRAW
