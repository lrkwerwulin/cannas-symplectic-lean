import CannasHarness.CodexAIGCChapter27SelfAdjointJordan
import CannasHarness.CodexAIGCChapter27UnconditionalLipschitzSquare
import Mathlib.Analysis.Normed.Operator.Bilinear

set_option autoImplicit false
open Set Topology
namespace CannasHarness.Smooth.Ch27QuantitativeCongruence
open Ch27SelfAdjointJordan

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  [StarRing R] [StarModule ℝ R] [CompleteSpace R]
local notation "SA" => (selfAdjoint.submodule ℝ R : Type _)

/-- The congruence and its norm estimate use the same restricted inverse branch. -/
theorem exists_quantitative_congruence (hstar : Continuous (star : R → R))
    (D K : SA) (hDK : (D : R) * (K : R) = 1) (hKD : (K : R) * (D : R) = 1) :
    ∃ U : Set SA, IsOpen U ∧ D ∈ U ∧
      ∃ B : SA → R, B D = 1 ∧
        (∀ A ∈ U, star (B A) * (D : R) * B A = (A : R)) ∧
        ∀ A ∈ U, ∀ A' ∈ U, ‖B A - B A'‖ ≤ ‖(K : R)‖ * ‖A - A'‖ := by
  have hc : IsClosed (selfAdjoint.submodule ℝ R : Set R) := isClosed_eq hstar continuous_id
  letI : CompleteSpace SA := hc.completeSpace_coe
  let q : SA →L[ℝ] SA →L[ℝ] SA := (jordan_bounded K).toContinuousLinearMap
  have hhalf (w : R) : (2⁻¹ : ℝ) • (w + w) = w := by
    rw [← two_smul ℝ w, smul_smul]
    norm_num
  have hl (w : SA) : q D w = w := by
    apply Subtype.ext
    change (2⁻¹ : ℝ) • ((D : R) * (K : R) * (w : R) +
      (w : R) * (K : R) * (D : R)) = (w : R)
    rw [hDK, one_mul, mul_assoc (w : R), hKD, mul_one, hhalf]
  have hr (w : SA) : q w D = w := by
    apply Subtype.ext
    change (2⁻¹ : ℝ) • ((w : R) * (K : R) * (D : R) +
      (D : R) * (K : R) * (w : R)) = (w : R)
    rw [hDK, one_mul, mul_assoc (w : R), hKD, mul_one, hhalf]
  obtain ⟨e, hs, ht, he, hlip⟩ :=
    Ch27UnconditionalLipschitzSquare.exists_lipschitz_square_inverse q D hl hr
  have hcenter : e.symm D = D := by
    have hd : e D = D := (he D).trans (hl D)
    simpa only [hd] using e.left_inv hs
  refine ⟨e.target, e.open_target, ht, fun A ↦ (K : R) * (e.symm A : R), ?_, ?_, ?_⟩
  · change (K : R) * (e.symm D : R) = 1
    rw [hcenter, hKD]
  · intro A hA
    let S := e.symm A
    have hS : (2⁻¹ : ℝ) • ((S : R) * (K : R) * (S : R) +
        (S : R) * (K : R) * (S : R)) = (A : R) :=
      congrArg (fun w : SA ↦ (w : R)) ((he S).symm.trans (e.right_inv hA))
    rw [hhalf] at hS
    exact (Ch27QuadraticStrictInverse.star_mul_central_mul_of_square
      (D : R) (K : R) (S : R) hDK (fixed K) (fixed S)).trans hS
  · intro A hA A' hA'
    change ‖(K : R) * (e.symm A : R) - (K : R) * (e.symm A' : R)‖ ≤ _
    rw [← mul_sub]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hlip A hA A' hA') (norm_nonneg _))

end CannasHarness.Smooth.Ch27QuantitativeCongruence
