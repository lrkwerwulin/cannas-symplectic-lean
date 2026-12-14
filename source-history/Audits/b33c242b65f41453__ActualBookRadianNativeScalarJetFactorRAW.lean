import CannasHarness.Chapter30ActualRadianMarkedScalarMomentJet

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 230000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ActualRankTwoRadianScalarJetFactorAudit

local notation "Y" => (Fin 2 → ℝ)
local notation "IY" => 𝓘(ℝ,Fin 2→ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)
private def a : Y := ![(1:ℝ),-2]

private theorem a_pairing (b : Y) :
    bookRadianMomentCovector a b = b 0 - 2*b 1 := by
  rw [book_radian_moment_covector_apply,Fin.sum_univ_two]
  change (1:ℝ)*b 0+(-2)*b 1 = b 0-2*b 1
  rw [one_mul,neg_mul,sub_eq_add_neg]

variable {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)

/-- The actual rank-two signed scalar combination has both the stated
native jet and the exact signed evaluation of its mfderiv. -/
theorem audit_rank_two_signed_scalar_native_jet_factor
    (μ : M → Y) (hμ : ContMDiff IE IY ∞ μ) (x : M) (v : E) :
    let f : M → ℝ := fun p => μ p 0 - 2 * μ p 1
    let D : E →L[ℝ] Y := mfderiv IE IY μ x
    HasMFDerivAt IE IR f x ((bookRadianMomentCovector a).comp D) ∧
      (mfderiv IE IR f x : E →L[ℝ] ℝ) v = D v 0 - 2 * D v 1 := by
  let f : M → ℝ := fun p => μ p 0 - 2 * μ p 1
  let D : E →L[ℝ] Y := mfderiv IE IY μ x
  change HasMFDerivAt IE IR f x ((bookRadianMomentCovector a).comp D) ∧
    (mfderiv IE IR f x : E →L[ℝ] ℝ) v = D v 0 - 2 * D v 1
  have he : bookRadianMarkedScalarMoment μ a = f := funext fun p => a_pairing (μ p)
  have hD : HasMFDerivAt IE IR (bookRadianMarkedScalarMoment μ a) x
      ((bookRadianMomentCovector a).comp D) :=
    book_radian_marked_scalar_moment_has_native_jet μ hμ a x
  rw [he] at hD
  refine ⟨hD,?_⟩
  rw [hD.mfderiv]
  exact a_pairing (D v)

end ActualRankTwoRadianScalarJetFactorAudit

#print axioms bookRadianMomentCovector
#print axioms book_radian_moment_covector_apply
#print axioms book_radian_moment_covector_apply_single
#print axioms book_radian_moment_covector_injective
#print axioms bookRadianMarkedScalarMoment
#print axioms book_radian_marked_scalar_moment_apply
#print axioms bookRadianMarkedScalarMomentJet
#print axioms book_radian_marked_scalar_moment_smooth
#print axioms book_radian_marked_scalar_moment_has_native_jet
#print axioms book_radian_marked_scalar_moment_jet_factor
#print axioms ActualRankTwoRadianScalarJetFactorAudit.audit_rank_two_signed_scalar_native_jet_factor

end Cannas.ActualBookNearbyFree
