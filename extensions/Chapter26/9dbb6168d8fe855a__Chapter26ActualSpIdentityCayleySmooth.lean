import CannasHarness.Chapter26ActualSpIdentityCayleyChart
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! Smooth forward readout into the literal skew model, not just into the
ambient space: use the actual linear projection (id − conjugate transpose)/2.
The already checked parametrization is smooth into all real coordinates. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open Matrix Set Function Filter Topology
open scoped Matrix Quaternion ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

variable {n : Type*} [Fintype n]
local notation "H" => ℍ[ℝ]
local notation "Mat" => Matrix n n H
local notation "E" => SpRealMatrixCoordinates n
local notation "G" => unitary Mat
local notation "K" => (spRealSkewModel n)
local notation "c" => spRealCoordinateLin n

def spRealAdjointCLM : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : E => c (((c).symm x)ᴴ)
      map_add' := fun x y => by
        rw [map_add,Matrix.conjTranspose_add (α := H),map_add]
      map_smul' := fun r x => by
        have hh : (r • (c).symm x)ᴴ = r • ((c).symm x)ᴴ := by
          apply Matrix.ext
          intro i j
          simp only [Matrix.conjTranspose_apply,Matrix.smul_apply,Quaternion.star_smul]
        rw [map_smul,hh,map_smul,RingHom.id_apply] }

@[simp] theorem spRealAdjointCLM_apply (x : E) : spRealAdjointCLM x = c (((c).symm x)ᴴ) :=
  rfl

theorem spRealAdjointCLM_involutive (x : E) : spRealAdjointCLM (spRealAdjointCLM x) = x := by
  rw [spRealAdjointCLM_apply,spRealAdjointCLM_apply,LinearEquiv.symm_apply_apply,
    Matrix.conjTranspose_conjTranspose,LinearEquiv.apply_symm_apply]

theorem spRealSkew_mem_adjoint (x : E) : x ∈ spRealSkewModel n ↔ spRealAdjointCLM x = -x := by
  rw [spRealSkew_mem_iff,spRealAdjointCLM_apply]
  constructor
  · intro h
    rw [h,map_neg,LinearEquiv.apply_symm_apply]
  · intro h
    apply (c).injective
    rwa [map_neg,LinearEquiv.apply_symm_apply]

theorem spRealSkewModel_closed : IsClosed (spRealSkewModel n : Set E) := by
  have he : (spRealSkewModel n : Set E) = {x : E | spRealAdjointCLM x = -x} :=
    Set.ext spRealSkew_mem_adjoint
  rw [he]
  exact isClosed_eq (spRealAdjointCLM (n := n)).continuous continuous_neg

def spRealSkewProjection : E →L[ℝ] K :=
  (((1/2 : ℝ) • (ContinuousLinearMap.id ℝ E - spRealAdjointCLM)) : E →L[ℝ] E).codRestrict
    (spRealSkewModel n) (by
      intro x
      apply (spRealSkew_mem_adjoint _).mpr
      change spRealAdjointCLM ((1/2 : ℝ) • (x-spRealAdjointCLM x)) =
        -((1/2 : ℝ) • (x-spRealAdjointCLM x))
      rw [map_smul,map_sub,spRealAdjointCLM_involutive,← smul_neg,neg_sub])

theorem spRealSkewProjection_fixed (x : K) : spRealSkewProjection x.val = x := by
  apply Subtype.ext
  change (1/2 : ℝ) • (x.val-spRealAdjointCLM x.val) = x.val
  rw [(spRealSkew_mem_adjoint x.val).mp x.prop,sub_neg_eq_add,smul_add,← add_smul,
    show (1/2 : ℝ)+(1/2 : ℝ)=1 by norm_num,one_smul]

variable [DecidableEq n]

def spRealCayleyMinusExtension (x : E) : K := spRealSkewProjection (spCayleyMinus_real x)

theorem spRealCayleyMinusExtension_smoothAt (x : E) (h : IsUnit ((c).symm x+1)) :
    ContDiffAt ℝ ∞ (spRealCayleyMinusExtension (n := n)) x :=
  (spRealSkewProjection (n := n)).contDiff.contDiffAt.comp x (spCayleyMinus_real_smoothAt x h)

theorem actualSpIdentityCayleyChart_eq_extension (Q : G) (h : Q ∈ spRealCayleyGroupPatch n) :
    actualSpIdentityCayleyChart n Q = spRealCayleyMinusExtension (c Q.val) := by
  change spRealCayleyToSkew Q = spRealSkewProjection (spCayleyMinus_real (c Q.val))
  rw [spCayleyMinus_real,LinearEquiv.symm_apply_apply,← spRealCayleyToSkew_val Q h,
    spRealSkewProjection_fixed]

#print axioms spRealAdjointCLM_involutive
#print axioms spRealSkewModel_closed
#print axioms spRealSkewProjection_fixed
#print axioms spRealCayleyMinusExtension_smoothAt
#print axioms actualSpIdentityCayleyChart_eq_extension

end
end CannasHarness.Smooth.Ch26CompactSymplectic
