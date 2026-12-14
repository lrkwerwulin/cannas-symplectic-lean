import CannasHarness.Chapter14ActualCotangentPairing

/-!
# Restrict to the actual holomorphic/antiholomorphic tangent kernels

The eigencovectors are exactly the duals of the corresponding tangent
kernels. Their inverse maps are extension by zero on the opposite kernel
using the same tangent projections, not an unspecified vector-space duality.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

namespace CannasHarness.Chapter14ActualComplexification

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

abbrev FiberComplexDual (W : Type*) [AddCommGroup W] [Module ℂ W] := W →ₗ[ℂ] ℂ

def cxDualAction (A : W →ₗ[ℂ] W) : FiberComplexDual W →ₗ[ℂ] FiberComplexDual W :=
  LinearMap.lcomp ℂ ℂ A

theorem cx_dual_action_apply (A : W →ₗ[ℂ] W) (f : FiberComplexDual W) (z : W) :
    cxDualAction A f z = f (A z) := rfl

theorem cx_dual_type_iff (A : W →ₗ[ℂ] W) (mu : ℂ) (f : FiberComplexDual W) :
    f ∈ cxType (cxDualAction A) mu ↔ ∀ z : W, f (A z) = mu * f z := by
  rw [cx_type_mem_iff]
  constructor
  · intro h z
    exact DFunLike.congr_fun h z
  · intro h
    apply LinearMap.ext
    exact h

theorem cx_dual_action_square (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (f : FiberComplexDual W) : cxDualAction A (cxDualAction A f) = -f := by
  apply LinearMap.ext
  intro z
  change f (A (A z)) = -(f z)
  rw [hA, map_neg]

theorem cx_dual_project_is_precomposition (A : W →ₗ[ℂ] W) (mu : ℂ)
    (f : FiberComplexDual W) :
    cxProject (cxDualAction A) mu f = f.comp (cxProject A mu) := by
  apply LinearMap.ext
  intro z
  rw [cx_project_apply]
  change (1/2 : ℂ) * (f z - mu * f (A z)) = f ((1/2:ℂ) • (z - mu • A z))
  simp only [map_smul, map_sub, smul_eq_mul]

theorem cx_covector_plus_projection_literal (A : W →ₗ[ℂ] W) (f : FiberComplexDual W) (z : W) :
    f (cxProject A Complex.I z) = (1/2:ℂ) * (f z - Complex.I * f (A z)) := by
  rw [cx_project_apply, map_smul, map_sub, map_smul]
  rfl

theorem cx_covector_minus_projection_literal (A : W →ₗ[ℂ] W) (f : FiberComplexDual W) (z : W) :
    f (cxProject A (-Complex.I) z) = (1/2:ℂ) * (f z + Complex.I * f (A z)) := by
  rw [cx_project_minus_I, map_smul, map_add, map_smul]
  rfl

theorem cx_eigencovector_annihilates_opposite (A : W →ₗ[ℂ] W)
    (mu : ℂ) (hmu : mu ≠ 0) {f : FiberComplexDual W} (hf : f ∈ cxType (cxDualAction A) mu)
    {z : W} (hz : z ∈ cxType A (-mu)) : f z = 0 := by
  have h := ((cx_dual_type_iff A mu f).mp hf) z
  rw [(cx_type_mem_iff A (-mu) z).mp hz, map_smul, smul_eq_mul] at h
  have heq : (2*mu) * f z = 0 := by
    calc
      _ = mu*f z - (-mu)*f z := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  exact (mul_eq_zero.mp heq).resolve_left (mul_ne_zero (by norm_num) hmu)

private theorem cx_project_commutes_for_dual (A : W →ₗ[ℂ] W) (mu : ℂ) (z : W) :
    cxProject A mu (A z) = A (cxProject A mu z) := by
  rw [cx_project_apply, cx_project_apply, map_smul, map_sub, map_smul]

theorem cx_type_map_intertwines (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (mu : ℂ) (hmu : mu * mu = -1) (z : W) :
    cxTypeMap A hA mu hmu (A z) = mu • cxTypeMap A hA mu hmu z := by
  apply Subtype.ext
  change cxProject A mu (A z) = mu • cxProject A mu z
  exact (cx_project_commutes_for_dual A mu z).trans (cx_project_eigen A hA mu hmu z)

def cxRestrictDualType (A : W →ₗ[ℂ] W) (mu : ℂ) :
    cxType (cxDualAction A) mu →ₗ[ℂ] FiberComplexDual (cxType A mu) :=
  (LinearMap.lcomp ℂ ℂ (cxType A mu).subtype).comp (cxType (cxDualAction A) mu).subtype

def cxExtendDualType (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (mu : ℂ) (hmu : mu * mu = -1) :
    FiberComplexDual (cxType A mu) →ₗ[ℂ] cxType (cxDualAction A) mu :=
  (LinearMap.lcomp ℂ ℂ (cxTypeMap A hA mu hmu)).codRestrict _ fun f => by
    apply (cx_dual_type_iff A mu _).mpr
    intro z
    change f (cxTypeMap A hA mu hmu (A z)) = mu * f (cxTypeMap A hA mu hmu z)
    rw [cx_type_map_intertwines, map_smul]
    rfl

/-- The genuine dual of the actual tangent kernel is obtained by restriction;
its inverse is the given covector followed by the actual tangent projection. -/
def cxDualTypeEquiv (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (mu : ℂ) (hmu : mu * mu = -1) :
    cxType (cxDualAction A) mu ≃ₗ[ℂ] FiberComplexDual (cxType A mu) := by
  refine { cxRestrictDualType A mu with
    invFun := cxExtendDualType A hA mu hmu
    left_inv := ?_
    right_inv := ?_ }
  · intro f
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    change (f : FiberComplexDual W) (cxProject A mu z) = (f : FiberComplexDual W) z
    have h0 : mu ≠ 0 := by
      intro h
      subst mu
      norm_num at hmu
    have hneg : (-mu)*(-mu) = -1 := by rw [neg_mul_neg, hmu]
    have hm : cxProject A (-mu) z ∈ cxType A (-mu) :=
      (cx_type_mem_iff A (-mu) _).mpr (cx_project_eigen A hA (-mu) hneg z)
    have hz := cx_eigencovector_annihilates_opposite A mu h0 f.property hm
    have hs := congrArg (fun z => (f : FiberComplexDual W) z) (cx_project_sum A mu z)
    rw [map_add, hz, add_zero] at hs
    exact hs
  · intro f
    apply LinearMap.ext
    intro z
    change f (cxTypeMap A hA mu hmu (z : W)) = f z
    apply congrArg f
    apply Subtype.ext
    change cxProject A mu (z : W) = (z : W)
    exact cx_project_fix A mu hmu ((cx_type_mem_iff A mu _).mp z.property)

theorem cx_dual_type_equiv_restrict (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (mu : ℂ) (hmu : mu * mu = -1) (f : cxType (cxDualAction A) mu) (v : cxType A mu) :
    cxDualTypeEquiv A hA mu hmu f v = (f : FiberComplexDual W) (v : W) := rfl

theorem cx_dual_type_equiv_extend (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (mu : ℂ) (hmu : mu * mu = -1) (f : FiberComplexDual (cxType A mu)) (v : W) :
    ((cxDualTypeEquiv A hA mu hmu).symm f : FiberComplexDual W) v =
      f (cxTypeMap A hA mu hmu v) := rfl

def cxDualRestrictionSplit (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z) :
    FiberComplexDual W ≃ₗ[ℂ]
      (FiberComplexDual (cxType A Complex.I) × FiberComplexDual (cxType A (-Complex.I))) :=
  (cxTypeSplit (cxDualAction A) (cx_dual_action_square A hA)).trans
    (LinearEquiv.prodCongr (cxDualTypeEquiv A hA Complex.I Complex.I_mul_I)
      (cxDualTypeEquiv A hA (-Complex.I) cx_neg_I_mul_neg_I))

theorem cx_dual_split_restrict_positive (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (f : FiberComplexDual W) (z : cxType A Complex.I) :
    (cxDualRestrictionSplit A hA f).1 z = f (z : W) := by
  change cxProject (cxDualAction A) Complex.I f (z : W) = f (z : W)
  rw [cx_dual_project_is_precomposition, LinearMap.comp_apply,
    cx_project_fix A Complex.I Complex.I_mul_I ((cx_type_mem_iff A _ _).mp z.property)]

theorem cx_dual_split_restrict_negative (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (f : FiberComplexDual W) (z : cxType A (-Complex.I)) :
    (cxDualRestrictionSplit A hA f).2 z = f (z : W) := by
  change cxProject (cxDualAction A) (-Complex.I) f (z : W) = f (z : W)
  rw [cx_dual_project_is_precomposition, LinearMap.comp_apply,
    cx_project_fix A (-Complex.I) cx_neg_I_mul_neg_I ((cx_type_mem_iff A _ _).mp z.property)]

theorem cx_dual_split_inverse_add_extensions (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (f : FiberComplexDual (cxType A Complex.I))
    (g : FiberComplexDual (cxType A (-Complex.I))) :
    (cxDualRestrictionSplit A hA).symm (f,g) =
      f.comp (cxTypeMap A hA Complex.I Complex.I_mul_I) +
        g.comp (cxTypeMap A hA (-Complex.I) cx_neg_I_mul_neg_I) := rfl

#print axioms cxDualAction
#print axioms cx_dual_type_iff
#print axioms cx_dual_action_square
#print axioms cx_dual_project_is_precomposition
#print axioms cx_covector_plus_projection_literal
#print axioms cx_covector_minus_projection_literal
#print axioms cx_eigencovector_annihilates_opposite
#print axioms cx_type_map_intertwines
#print axioms cxDualTypeEquiv
#print axioms cx_dual_type_equiv_restrict
#print axioms cx_dual_type_equiv_extend
#print axioms cxDualRestrictionSplit
#print axioms cx_dual_split_restrict_positive
#print axioms cx_dual_split_restrict_negative
#print axioms cx_dual_split_inverse_add_extensions
end CannasHarness.Chapter14ActualComplexification
