import CannasHarness.Chapter14ActualTensorComplexification

/-! For a complex-linear endomorphism squaring to −Id, the literal
polynomial projections split the two actual kernels at +i and −i. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
namespace CannasHarness.Chapter14ActualComplexification

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The actual mu-eigenspace defined as the kernel of precisely A−mu Id. -/
def cxType (A : W →ₗ[ℂ] W) (mu : ℂ) : Submodule ℂ W :=
  (A - mu • (LinearMap.id : W →ₗ[ℂ] W)).ker

theorem cx_type_mem_iff (A : W →ₗ[ℂ] W) (mu : ℂ) (z : W) :
    z ∈ cxType A mu ↔ A z = mu • z := by
  change A z - mu • z = 0 ↔ _
  exact sub_eq_zero

/-- At mu=±i these are the two book projections, with the specified factor 1/2. -/
def cxProject (A : W →ₗ[ℂ] W) (mu : ℂ) : W →ₗ[ℂ] W :=
  (1/2 : ℂ) • ((LinearMap.id : W →ₗ[ℂ] W) - mu • A)

theorem cx_project_apply (A : W →ₗ[ℂ] W) (mu : ℂ) (z : W) :
    cxProject A mu z = (1/2 : ℂ) • (z - mu • A z) := rfl

theorem cx_project_minus_I (A : W →ₗ[ℂ] W) (z : W) :
    cxProject A (-Complex.I) z = (1/2 : ℂ) • (z + Complex.I • A z) := by
  rw [cx_project_apply, neg_smul, sub_neg_eq_add]

private theorem cx_half_add_self (z : W) : (1/2 : ℂ) • (z + z) = z := by
  rw [← two_smul ℂ z, smul_smul]
  norm_num

theorem cx_project_eigen (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (mu : ℂ) (hmu : mu * mu = -1) (z : W) :
    A (cxProject A mu z) = mu • cxProject A mu z := by
  calc
    _ = (1/2 : ℂ) • (A z + mu • z) := by
      rw [cx_project_apply, map_smul, map_sub, map_smul, hA, smul_neg, sub_neg_eq_add]
    _ = _ := by
      rw [cx_project_apply, smul_comm mu (1/2:ℂ), smul_sub, smul_smul, hmu,
        neg_one_smul, sub_neg_eq_add, add_comm (mu • z) (A z)]

theorem cx_project_fix (A : W →ₗ[ℂ] W) (mu : ℂ) (hmu : mu * mu = -1) {z : W}
    (hz : A z = mu • z) : cxProject A mu z = z := by
  rw [cx_project_apply, hz, smul_smul, hmu, neg_one_smul, sub_neg_eq_add, cx_half_add_self]

theorem cx_project_kills_opposite (A : W →ₗ[ℂ] W) (mu : ℂ) (hmu : mu * mu = -1) {z : W}
    (hz : A z = (-mu) • z) : cxProject A mu z = 0 := by
  rw [cx_project_apply, hz, smul_smul, mul_neg, hmu, neg_neg, one_smul, sub_self, smul_zero]

theorem cx_project_sum (A : W →ₗ[ℂ] W) (mu : ℂ) (z : W) :
    cxProject A mu z + cxProject A (-mu) z = z := by
  rw [cx_project_apply, cx_project_apply, neg_smul, sub_neg_eq_add, ← smul_add]
  have hh : (z - mu • A z) + (z + mu • A z) = z + z := by
    rw [sub_eq_add_neg, add_add_add_comm, neg_add_cancel, add_zero]
  rw [hh, cx_half_add_self]

theorem cx_neg_I_mul_neg_I : (-Complex.I) * (-Complex.I) = -1 := by
  rw [neg_mul_neg, Complex.I_mul_I]

def cxTypeMap (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (mu : ℂ) (hmu : mu * mu = -1) : W →ₗ[ℂ] cxType A mu :=
  (cxProject A mu).codRestrict _ (fun z => (cx_type_mem_iff A mu _).mpr (cx_project_eigen A hA mu hmu z))

theorem cx_type_map_coe (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (mu : ℂ) (hmu : mu * mu = -1) (z : W) :
    (cxTypeMap A hA mu hmu z : W) = cxProject A mu z := rfl

/-- The actual product equivalence has the two exact projections as its
coordinates and literal addition as its inverse. -/
def cxTypeSplit (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z) :
    W ≃ₗ[ℂ] (cxType A Complex.I × cxType A (-Complex.I)) := by
  refine { (cxTypeMap A hA Complex.I Complex.I_mul_I).prod
           (cxTypeMap A hA (-Complex.I) cx_neg_I_mul_neg_I) with
    invFun := fun z => (z.1 : W) + (z.2 : W)
    left_inv := ?_
    right_inv := ?_ }
  · exact cx_project_sum A Complex.I
  · intro z
    have h1 : A (z.1 : W) = Complex.I • (z.1 : W) :=
      (cx_type_mem_iff A _ _).mp z.1.property
    have h2 : A (z.2 : W) = (-Complex.I) • (z.2 : W) :=
      (cx_type_mem_iff A _ _).mp z.2.property
    have h1' : A (z.1 : W) = (-(-Complex.I)) • (z.1 : W) := by
      simpa only [neg_neg] using h1
    apply Prod.ext
    · apply Subtype.ext
      change cxProject A Complex.I ((z.1 : W) + (z.2 : W)) = (z.1 : W)
      rw [map_add, cx_project_fix A Complex.I Complex.I_mul_I h1,
        cx_project_kills_opposite A Complex.I Complex.I_mul_I h2, add_zero]
    · apply Subtype.ext
      change cxProject A (-Complex.I) ((z.1 : W) + (z.2 : W)) = (z.2 : W)
      rw [map_add, cx_project_fix A (-Complex.I) cx_neg_I_mul_neg_I h2,
        cx_project_kills_opposite A (-Complex.I) cx_neg_I_mul_neg_I h1', zero_add]

theorem cx_split_positive (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z) (z : W) :
    ((cxTypeSplit A hA z).1 : W) = (1/2 : ℂ) • (z - Complex.I • A z) :=
  cx_project_apply A Complex.I z

theorem cx_split_negative (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z) (z : W) :
    ((cxTypeSplit A hA z).2 : W) = (1/2 : ℂ) • (z + Complex.I • A z) :=
  cx_project_minus_I A z

theorem cx_split_inverse (A : W →ₗ[ℂ] W) (hA : ∀ z, A (A z) = -z)
    (z : cxType A Complex.I × cxType A (-Complex.I)) :
    (cxTypeSplit A hA).symm z = (z.1 : W) + (z.2 : W) := rfl

#print axioms cxType
#print axioms cx_type_mem_iff
#print axioms cxProject
#print axioms cx_project_minus_I
#print axioms cx_project_eigen
#print axioms cx_project_fix
#print axioms cx_project_kills_opposite
#print axioms cx_project_sum
#print axioms cxTypeMap
#print axioms cxTypeSplit
#print axioms cx_split_positive
#print axioms cx_split_negative
#print axioms cx_split_inverse
end CannasHarness.Chapter14ActualComplexification
