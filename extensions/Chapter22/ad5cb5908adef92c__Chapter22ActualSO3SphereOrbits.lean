import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Cannas §22.4, printed p.137 (PDF 145:b004). Actual real determinant-one
orthogonal matrices, acting by matrix-vector multiplication, fill each sphere.
We do not reprove the separate adjoint-coordinate comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Matrix Module Submodule Set
open scoped Matrix InnerProductSpace
namespace CannasHarness.Smooth.Ch22SphereOrbits

section Geometric
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

private theorem reflection_det_neg_of_nonzero (v : F) (hv : v ≠ 0) :
    LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearMap) = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one]

/-- Determinant correction on the same round sphere: after reflecting
(x) to (y), reflect in a normal perpendicular to (y). -/
theorem determinant_one_moves_equal_norm (hd : 2 ≤ finrank ℝ F)
    (x y : F) (h : ‖x‖ = ‖y‖) :
    ∃ r : F ≃ₗᵢ[ℝ] F, LinearMap.det r.toLinearMap = 1 ∧ r x = y := by
  by_cases hxy : x = y
  · subst y
    exact ⟨LinearIsometryEquiv.refl ℝ F,LinearMap.det_id,rfl⟩
  have hy : y ≠ 0 := by
    intro h0
    apply hxy
    exact norm_eq_zero.mp (h.trans (h0 ▸ norm_zero)) |>.trans h0.symm
  have hxyn : x-y ≠ 0 := sub_ne_zero.mpr hxy
  let K := (ℝ ∙ y)ᗮ
  have hK : 0 < finrank ℝ K := by
    have hh := (ℝ ∙ y).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hy] at hh
    change 1 + finrank ℝ K = finrank ℝ F at hh
    lia
  letI : Nontrivial K := nontrivial_of_finrank_pos hK
  obtain ⟨z,hz⟩ := exists_ne (0 : K)
  have hz0 : (z : F) ≠ 0 := fun e => hz (Subtype.ext e)
  have hyz : y ∈ (ℝ ∙ (z : F))ᗮ := by
    rw [mem_orthogonal_singleton_iff_inner_left]
    exact (mem_orthogonal_singleton_iff_inner_right.mp z.property)
  let r := (ℝ ∙ (x-y))ᗮ.reflection
  let s := (ℝ ∙ (z : F))ᗮ.reflection
  have hr : r x = y := reflection_sub h
  have hs : s y = y := reflection_mem_subspace_eq_self hyz
  refine ⟨r.trans s,?_,?_⟩
  · change LinearMap.det (s.toLinearMap.comp r.toLinearMap) = 1
    rw [LinearMap.det_comp,reflection_det_neg_of_nonzero (z : F) hz0,
      reflection_det_neg_of_nonzero (x-y) hxyn,neg_mul_neg,one_mul]
  · exact (congrArg s hr).trans hs
end Geometric

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

def rotate (g : SO3) (x : V) : V := WithLp.toLp 2 (g.val *ᵥ x.ofLp)

scoped instance rotationAction : MulAction SO3 V where
  smul := rotate
  one_smul x := by
    change WithLp.toLp 2 ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp) = x
    rw [one_mulVec]
  mul_smul g h x := by
    change WithLp.toLp 2 ((g.val * h.val) *ᵥ x.ofLp) =
      WithLp.toLp 2 (g.val *ᵥ (h.val *ᵥ x.ofLp))
    rw [mulVec_mulVec]

theorem smul_rotate (g : SO3) (x : V) : g • x = rotate g x := rfl

private def coordinates : OrthonormalBasis (Fin 3) ℝ V := EuclideanSpace.basisFun _ _

private theorem orthogonality (g : SO3) : g.valᵀ * g.val = 1 :=
  (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp g.property).1

theorem rotate_preserves_inner (g : SO3) (x y : V) :
    ⟪rotate g x,rotate g y⟫_ℝ = ⟪x,y⟫_ℝ := by
  have hdot (u v : V) : ⟪u,v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hdot, hdot]
  change (g.val *ᵥ x.ofLp) ⬝ᵥ (g.val *ᵥ y.ofLp) = x.ofLp ⬝ᵥ y.ofLp
  rw [dotProduct_mulVec,← vecMul_transpose,vecMul_vecMul,orthogonality,vecMul_one]

theorem rotate_preserves_norm (g : SO3) (x : V) : ‖rotate g x‖ = ‖x‖ := by
  have h := rotate_preserves_inner g x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (rotate g x),norm_nonneg x]

private def toSO3 (r : V ≃ₗᵢ[ℝ] V) (hr : LinearMap.det r.toLinearMap = 1) : SO3 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := r.toLinearMap.toMatrix coordinates.toBasis coordinates.toBasis
  refine ⟨A,mem_specialOrthogonalGroup_iff.mpr ⟨?_,?_⟩⟩
  · exact r.toMatrix_mem_unitaryGroup coordinates coordinates
  · exact (LinearMap.det_toMatrix coordinates.toBasis r.toLinearMap).trans hr

private theorem toSO3_rotate (r : V ≃ₗᵢ[ℝ] V) (hr : LinearMap.det r.toLinearMap = 1) (x : V) :
    rotate (toSO3 r hr) x = r x := by
  apply WithLp.ofLp_injective
  exact r.toLinearMap.toMatrix_mulVec_repr coordinates.toBasis coordinates.toBasis x

/-- Every pair of vectors on the same sphere are related by a rotation,
including the antipodal pair and the zero sphere. -/
theorem exists_rotation_iff_equal_norm (x y : V) :
    (∃ g : SO3, rotate g x = y) ↔ ‖y‖ = ‖x‖ := by
  refine ⟨?_,?_⟩
  · rintro ⟨g,rfl⟩
    exact rotate_preserves_norm g x
  · intro h
    obtain ⟨r,hr,hrx⟩ := determinant_one_moves_equal_norm
      (F := V) (by simp [V]) x y h.symm
    exact ⟨toSO3 r hr,(toSO3_rotate r hr x).trans hrx⟩

theorem rotation_orbit_eq_round_sphere (x : V) :
    MulAction.orbit SO3 x = Metric.sphere (0 : V) ‖x‖ := by
  ext y
  rw [MulAction.mem_orbit_iff]
  simpa only [Metric.mem_sphere,dist_zero_right,smul_rotate] using exists_rotation_iff_equal_norm x y

theorem rotations_fixed_zero_only (x : V) :
    (∀ g : SO3, rotate g x = x) ↔ x = 0 := by
  constructor
  · intro hf
    obtain ⟨g,hg⟩ := (exists_rotation_iff_equal_norm x (-x)).2 (norm_neg x)
    have e : x = -x := (hf g).symm.trans hg
    apply WithLp.ofLp_injective
    funext i
    have hi : x.ofLp i = -(x.ofLp i) := congrArg (fun a : V => a.ofLp i) e
    change x.ofLp i = 0
    linarith
  · rintro rfl g
    change WithLp.toLp 2 (g.val *ᵥ 0) = 0
    rw [Matrix.mulVec_zero]
    rfl

#print axioms determinant_one_moves_equal_norm
#print axioms rotate_preserves_inner
#print axioms rotate_preserves_norm
#print axioms exists_rotation_iff_equal_norm
#print axioms rotation_orbit_eq_round_sphere
#print axioms rotations_fixed_zero_only
end CannasHarness.Smooth.Ch22SphereOrbits
