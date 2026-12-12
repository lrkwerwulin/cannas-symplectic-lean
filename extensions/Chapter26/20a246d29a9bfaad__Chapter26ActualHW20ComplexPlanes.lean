import CannasHarness.Chapter26ActualHW20Rows
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The target is the type of genuine complex submodules of the stated
dimension. Every plane has an orthonormal frame and its intrinsic
orthogonal projection agrees with the actual rectangular matrix invariant. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Matrix Matrix.Norms.Operator InnerProductSpace
namespace CannasHarness.Smooth.Ch26HW20

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

local notation "Eι" => EuclideanSpace ℂ ι
local notation "Eκ" => EuclideanSpace ℂ κ
local notation "Aₘ" => Matrix ι κ ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ

abbrev ActualComplexPlanes (κ : Type) [Fintype κ] (k : ℕ) :=
  {L : Submodule ℂ (EuclideanSpace ℂ κ) // finrank ℂ L = k}

section Adjoint
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem matrix_euclidean_inner_right (M : Matrix m n ℂ)
    (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) :
    ⟪x, M.toEuclideanLin y⟫_ℂ = ⟪Mᴴ.toEuclideanLin x, y⟫_ℂ := by
  change ((M *ᵥ WithLp.ofLp y) ⬝ᵥ star (WithLp.ofLp x)) =
    (WithLp.ofLp y ⬝ᵥ star (Mᴴ *ᵥ WithLp.ofLp x))
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
    dotProduct_comm (M *ᵥ WithLp.ofLp y),
    Matrix.dotProduct_mulVec,dotProduct_comm]

theorem matrix_isometry_gram (C : Matrix m n ℂ)
    (h : ∀ x y : EuclideanSpace ℂ n,
      ⟪C.toEuclideanLin x, C.toEuclideanLin y⟫_ℂ = ⟪x,y⟫_ℂ) :
    Cᴴ * C = (1 : Matrix n n ℂ) := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same,Matrix.toLpLin_one]
  apply LinearMap.ext
  intro y
  change Cᴴ.toEuclideanLin (C.toEuclideanLin y) = y
  let z := Cᴴ.toEuclideanLin (C.toEuclideanLin y) - y
  have hz := h z y
  have hh : ⟪z,z⟫_ℂ = 0 := by
    change ⟪z, Cᴴ.toEuclideanLin (C.toEuclideanLin y) - y⟫_ℂ = 0
    rw [inner_sub_right,matrix_euclidean_inner_right Cᴴ,Matrix.conjTranspose_conjTranspose,hz,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

end Adjoint

def frameInclusion (a : RowStiefel ι κ) : Eι →ₗ[ℂ] Eκ :=
    (a : Aₘ)ᴴ.toEuclideanLin

theorem matrix_frame_left_inverse (a : RowStiefel ι κ) :
    (a : Aₘ).toEuclideanLin.comp (frameInclusion a) = LinearMap.id := by
  rw [frameInclusion,← Matrix.toLpLin_mul_same,a.2,Matrix.toLpLin_one]

theorem frameInclusion_injective (a : RowStiefel ι κ) : Injective (frameInclusion a) := by
  have h : LeftInverse (a : Aₘ).toEuclideanLin (frameInclusion a) :=
    fun x => DFunLike.congr_fun (matrix_frame_left_inverse a) x
  exact h.injective

def framePlane (a : RowStiefel ι κ) : ActualComplexPlanes κ (Fintype.card ι) :=
  ⟨LinearMap.range (frameInclusion a),
    (LinearMap.finrank_range_of_inj (frameInclusion_injective a)).trans finrank_euclideanSpace⟩

theorem framePlane_val (a : RowStiefel ι κ) :
    (framePlane a).1 = LinearMap.range (frameInclusion a) := rfl

/-- Surjectivity onto all k-planes is proved by their genuine Hermitian
orthonormal bases; neither a frame nor an identification is an extra input. -/
theorem framePlane_surjective :
    Surjective (framePlane : RowStiefel ι κ → ActualComplexPlanes κ (Fintype.card ι)) := by
  intro L
  let b : OrthonormalBasis ι ℂ L.1 :=
    (stdOrthonormalBasis ℂ L.1).reindex (Fintype.equivFinOfCardEq L.2.symm).symm
  let f : Eι →ₗᵢ[ℂ] Eκ := L.1.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let C : Matrix κ ι ℂ := Matrix.toEuclideanLin.symm f.toLinearMap
  have hC : C.toEuclideanLin = f.toLinearMap := Matrix.toEuclideanLin.apply_symm_apply _
  have hCC : Cᴴ * C = (1 : Matrix ι ι ℂ) := by
    apply matrix_isometry_gram
    intro x y
    rw [hC]
    exact f.inner_map_map x y
  let a : RowStiefel ι κ := ⟨Cᴴ,by simpa only [Matrix.conjTranspose_conjTranspose] using hCC⟩
  refine ⟨a,Subtype.ext ?_⟩
  change LinearMap.range (frameInclusion a) = L.1
  have ha : frameInclusion a = f.toLinearMap := by
    change Cᴴᴴ.toEuclideanLin = f.toLinearMap
    rw [Matrix.conjTranspose_conjTranspose,hC]
  have hr : LinearMap.range b.repr.symm.toLinearEquiv.toLinearMap = ⊤ :=
    b.repr.symm.toLinearEquiv.range
  rw [ha]
  change LinearMap.range (L.1.subtype.comp b.repr.symm.toLinearEquiv.toLinearMap) = L.1
  rw [LinearMap.range_comp_of_range_eq_top _ hr,Submodule.range_subtype]

/-- Intrinsic orthogonal projection onto the actual plane, in the ambient
standard complex coordinates. -/
def complexPlaneProjector {k : ℕ} (L : ActualComplexPlanes κ k) : Matrix κ κ ℂ :=
  Matrix.toEuclideanLin.symm L.1.starProjection.toLinearMap

theorem complexPlaneProjector_range {k : ℕ} (L : ActualComplexPlanes κ k) :
    LinearMap.range (complexPlaneProjector L).toEuclideanLin = L.1 := by
  rw [complexPlaneProjector,LinearEquiv.apply_symm_apply]
  exact L.1.range_starProjection

theorem complexPlaneProjector_injective {k : ℕ} :
    Injective (complexPlaneProjector : ActualComplexPlanes κ k → Matrix κ κ ℂ) := by
  intro L L' h
  apply Subtype.ext
  rw [← complexPlaneProjector_range L,← complexPlaneProjector_range L',h]

theorem complexPlaneProjector_of_frame (a : RowStiefel ι κ) :
    complexPlaneProjector (framePlane a) = rowProjector a := by
  apply Matrix.toEuclideanLin.injective
  rw [complexPlaneProjector,LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change (LinearMap.range (frameInclusion a)).starProjection x = (rowProjector a).toEuclideanLin x
  have hcomp : (rowProjector a).toEuclideanLin =
      (frameInclusion a).comp (a : Aₘ).toEuclideanLin := by
    rw [rowProjector,Matrix.toLpLin_mul_same]
    rfl
  have hfix : (a : Aₘ).toEuclideanLin.comp (rowProjector a).toEuclideanLin = (a : Aₘ).toEuclideanLin := by
    rw [← Matrix.toLpLin_mul_same,row_coe_mul_projector]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨(a : Aₘ).toEuclideanLin x, DFunLike.congr_fun hcomp.symm x⟩
  · intro w hw
    obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp hw
    change ⟪x - (rowProjector a).toEuclideanLin x, (a : Aₘ)ᴴ.toEuclideanLin y⟫_ℂ = 0
    rw [matrix_euclidean_inner_right, Matrix.conjTranspose_conjTranspose,map_sub]
    have hh := DFunLike.congr_fun hfix x
    change (a : Aₘ).toEuclideanLin ((rowProjector a).toEuclideanLin x) = (a : Aₘ).toEuclideanLin x at hh
    rw [hh,sub_self,inner_zero_left]

theorem framePlane_exact_orbits (a b : RowStiefel ι κ) :
    MulAction.orbitRel U (RowStiefel ι κ) a b ↔ framePlane a = framePlane b := by
  rw [rowProjector_exact_orbits,← complexPlaneProjector_of_frame a,
    ← complexPlaneProjector_of_frame b]
  exact complexPlaneProjector_injective.eq_iff

#print axioms matrix_euclidean_inner_right
#print axioms matrix_isometry_gram
#print axioms frameInclusion_injective
#print axioms framePlane_surjective
#print axioms complexPlaneProjector_range
#print axioms complexPlaneProjector_injective
#print axioms complexPlaneProjector_of_frame
#print axioms framePlane_exact_orbits
end CannasHarness.Smooth.Ch26HW20
