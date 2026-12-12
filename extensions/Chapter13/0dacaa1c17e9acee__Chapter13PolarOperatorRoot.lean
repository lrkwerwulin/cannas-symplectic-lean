import CannasHarness.Chapter13MatrixRootSmooth
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

/-! # Canonical smooth positive roots of actual real Hilbert operators
A fixed orthonormal coding of the model is used only to invoke the proved
real-matrix root. No smoothly varying basis is selected. All identities
are then statements of the actual continuous real-linear operators. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ContDiff
namespace CannasHarness.Smooth.Ch13PolarOperatorRoot

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
abbrev Op (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := F →L[ℝ] F

/-- Actual symmetry and strict positivity, with no prior root. -/
def SymmetricPositive (A : Op F) : Prop :=
  A.IsSymmetric ∧ ∀ u : F, u ≠ 0 → 0 < inner ℝ (A u) u

def opMatrix : Op F ≃ₐ[ℝ] Matrix (Fin (finrank ℝ F)) (Fin (finrank ℝ F)) ℝ :=
  (Module.End.toContinuousLinearMap (𝕜 := ℝ) F).symm.trans
    (LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℝ F)).toAlgEquiv

/-- The matrix and operator coordinates have exactly the native topologies. -/
def opMatrixL : Op F ≃L[ℝ] Matrix (Fin (finrank ℝ F)) (Fin (finrank ℝ F)) ℝ :=
  opMatrix.toLinearEquiv.toContinuousLinearEquiv

omit [FiniteDimensional ℝ F] in
theorem symmetricPositive_injective {A : Op F} (h : SymmetricPositive A) :
    Function.Injective A := by
  apply A.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  change A u = 0 at hu
  by_contra hn
  have hp := h.2 u hn
  rw [hu,inner_zero_left] at hp
  exact (lt_irrefl 0) hp

theorem opMatrix_posDef {A : Op F} (h : SymmetricPositive A) : (opMatrix A).PosDef := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hp : A.IsPositive := (ContinuousLinearMap.isPositive_iff A).mpr ⟨h.1,fun u => by
    by_cases hu : u = 0
    · simp [hu]
    · exact (h.2 u hu).le⟩
  have hm : (opMatrix A).PosSemidef :=
    (LinearMap.posSemidef_toMatrix_iff (stdOrthonormalBasis ℝ F)).mpr hp.toLinearMap
  apply hm.posDef_iff_isUnit.mpr
  have hi := symmetricPositive_injective h
  exact (ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hi,LinearMap.surjective_of_injective (f := A.toLinearMap) hi⟩).map opMatrix.toAlgHom

theorem symmetricPositive_of_opMatrix {A : Op F} (h : (opMatrix A).PosDef) :
    SymmetricPositive A := by
  have hp : A.IsPositive :=
    (LinearMap.posSemidef_toMatrix_iff (stdOrthonormalBasis ℝ F)).mp h.posSemidef
  refine ⟨hp.isSymmetric,?_⟩
  intro u hu
  let b := stdOrthonormalBasis ℝ F
  have hm : (opMatrix A).toEuclideanLin =
      b.repr.toLinearMap.comp (A.toLinearMap.comp b.repr.symm.toLinearMap) := by
    change (A.toLinearMap.toMatrix b.toBasis b.toBasis).toEuclideanLin = _
    ext
    simp [LinearMap.toMatrix]
  have hpair (v : F) :
      star (b.repr v).ofLp ⬝ᵥ (opMatrix A *ᵥ (b.repr v).ofLp) = inner ℝ (A v) v := by
    have hh := EuclideanSpace.inner_eq_star_dotProduct (b.repr v)
      ((opMatrix A).toEuclideanLin (b.repr v))
    have he : (opMatrix A).toEuclideanLin (b.repr v) = b.repr (A v) := by
      rw [hm]
      change b.repr (A (b.repr.symm (b.repr v))) = b.repr (A v)
      rw [b.repr.symm_apply_apply]
    change inner ℝ (b.repr v) ((opMatrix A).toEuclideanLin (b.repr v)) =
      (opMatrix A *ᵥ (b.repr v).ofLp) ⬝ᵥ star (b.repr v).ofLp at hh
    rw [he,b.repr.inner_map_map,real_inner_comm,dotProduct_comm] at hh
    exact hh.symm
  rw [← hpair u]
  apply h.dotProduct_mulVec_pos
  intro hz
  have hz' : b.repr u = 0 := by simpa using congrArg (WithLp.toLp 2) hz
  exact hu (b.repr.injective (hz'.trans b.repr.map_zero.symm))

/-- The actual canonical root, in native operator space. -/
def root (A : Op F) : Op F := opMatrix.symm (CFC.sqrt (opMatrix A))

theorem root_positive (A : Op F) (h : SymmetricPositive A) : SymmetricPositive (root A) := by
  apply symmetricPositive_of_opMatrix
  change (opMatrix (opMatrix.symm (CFC.sqrt (opMatrix A)))).PosDef
  rw [opMatrix.apply_symm_apply]
  exact Ch13MatrixRootSmooth.sqrt_posDef _ (opMatrix_posDef h)

theorem root_square (A : Op F) (h : SymmetricPositive A) :
    (root A).comp (root A) = A := by
  apply opMatrix.injective
  change opMatrix (root A * root A) = opMatrix A
  rw [map_mul]
  simp only [root,opMatrix.apply_symm_apply]
  exact CFC.sqrt_mul_sqrt_self _ (opMatrix_posDef h).posSemidef.nonneg

/-- Positive root uniqueness in the genuine operator pairing. -/
theorem root_unique (A P : Op F) (hP : SymmetricPositive P) (hSq : P.comp P = A) :
    root A = P := by
  apply opMatrix.injective
  simp only [root,opMatrix.apply_symm_apply]
  apply CFC.sqrt_unique
  · rw [← map_mul]
    exact congrArg opMatrix hSq
  · exact (opMatrix_posDef hP).posSemidef.nonneg

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Smoothness of the actual native operator root along arbitrary smooth families. -/
theorem root_contDiffOn {s : Set X} {A : X → Op F}
    (hA : ContDiffOn ℝ ∞ A s) (hPos : ∀ x ∈ s, SymmetricPositive (A x)) :
    ContDiffOn ℝ ∞ (fun x => root (A x)) s := by
  have hm : ContDiffOn ℝ ∞ (fun x => opMatrix (A x)) s :=
    (opMatrixL (F := F)).contDiff.comp_contDiffOn hA
  have hr := Ch13MatrixRootSmooth.sqrt_contDiffOn hm (fun x hx => opMatrix_posDef (hPos x hx))
  exact (opMatrixL (F := F)).symm.contDiff.comp_contDiffOn hr

end CannasHarness.Smooth.Ch13PolarOperatorRoot
