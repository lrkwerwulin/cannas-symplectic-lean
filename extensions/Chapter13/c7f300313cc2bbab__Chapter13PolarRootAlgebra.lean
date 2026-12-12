import CannasHarness.Chapter13PolarOperatorRoot
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! # Native positive-root inverse and commutation identities -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Module Set
open scoped Matrix.Norms.L2Operator MatrixOrder ContDiff
namespace CannasHarness.Smooth.Ch13PolarRootAlgebra
open Ch13PolarOperatorRoot
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A strictly positive native operator is an actual continuous equivalence. -/
def positiveEquiv (A : Op F) (h : SymmetricPositive A) : F ≃L[ℝ] F :=
  (LinearEquiv.ofBijective A.toLinearMap
    ⟨symmetricPositive_injective h,LinearMap.surjective_of_injective (symmetricPositive_injective h)⟩).toContinuousLinearEquiv

theorem positive_isInvertible (A : Op F) (h : SymmetricPositive A) : A.IsInvertible :=
  ⟨positiveEquiv A h,rfl⟩

theorem root_isInvertible (A : Op F) (h : SymmetricPositive A) : (root A).IsInvertible :=
  positive_isInvertible _ (root_positive A h)

omit [FiniteDimensional ℝ F] in
/-- Inversion preserves symmetry for actual invertible symmetric operators. -/
theorem inverse_symmetric (A : Op F) (hA : A.IsSymmetric) (hi : A.IsInvertible) :
    A.inverse.IsSymmetric := by
  intro u v
  have hu := hi.self_apply_inverse u
  have hv := hi.self_apply_inverse v
  calc
    inner ℝ (A.inverse u) v = inner ℝ (A.inverse u) (A (A.inverse v)) := congrArg _ hv.symm
    _ = inner ℝ (A (A.inverse u)) (A.inverse v) := (hA _ _).symm
    _ = inner ℝ u (A.inverse v) := congrArg (fun z => inner ℝ z (A.inverse v)) hu

/-- An arbitrary operator commuting with A commutes with its canonical
positive root. This follows from functional calculus, not a premise on roots. -/
theorem root_commutes (A B : Op F) (h : A.comp B = B.comp A) :
    (root A).comp B = B.comp (root A) := by
  have hm : Commute (opMatrix A) (opMatrix B) := by
    change opMatrix A * opMatrix B = opMatrix B * opMatrix A
    rw [← map_mul,← map_mul]
    exact congrArg opMatrix h
  have hh := hm.cfc_nnreal NNReal.sqrt
  rw [← CFC.sqrt_eq_cfc] at hh
  apply opMatrix.injective
  change opMatrix (root A * B) = opMatrix (B * root A)
  rw [map_mul,map_mul]
  simpa only [root,opMatrix.apply_symm_apply] using hh.eq

omit [FiniteDimensional ℝ F] in
/-- Commutation survives the genuine inverse. -/
theorem inverse_commutes (A B : Op F) (hi : A.IsInvertible)
    (h : A.comp B = B.comp A) (u : F) : A.inverse (B u) = B (A.inverse u) := by
  apply hi.injective
  rw [hi.self_apply_inverse]
  have he := DFunLike.congr_fun h (A.inverse u)
  change A (B (A.inverse u)) = B (A (A.inverse u)) at he
  rw [hi.self_apply_inverse] at he
  exact he.symm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Smoothness of the inverse of the canonical positive root, on any
parameter set, derived from native invertibility rather than supplied. -/
theorem inverse_root_contDiffOn {s : Set X} {A : X → Op F}
    (hA : ContDiffOn ℝ ∞ A s) (hPos : ∀ x ∈ s, SymmetricPositive (A x)) :
    ContDiffOn ℝ ∞ (fun x => (root (A x)).inverse) s := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  intro x hx
  exact ((root_isInvertible (A x) (hPos x hx)).contDiffAt_map_inverse (n := ∞)).comp_contDiffWithinAt x (root_contDiffOn hA hPos x hx)

end CannasHarness.Smooth.Ch13PolarRootAlgebra
