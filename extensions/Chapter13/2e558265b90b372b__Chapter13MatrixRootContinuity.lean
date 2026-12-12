import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-! # Canonical real matrix roots are continuous on the positive cone
The norm on real matrices is the genuine L² operator norm. We do not
assume an isometric real functional calculus (Mathlib does not provide
that instance here). Instead, the squaring map on the closed positive
cone is proper by the C⋆ norm identity and injective by positive-root
uniqueness. Its true inverse, CFC.sqrt, is therefore continuous. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Matrix Set Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace CannasHarness.Smooth.Ch13MatrixRootContinuity

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev Mat := Matrix n n ℝ

omit [DecidableEq n] in
/-- The positive semidefinite cone is closed in the actual matrix topology. -/
theorem nonneg_isClosed : IsClosed {A : Mat (n := n) | 0 ≤ A} := by
  have he : {A : Mat (n := n) | 0 ≤ A} =
      {A | star A = A} ∩ ⋂ x : n → ℝ, {A | 0 ≤ star x ⬝ᵥ (A *ᵥ x)} := by
    ext A
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    exact Matrix.nonneg_iff_posSemidef.trans Matrix.posSemidef_iff_dotProduct_mulVec
  rw [he]
  refine (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun x => ?_)
  exact isClosed_le continuous_const (by fun_prop)

/-- Norm coercivity of the actual squaring map on the positive cone. -/
theorem norm_square (A : Mat (n := n)) (hA : 0 ≤ A) : ‖A * A‖ = ‖A‖ ^ 2 := by
  have hs : star A = A := hA.posSemidef.1
  calc
    ‖A * A‖ = ‖star A * A‖ := by rw [hs]
    _ = ‖A‖ ^ 2 := by rw [CStarRing.norm_star_mul_self,pow_two]

private def squareNonneg (A : {A : Mat (n := n) // 0 ≤ A}) : Mat (n := n) := A.val * A.val

private theorem squareNonneg_proper : IsProperMap (squareNonneg (n := n)) := by
  have hval : IsProperMap ((↑) : {A : Mat (n := n) // 0 ≤ A} → Mat (n := n)) :=
    nonneg_isClosed.isClosedEmbedding_subtypeVal.isProperMap
  have hn : IsProperMap (fun A : Mat (n := n) => ‖A‖) := by
    have hh := isProperMap_dist (0 : Mat (n := n))
    change IsProperMap (fun A => dist (0 : Mat (n := n)) A) at hh
    simpa only [dist_zero_left] using hh
  have hp : IsProperMap (fun r : ℝ => r ^ 2) := by
    have hh := (Polynomial.X ^ 2 : Polynomial ℝ).isProperMap_eval (by simp)
    change IsProperMap (fun r => Polynomial.eval r (Polynomial.X ^ 2 : Polynomial ℝ)) at hh
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hh
  have hc : IsProperMap (fun A : {A : Mat (n := n) // 0 ≤ A} => ‖squareNonneg A‖) := by
    have hh := hp.comp (hn.comp hval)
    convert hh using 1
    ext A
    exact norm_square A.val A.property
  exact isProperMap_of_comp_of_t2 (by unfold squareNonneg; fun_prop) continuous_norm hc

private theorem squareNonneg_embedding :
    IsEmbedding (squareNonneg (n := n)) := by
  apply (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (by unfold squareNonneg; fun_prop) ?_ squareNonneg_proper.isClosedMap).isEmbedding
  intro A B h
  apply Subtype.ext
  exact (CFC.mul_self_eq_mul_self_iff A.val B.val A.property B.property).mp h

/-- Canonical positive root continuity for real matrices, including
singular positive semidefinite matrices and the zero-dimensional case. -/
theorem continuous_sqrt_nonneg :
    Continuous (fun A : {A : Mat (n := n) // 0 ≤ A} => CFC.sqrt A.val) := by
  let r : {A : Mat (n := n) // 0 ≤ A} → {A : Mat (n := n) // 0 ≤ A} :=
    fun A => ⟨CFC.sqrt A.val,CFC.sqrt_nonneg A.val⟩
  have hr : Continuous r := by
    apply squareNonneg_embedding.continuous_iff.mpr
    have he : squareNonneg ∘ r = ((↑) : {A : Mat (n := n) // 0 ≤ A} → Mat (n := n)) := by
      funext A
      exact CFC.sqrt_mul_sqrt_self A.val A.property
    rw [he]
    exact continuous_subtype_val
  exact continuous_subtype_val.comp hr

/-- Continuity on the actual ambient positive cone, not a new topology. -/
theorem continuousOn_sqrt :
    ContinuousOn (CFC.sqrt : Mat (n := n) → Mat (n := n)) {A | 0 ≤ A} :=
  continuousOn_iff_continuous_restrict.mpr continuous_sqrt_nonneg

end CannasHarness.Smooth.Ch13MatrixRootContinuity
