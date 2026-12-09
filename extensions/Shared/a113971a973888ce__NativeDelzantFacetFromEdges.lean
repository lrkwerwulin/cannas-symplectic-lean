import NativeDelzantFinitePrimitiveRows
import NativeDelzantVertexRowFacets
import NativeDelzantFacetExhaustion

/-! Delzant existence, Thm. 28.2: the finite genuine nonempty facet family
is extracted from the original incident integral edges of the finite hull,
not supplied as a second hypothesis. This layer precedes quotient construction. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section
open Set
open scoped BigOperators
namespace NativeDelzantVertexCone

variable {n : ℕ}

/-- The literal outward row is the negative of its real edge coordinate. -/
theorem actualRowValue_eq_neg_repr {s : Set (Fin n → ℝ)} (R : ActualIntegralEdgeData s)
    (k : IntegralRowIndex s) (x : Fin n → ℝ) :
    actualRowValue R k x = -(realBasis (R.basis k.1)).repr x k.2 := by
  rw [realBasis_repr_eq_dualRow]
  unfold actualRowValue actualOutwardRow
  simp only [Pi.neg_apply,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

theorem actualRowValue_eq_bound_iff {s : Set (Fin n → ℝ)} (R : ActualIntegralEdgeData s)
    (k : IntegralRowIndex s) (x : Fin n → ℝ) :
    actualRowValue R k x = actualRowBound R k ↔
      (realBasis (R.basis k.1)).repr (x-k.1.1) k.2 = 0 := by
  simp only [actualRowBound, actualRowValue_eq_neg_repr, neg_inj,
    map_sub,Finsupp.sub_apply,sub_eq_zero]

theorem actualEqualityFace_eq_vertexRowFace {s : Set (Fin n → ℝ)}
    (R : ActualIntegralEdgeData s) (k : IntegralRowIndex s) :
    equalityFace (convexHull ℝ s) (actualRowValue R k) (actualRowBound R k) =
      vertexRowFace s k.1.1 (realBasis (R.basis k.1)) k.2 := by
  ext x
  exact and_congr_right (fun _ ↦ actualRowValue_eq_bound_iff R k x)

theorem actualHull_vectorSpan_eq_top {s : Set (Fin n → ℝ)} (hs : s.Finite)
    (hne : s.Nonempty) (R : ActualIntegralEdgeData s) :
    vectorSpan ℝ (convexHull ℝ s) = ⊤ := by
  obtain ⟨p,hp⟩ := (hs.isCompact_convexHull ℝ).extremePoints_nonempty hne.convexHull
  exact hull_vectorSpan_eq_top_of_basis_steps p hp.1 (realBasis (R.basis ⟨p,hp⟩))
    (actualIntegralEdge_step_hull R ⟨p,hp⟩)

theorem actualRow_continuous {s : Set (Fin n → ℝ)} (R : ActualIntegralEdgeData s)
    (k : IntegralRowIndex s) : Continuous (actualRowValue R k) :=
  continuous_finsetSum _ (fun j _ ↦ (continuous_apply j).mul continuous_const)

theorem actualRow_isNonemptyFacet {s : Set (Fin n → ℝ)} (hs : s.Finite)
    (R : ActualIntegralEdgeData s) (k : IntegralRowIndex s) :
    NonemptyFacet (convexHull ℝ s)
      (equalityFace (convexHull ℝ s) (actualRowValue R k) (actualRowBound R k)) := by
  rw [actualEqualityFace_eq_vertexRowFace]
  let b := realBasis (R.basis k.1)
  refine ⟨vertexRowFace_convex s k.1.1 b k.2,
    vertexRowFace_extreme hs k.1.1 k.1.property b (actualIntegralEdge_incidence R k.1) k.2,
    ⟨k.1.1,k.1.property.1,by simp⟩,?_⟩
  have h := vertexRowFace_dim k.1.1 k.1.property.1 b k.2 (actualIntegralEdge_step_hull R k.1)
  simpa [Module.finrank_pi_fintype] using h

/-- Every facet of the original finite Delzant hull is exactly a row from
the actual chosen primitive integral bases, with no listed-facet input. -/
theorem actualRows_exhaust_nonemptyFacets {s : Set (Fin n → ℝ)} (hs : s.Finite)
    (hne : s.Nonempty) (R : ActualIntegralEdgeData s) (F : Set (Fin n → ℝ))
    (hF : NonemptyFacet (convexHull ℝ s) F) :
    ∃ k : IntegralRowIndex s,
      F = equalityFace (convexHull ℝ s) (actualRowValue R k) (actualRowBound R k) := by
  have hS : ((convexHull ℝ s).extremePoints ℝ).Finite := hs.subset extremePoints_convexHull_subset
  letI : Fintype ((convexHull ℝ s).extremePoints ℝ) := hS.fintype
  exact exists_row_eq_nonemptyFacet hs (actualHull_vectorSpan_eq_top hs hne R)
    (actualRowValue R) (actualRowBound R) (actualRow_continuous R)
    (intersection_actualRows_eq_hull hs hne R) (actualRow_isNonemptyFacet hs R) F hF

end NativeDelzantVertexCone
