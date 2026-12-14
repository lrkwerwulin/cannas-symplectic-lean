import CannasHarness.Chapter29LiteralBookIntervalSphereComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Topology Complex ComplexConjugate
namespace RawChapter29LiteralBookIntervalSphere

open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison

def hbot : BookHeight := ⟨-1,by constructor <;> norm_num⟩
def htop : BookHeight := ⟨1,by constructor <;> norm_num⟩

theorem raw_book_bottom_collapse (u v : BookUnitPhase) :
    Quotient.mk bookCylinderCollapseSetoid (u,hbot) = Quotient.mk bookCylinderCollapseSetoid (v,hbot) :=
  Quotient.sound ((bookCylinderLatitude_equal_iff _ _).mpr ⟨rfl,Or.inr (Or.inl rfl)⟩)

theorem raw_book_top_collapse (u v : BookUnitPhase) :
    Quotient.mk bookCylinderCollapseSetoid (u,htop) = Quotient.mk bookCylinderCollapseSetoid (v,htop) :=
  Quotient.sound ((bookCylinderLatitude_equal_iff _ _).mpr ⟨rfl,Or.inr (Or.inr rfl)⟩)

theorem raw_book_two_distinct_poles (u v : BookUnitPhase) :
    Quotient.mk bookCylinderCollapseSetoid (u,hbot) ≠ Quotient.mk bookCylinderCollapseSetoid (v,htop) := by
  intro he
  have hh := congrArg Subtype.val ((bookCylinderLatitude_equal_iff (u,hbot) (v,htop)).mp (Quotient.exact he)).1
  change (-1 : ℝ) = 1 at hh
  norm_num at hh

theorem raw_book_interior_phase_readout (u v : BookUnitPhase) (h : BookHeight)
    (hh : h.val ∈ Ioo (-1 : ℝ) 1)
    (he : bookCylinderLatitude (u,h) = bookCylinderLatitude (v,h)) : u = v := by
  rcases ((bookCylinderLatitude_equal_iff _ _).mp he).2 with hu | h0 | h1
  · exact hu
  · exact False.elim (hh.1.ne h0.symm)
  · exact False.elim (hh.2.ne h1)

theorem raw_author_level_exact_diagonal_phase (w v : BookAuthorIntervalLevel) :
    bookAuthorOrbitProjection w = bookAuthorOrbitProjection v ↔
      ∃ u : Metric.sphere (0 : ℂ) 1, ∀ i : Fin 2, u.val * w.val i = v.val i :=
  ⟨fun h => (bookAuthorDiagonalSetoid_iff w v).mp (Quotient.exact h),
    fun h => Quotient.sound ((bookAuthorDiagonalSetoid_iff w v).mpr h)⟩

theorem raw_author_level_sphere_height (w : BookAuthorIntervalLevel) :
    bookSphereHeight (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) =
      -1 + Real.pi * Complex.normSq (w.val 0) :=
  rfl

theorem raw_author_level_actual_rotation (u : BookUnitPhase) (w : BookAuthorIntervalLevel) :
    bookSphereHorizontal (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection (bookAuthorResidualRotation u w))) =
      u.val * bookSphereHorizontal (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) ∧
    bookSphereHeight (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection (bookAuthorResidualRotation u w))) =
      bookSphereHeight (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) :=
  bookAuthorResidualRotation_sphere u w

#print axioms raw_book_bottom_collapse
#print axioms raw_book_top_collapse
#print axioms raw_book_two_distinct_poles
#print axioms raw_book_interior_phase_readout
#print axioms raw_author_level_exact_diagonal_phase
#print axioms raw_author_level_sphere_height
#print axioms raw_author_level_actual_rotation
end RawChapter29LiteralBookIntervalSphere
