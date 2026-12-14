import CannasHarness.HW23ActualTriangleSquareClock

/-! This audit uses genuine integer singular-chain generators, four original
edge clocks, and the collapsed-top correction for any continuous 2-simplex. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualTriangleSquareClock.Raw

open CannasHarness.Ch17ActualKodairaThurston
open CannasHarness.Smooth.HW23ActualSingularSignedSquare

theorem raw_actual_signed_square_triangle_boundary
    {X : Type*} [TopologicalSpace X] (H : C(I × I,X)) (S : KTSingularSimplex X 2) :
    ktSingularBoundaryTwo X
      (FreeAbelianGroup.of (ktSingularSquareA H) - FreeAbelianGroup.of (ktSingularSquareB H)) =
      FreeAbelianGroup.of (signedSquareBottom H) + FreeAbelianGroup.of (signedSquareRight H) -
        FreeAbelianGroup.of (signedSquareTop H) - FreeAbelianGroup.of (signedSquareLeft H) ∧
    (∀ t : I, triangleSquareClock (t,1) = ktSingularVertex 2 2) ∧
    ktSingularBoundaryTwo X
      (FreeAbelianGroup.of (ktSingularSquareA (S.comp triangleSquareClock)) -
        FreeAbelianGroup.of (ktSingularSquareB (S.comp triangleSquareClock))) =
      ktSingularBoundaryTwo X (FreeAbelianGroup.of S) -
        FreeAbelianGroup.of (ktSingularConstant 1 (S (ktSingularVertex 2 2))) := by
  exact ⟨actualSignedSquare_boundary H,triangleSquareClock_top,triangleSquareClock_signed_boundary S⟩

#print axioms raw_actual_signed_square_triangle_boundary
end CannasHarness.Smooth.HW23ActualTriangleSquareClock.Raw
