import CannasHarness.Chapter17ActualKodairaThurstonSingularSquareBoundaries

/-! HW23(2c), footnote 20: an arbitrary genuine continuous square has its
oriented four-edge boundary in the original continuous singular-chain model.
The affine triangles are the exact already accepted ones; no edges need be constant. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

noncomputable section
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualSingularSignedSquare

open CannasHarness.Ch17ActualKodairaThurston

variable {X : Type*} [TopologicalSpace X]

/-- All four edges use increasing original interval clock; the orientations
of the top and left appear as minus signs in the boundary. -/
def signedSquareBottom (H : C(I × I,X)) : KTSingularSimplex X 1 :=
  H.comp (ktSingularSquareClock ![0,1] ![0,0])

def signedSquareRight (H : C(I × I,X)) : KTSingularSimplex X 1 :=
  H.comp (ktSingularSquareClock ![1,1] ![0,1])

def signedSquareTop (H : C(I × I,X)) : KTSingularSimplex X 1 :=
  H.comp (ktSingularSquareClock ![0,1] ![1,1])

def signedSquareLeft (H : C(I × I,X)) : KTSingularSimplex X 1 :=
  H.comp (ktSingularSquareClock ![0,0] ![0,1])

private theorem signedSquare_constant_pair_clock (t : I) (s : KTSingularDelta 1) :
    ktSingularClock ![t,t] s = t := by
  rw [show (![t,t] : Fin 2 → I) = fun _ ↦ t by funext j; fin_cases j <;> rfl]
  exact ktSingularClock_const t s

theorem signedSquareBottom_eval (H : C(I × I,X)) (s : KTSingularDelta 1) :
    signedSquareBottom H s = H (ktSingularEdgeClock s,0) := by
  change H (ktSingularEdgeClock s,ktSingularClock ![0,0] s) = _
  rw [signedSquare_constant_pair_clock]

theorem signedSquareRight_eval (H : C(I × I,X)) (s : KTSingularDelta 1) :
    signedSquareRight H s = H (1,ktSingularEdgeClock s) := by
  change H (ktSingularClock ![1,1] s,ktSingularEdgeClock s) = _
  rw [signedSquare_constant_pair_clock]

theorem signedSquareTop_eval (H : C(I × I,X)) (s : KTSingularDelta 1) :
    signedSquareTop H s = H (ktSingularEdgeClock s,1) := by
  change H (ktSingularEdgeClock s,ktSingularClock ![1,1] s) = _
  rw [signedSquare_constant_pair_clock]

theorem signedSquareLeft_eval (H : C(I × I,X)) (s : KTSingularDelta 1) :
    signedSquareLeft H s = H (0,ktSingularEdgeClock s) := by
  change H (ktSingularClock ![0,0] s,ktSingularEdgeClock s) = _
  rw [signedSquare_constant_pair_clock]

/-- Faces of the positively oriented lower-right triangle, using exactly its
original native parameterization from the older square provider. -/
theorem signedSquareA_faces (H : C(I × I,X)) :
    ktSingularFace (ktSingularSquareA H) 0 = signedSquareRight H ∧
    ktSingularFace (ktSingularSquareA H) 1 = ktSingularSquareDiagonal H ∧
    ktSingularFace (ktSingularSquareA H) 2 = signedSquareBottom H := by
  refine ⟨ContinuousMap.ext (fun s ↦ ?_),ContinuousMap.ext (fun s ↦ ?_),
    ContinuousMap.ext (fun s ↦ ?_)⟩
  · change H (ktSingularClock ![0,1,1] (ktSingularCoface 0 s),
      ktSingularClock ![0,0,1] (ktSingularCoface 0 s)) = _
    rw [ktSingularClock_three_face,ktSingularClock_three_face]
    rfl
  · change H (ktSingularClock ![0,1,1] (ktSingularCoface 1 s),
      ktSingularClock ![0,0,1] (ktSingularCoface 1 s)) = _
    rw [ktSingularClock_three_face,ktSingularClock_three_face]
    rfl
  · change H (ktSingularClock ![0,1,1] (ktSingularCoface 2 s),
      ktSingularClock ![0,0,1] (ktSingularCoface 2 s)) = _
    rw [ktSingularClock_three_face,ktSingularClock_three_face]
    rfl

/-- Faces of the original upper-left triangle; it occurs with a minus sign
in the oriented filling, so the very same diagonal cancels. -/
theorem signedSquareB_faces (H : C(I × I,X)) :
    ktSingularFace (ktSingularSquareB H) 0 = signedSquareTop H ∧
    ktSingularFace (ktSingularSquareB H) 1 = ktSingularSquareDiagonal H ∧
    ktSingularFace (ktSingularSquareB H) 2 = signedSquareLeft H := by
  refine ⟨ContinuousMap.ext (fun s ↦ ?_),ContinuousMap.ext (fun s ↦ ?_),
    ContinuousMap.ext (fun s ↦ ?_)⟩
  · change H (ktSingularClock ![0,0,1] (ktSingularCoface 0 s),
      ktSingularClock ![0,1,1] (ktSingularCoface 0 s)) = _
    rw [ktSingularClock_three_face,ktSingularClock_three_face]
    rfl
  · change H (ktSingularClock ![0,0,1] (ktSingularCoface 1 s),
      ktSingularClock ![0,1,1] (ktSingularCoface 1 s)) = _
    rw [ktSingularClock_three_face,ktSingularClock_three_face]
    rfl
  · change H (ktSingularClock ![0,0,1] (ktSingularCoface 2 s),
      ktSingularClock ![0,1,1] (ktSingularCoface 2 s)) = _
    rw [ktSingularClock_three_face,ktSingularClock_three_face]
    rfl

def actualSignedSquareFilling (H : C(I × I,X)) : KTSingularChain X 2 :=
  FreeAbelianGroup.of (ktSingularSquareA H) - FreeAbelianGroup.of (ktSingularSquareB H)

theorem actualSignedSquare_boundary (H : C(I × I,X)) :
    ktSingularBoundaryTwo X (actualSignedSquareFilling H) =
      FreeAbelianGroup.of (signedSquareBottom H) + FreeAbelianGroup.of (signedSquareRight H) -
        FreeAbelianGroup.of (signedSquareTop H) - FreeAbelianGroup.of (signedSquareLeft H) := by
  obtain ⟨a0,a1,a2⟩ := signedSquareA_faces H
  obtain ⟨b0,b1,b2⟩ := signedSquareB_faces H
  rw [actualSignedSquareFilling,map_sub,ktSingularBoundaryTwo_generator,
    ktSingularBoundaryTwo_generator,a0,a1,a2,b0,b1,b2]
  abel

/-- Every actual cocycle annihilates this signed four-edge combination. -/
theorem actualSignedSquare_cocycle {K : Type*} [AddCommGroup K] (H : C(I × I,X))
    (c : KTSingularSimplex X 1 → K)
    (hc : (FreeAbelianGroup.lift c).comp (ktSingularBoundaryTwo X) = 0) :
    c (signedSquareBottom H) + c (signedSquareRight H) -
      c (signedSquareTop H) - c (signedSquareLeft H) = 0 := by
  have h := DFunLike.congr_fun hc (actualSignedSquareFilling H)
  simpa only [AddMonoidHom.comp_apply,actualSignedSquare_boundary,map_sub,map_add,
    FreeAbelianGroup.lift_apply_of,AddMonoidHom.zero_apply] using h

#print axioms signedSquareBottom_eval
#print axioms signedSquareRight_eval
#print axioms signedSquareTop_eval
#print axioms signedSquareLeft_eval
#print axioms signedSquareA_faces
#print axioms signedSquareB_faces
#print axioms actualSignedSquare_boundary
#print axioms actualSignedSquare_cocycle
end CannasHarness.Smooth.HW23ActualSingularSignedSquare
