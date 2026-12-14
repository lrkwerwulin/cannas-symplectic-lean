import CannasHarness.Chapter30ActualFixedOrbitCenteredSection

/-! Split lifts of the native derivative of the literal fixed-level
orbit class. Translation and right splitting use actual chart
derivatives, not a replacement linear quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter
open scoped ContDiff Manifold

variable {G E H X : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)
local notation "Dp" => (mfderiv IX IQ p)

/-- A tangent right lift at an actual representative of the indicated
literal orbit class, for the actual manifold derivative. -/
structure BookActualOrbitTangentLift (G : Type*) [Group G] {E H X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
    [ChartedSpace H (BookBandOrbitQuotient G X)]
    (b : BookBandOrbitQuotient G X) where
  point : X
  class_eq : (bookBandOrbitClass G : X → BookBandOrbitQuotient G X) point = b
  lift : H →L[ℝ] E
  right : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H)
    (bookBandOrbitClass G : X → BookBandOrbitQuotient G X) point).comp lift =
      ContinuousLinearMap.id ℝ H

namespace BookActualOrbitTangentLift

theorem right_apply {b : Q} (L : BookActualOrbitTangentLift (E:=E) (H:=H) G b) (v : H) :
    Dp L.point (L.lift v) = v := DFunLike.congr_fun L.right v

end BookActualOrbitTangentLift

/-- Every orbit class has a genuine right lift, chosen from an actual
native local section, not from a supplied splitting of a quotient. -/
def bookActualFixedOrbitChosenTangentLift
    (A : BookFixedOrbitProjection (E:=E) (F:=H) G (X:=X)) (b : Q) :
    BookActualOrbitTangentLift (E:=E) (H:=H) G b :=
  Classical.choice (show Nonempty (BookActualOrbitTangentLift (E:=E) (H:=H) G b) from by
    obtain ⟨x,hx,R,hR⟩ := book_actual_fixed_orbit_projection_right_split A b
    exact ⟨⟨x,hx,R,hR⟩⟩)

/-- At any specified actual level point the derivative of its genuine
centered section germ is a right inverse to the class derivative. -/
theorem BookActualCenteredOrbitSection.germ_derivative_right
    {x : X} (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
    (A : BookFixedOrbitProjection (E:=E) (F:=H) G (X:=X)) :
    (Dp x).comp (mfderiv IQ IX S.germ (p x)) = ContinuousLinearMap.id ℝ H := by
  have hC := mfderiv_comp (I:=IQ) (I':=IX) (I'':=IQ) (p x)
    (A.smoothClass.mdifferentiableAt (by simp))
    (S.germ_smooth_at.mdifferentiableAt (by simp))
  rw [S.germ_center] at hC
  exact hC.symm.trans ((S.germ_projection.mfderiv_eq (I:=IQ) (I':=IQ)).trans mfderiv_id)

/-- This lift is anchored at the specified representative and uses
the derivative of that very centered local section. -/
def BookActualCenteredOrbitSection.tangentLift
    {x : X} (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
    (A : BookFixedOrbitProjection (E:=E) (F:=H) G (X:=X)) :
    BookActualOrbitTangentLift (E:=E) (H:=H) G (p x) :=
  ⟨x,rfl,mfderiv IQ IX S.germ (p x),S.germ_derivative_right A⟩

/-- Exact derivative identity for a fixed actual translation; both
base points are its real source and target level points. -/
theorem book_actual_fixed_orbit_projection_translation_jet
    (A : BookFixedOrbitProjection (E:=E) (F:=H) G (X:=X))
    (g : G) (hg : ContMDiff IX IX ∞ (fun x : X => g • x)) (x : X) :
    (Dp (g • x)).comp (mfderiv IX IX (fun y : X => g • y) x) = Dp x := by
  have hEq : (p ∘ fun y : X => g • y) = p :=
    funext (book_actual_fixed_orbit_class_smul G g)
  have h := mfderiv_comp (I:=IX) (I':=IX) (I'':=IQ) x
    (A.smoothClass.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  rw [hEq] at h
  exact h.symm

end Cannas.ActualBookNearbyFree
