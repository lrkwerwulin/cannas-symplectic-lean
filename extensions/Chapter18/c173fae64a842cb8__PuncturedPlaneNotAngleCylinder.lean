import CannasHarness.CannasSix.Ch18.TwicePuncturedPlaneEnds
import CannasHarness.CodexAIGCIntegrable
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.PathConnected

/-! The actual twice-punctured plane is path connected and is not
homeomorphic to any of the native rank-two angle cylinders. The
three ranks mean the plane, real-times-circle and the compact torus.
No group action or original Hamiltonian flow is part of this negative
topological conclusion. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

noncomputable section
open Set Filter Function Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch18PuncturedPlane

open Ch18EndObstruction

/-- Canonical explicit identification of the Euclidean rank-two
coordinates used in the book with the real plane. -/
def euclideanPlane : IntegralCoordinates 2 ≃ₜ Plane :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans (Homeomorph.finTwoArrow : (Fin 2 → ℝ) ≃ₜ Plane)

private def realCoordinates : IntegralCoordinates 1 ≃ₜ ℝ :=
  (PiLp.homeomorph 2 (fun _ : Fin 1 => ℝ)).trans (Homeomorph.funUnique (Fin 1) ℝ)

theorem not_threeEscapingColours_angleCylinder (k : ℕ) (hk : k ≤ 2) :
    ¬ ThreeEscapingColours (CylinderOfAngles 2 k) := by
  interval_cases k
  · letI : Unique (Fin 0 → Circle) := ⟨⟨fun i => i.elim0⟩,fun f => funext (fun i => i.elim0)⟩
    let e : CylinderOfAngles 2 0 ≃ₜ Plane :=
      (Homeomorph.prodUnique (IntegralCoordinates 2) (Fin 0 → Circle)).trans euclideanPlane
    exact fun H => not_threeEscapingColours_real_plane (threeEscapingColours_homeomorph e H)
  · let e : CylinderOfAngles 2 1 ≃ₜ ℝ × Circle :=
      realCoordinates.prodCongr (Homeomorph.funUnique (Fin 1) Circle)
    exact fun H => not_threeEscapingColours_real_prod (threeEscapingColours_homeomorph e H)
  · letI : Unique (IntegralCoordinates 0) := ⟨⟨0⟩,fun f => by ext i; exact i.elim0⟩
    let e : CylinderOfAngles 2 2 ≃ₜ (Fin 2 → Circle) :=
      Homeomorph.uniqueProd (IntegralCoordinates 0) (Fin 2 → Circle)
    exact fun H => not_threeEscapingColours_compact _ (threeEscapingColours_homeomorph e H)

theorem twice_punctured_plane_not_angleCylinder (k : ℕ) (hk : k ≤ 2) :
    ¬ Nonempty (UnpuncturedPoints ≃ₜ CylinderOfAngles 2 k) := by
  rintro ⟨e⟩
  exact not_threeEscapingColours_angleCylinder k hk
    (threeEscapingColours_homeomorph e twice_punctured_plane_three_escaping_colours)

private def horizontal (x y : ℝ) : Path ((0 : ℝ),y) (x,y) where
  toFun t := (t.val * x,y)
  continuous_toFun := (continuous_subtype_val.mul continuous_const).prodMk continuous_const
  source' := by change (0*x,y) = (0,y); rw [zero_mul]
  target' := by change (1*x,y) = (x,y); rw [one_mul]

private def vertical (x y : ℝ) : Path (x,(0 : ℝ)) (x,y) where
  toFun t := (x,t.val * y)
  continuous_toFun := continuous_const.prodMk (continuous_subtype_val.mul continuous_const)
  source' := by change (x,0*y) = (x,0); rw [zero_mul]
  target' := by change (x,1*y) = (x,y); rw [one_mul]

private theorem horizontalAxis (x : ℝ) : JoinedIn (holesᶜ : Set Plane) (0,0) (x,0) := by
  refine ⟨horizontal x 0,?_⟩
  intro t h
  have he : (horizontal x 0) t = holePlus ∨ (horizontal x 0) t = holeMinus := by
    simpa only [holes,mem_insert_iff,mem_singleton_iff] using h
  rcases he with he|he <;> have hf := congrArg Prod.snd he <;> norm_num [horizontal,holePlus,holeMinus] at hf

private theorem verticalAxis (y : ℝ) : JoinedIn (holesᶜ : Set Plane) (0,0) (0,y) := by
  refine ⟨vertical 0 y,?_⟩
  intro t h
  have he : (vertical 0 y) t = holePlus ∨ (vertical 0 y) t = holeMinus := by
    simpa only [holes,mem_insert_iff,mem_singleton_iff] using h
  rcases he with he|he <;> have hf := congrArg Prod.fst he <;> norm_num [vertical,holePlus,holeMinus] at hf

/-- A literal polygonal path from the origin to every non-puncture:
use the vertical segment when its first coordinate is not ±1, and
otherwise a horizontal segment avoiding the other diagonal puncture. -/
theorem origin_joinedIn_twice_punctured_plane (q : Plane) (hq : q ∈ (holesᶜ : Set Plane)) :
    JoinedIn (holesᶜ : Set Plane) (0,0) q := by
  obtain ⟨x,y⟩ := q
  by_cases hx : x = 1
  · subst x
    have hy : y ≠ 1 := fun hy => hq (Or.inl (Prod.ext rfl hy))
    apply (verticalAxis y).trans
    refine ⟨horizontal 1 y,?_⟩
    intro t h
    have he : horizontal 1 y t = holePlus ∨ horizontal 1 y t = holeMinus := by
      simpa only [holes,mem_insert_iff,mem_singleton_iff] using h
    rcases he with he|he
    · exact hy (congrArg Prod.snd he)
    · have ht : t.val * (1 : ℝ) = -1 := congrArg Prod.fst he
      linarith [t.property.1]
  · by_cases hx' : x = -1
    · subst x
      have hy : y ≠ -1 := fun hy => hq (Or.inr (Prod.ext rfl hy))
      apply (verticalAxis y).trans
      refine ⟨horizontal (-1) y,?_⟩
      intro t h
      have he : horizontal (-1) y t = holePlus ∨ horizontal (-1) y t = holeMinus := by
        simpa only [holes,mem_insert_iff,mem_singleton_iff] using h
      rcases he with he|he
      · have ht : t.val * (-1 : ℝ) = 1 := congrArg Prod.fst he
        linarith [t.property.1]
      · exact hy (congrArg Prod.snd he)
    · apply (horizontalAxis x).trans
      refine ⟨vertical x y,?_⟩
      intro t h
      have he : vertical x y t = holePlus ∨ vertical x y t = holeMinus := by
        simpa only [holes,mem_insert_iff,mem_singleton_iff] using h
      rcases he with he|he
      · exact hx (congrArg Prod.fst he)
      · exact hx' (congrArg Prod.fst he)

theorem twice_punctured_plane_pathConnected :
    IsPathConnected (holesᶜ : Set Plane) := by
  refine ⟨(0,0),(horizontalAxis 0).source_mem,origin_joinedIn_twice_punctured_plane⟩

end CannasHarness.Smooth.Ch18PuncturedPlane
