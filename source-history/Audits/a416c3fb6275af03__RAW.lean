import CannasHarness.Chapter27ActualCP2OriginalFaceStabilizers

/-! Independent source-scope audit of §27.3 Example 2: the original
actual CP² action, signed moment triangle, fixed rays and all three
actual relative open-edge stabilizers. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped BigOperators Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch21HW16
open CannasHarness.Smooth.Ch26HW20Hopf
open CannasHarness.Smooth.Ch26HW20NativeCP
open CannasHarness.Smooth.Ch27CPBookPolytope
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

local notation "T" => (Fin 2 → Circle)
local notation "V" => (Fin 2 → ℝ)
local notation "P" => HW20NativeCP 2
local notation "E" => EuclideanSpace ℂ (Fin 3)

theorem rawOriginalCP2ExampleActionAndTriangle :
    IsMomentMap (cpBookPhaseAction 2) (hw20OriginalFubiniStudy 2) (cpBookPhaseMoment 2) ∧
    (∀ (g : T) (z : E), z ≠ 0 →
      (cpBookPhaseAction 2).action g (hw20CPProjection 2 z) =
        hw20CPProjection 2 (WithLp.toLp 2 ![z 0,(g 0 : ℂ) * z 1,(g 1 : ℂ) * z 2])) ∧
    (∀ (z : E), z ≠ 0 → ∀ i : Fin 2,
      cpBookMomentCoordinates 2 (hw20CPProjection 2 z) i =
        -(1/2 : ℝ) * Complex.normSq (z i.succ) /
          (Complex.normSq (z 0) + Complex.normSq (z 1) + Complex.normSq (z 2))) ∧
    Set.range (cpBookMomentCoordinates 2) =
      {x : V | x 0 ≤ 0 ∧ x 1 ≤ 0 ∧ -(1/2 : ℝ) ≤ x 0 + x 1} := by
  refine ⟨cpBookPhaseMoment_isMomentMap 2,?_,?_,cp2BookMoment_triangle⟩
  · intro g z hz
    rw [cpBookPhaseAction_on_ray 2 g z hz]
    apply congrArg (hw20CPProjection 2)
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;> rfl
  · intro z hz i
    rw [cpBookMomentCoordinates_formula 2 z hz,bookSquareNorm_eq_coordinate_normSq,Fin.sum_univ_three]

theorem rawOriginalCP2ExampleFaceStabilizers :
    (∀ p : P, (∀ g : T, (cpBookPhaseAction 2).action g p = p) ↔
      p = cpBookAxisRay 2 0 ∨ p = cpBookAxisRay 2 1 ∨ p = cpBookAxisRay 2 2) ∧
    cpBookMomentCoordinates 2 (cpBookAxisRay 2 0) = ![0,0] ∧
    cpBookMomentCoordinates 2 (cpBookAxisRay 2 1) = ![-(1/2 : ℝ),0] ∧
    cpBookMomentCoordinates 2 (cpBookAxisRay 2 2) = ![0,-(1/2 : ℝ)] ∧
    ∀ p : P,
      let x := cpBookMomentCoordinates 2 p
      let S : Set T := {g : T | (cpBookPhaseAction 2).action g p = p}
      (x ∈ interior (Set.range (cpBookMomentCoordinates 2)) → S = {1}) ∧
      (x 0 + x 1 = -(1/2 : ℝ) → x 0 < 0 → x 1 < 0 →
        S = Set.range (fun a : Circle => ![a,a])) ∧
      (x 0 = 0 → -(1/2 : ℝ) < x 1 → x 1 < 0 →
        S = Set.range (fun a : Circle => ![a,1])) ∧
      (x 1 = 0 → -(1/2 : ℝ) < x 0 → x 0 < 0 →
        S = Set.range (fun a : Circle => ![1,a])) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p
    rw [cpBookPhaseAction_fullFixed_iff_axis]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact mem_range_self (0:Fin 3)
      · exact mem_range_self (1:Fin 3)
      · exact mem_range_self (2:Fin 3)
  · rw [cpBookAxisRay_coordinates]
    funext j
    fin_cases j <;> rfl
  · rw [cpBookAxisRay_coordinates]
    funext j
    fin_cases j <;> rfl
  · rw [cpBookAxisRay_coordinates]
    funext j
    fin_cases j <;> rfl
  · intro p
    refine ⟨?_,?_,?_,?_⟩
    · intro h
      ext g
      exact cp2BookActualInterior_fixes_iff_one p h g
    · intro h a b
      have he := (cp2BookOpenEdge_zero_iff _).2 ⟨h,a,b⟩
      change (cpBookPhaseStabilizer 2 p : Set T) = Set.range (fun a : Circle => ![a,a])
      rw [cp2BookEdge_stabilizer_range p 0 he]
      apply congrArg (fun f : Circle → T => Set.range f)
      funext z i
      fin_cases i <;> rfl
    · intro h a b
      have he := (cp2BookOpenEdge_one_iff _).2 ⟨h,a,b⟩
      change (cpBookPhaseStabilizer 2 p : Set T) = Set.range (fun a : Circle => ![a,1])
      rw [cp2BookEdge_stabilizer_range p 1 he]
      apply congrArg (fun f : Circle → T => Set.range f)
      funext z i
      fin_cases i <;> rfl
    · intro h a b
      have he := (cp2BookOpenEdge_two_iff _).2 ⟨h,a,b⟩
      change (cpBookPhaseStabilizer 2 p : Set T) = Set.range (fun a : Circle => ![1,a])
      rw [cp2BookEdge_stabilizer_range p 2 he]
      apply congrArg (fun f : Circle → T => Set.range f)
      funext z i
      fin_cases i <;> rfl

#print axioms rawOriginalCP2ExampleActionAndTriangle
#print axioms rawOriginalCP2ExampleFaceStabilizers
