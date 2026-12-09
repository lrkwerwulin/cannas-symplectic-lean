import CannasHarness.CodexAIGCChapter30CircleOrdinaryDeRhamPrerequisites

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]

private abbrev cyclesH2 (E B : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [ChartedSpace E B] :=
  deRhamCocycles E B (univ : Set B) 2

private abbrev boundariesH2 (E B : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [ChartedSpace E B] : Submodule ℝ (cyclesH2 E B) :=
  (deRhamBoundaries E B (univ : Set B) 2).comap (cyclesH2 E B).subtype

private def cycleToTotal (a : cyclesH2 E B) : GlobalTotalH2 (E := E) (B := B) :=
  let ha := (mem_globalDeRhamCocycles_iff a.val).mp a.property
  globalCurvatureTotal a.val ha.1 ha.2

private theorem cycleToTotal_relation (a b : cyclesH2 E B)
    (hab : (boundariesH2 E B).quotientRel a b) :
    cycleToTotal a = cycleToTotal b := by
  rw [Submodule.quotientRel, QuotientAddGroup.leftRel_apply] at hab
  have hm : -(a.val) + b.val ∈ deRhamBoundaries E B (univ : Set B) 2 := hab
  have hneg := (deRhamBoundaries E B (univ : Set B) 2).neg_mem hm
  have hd : a.val - b.val ∈ deRhamBoundaries E B (univ : Set B) 2 := by
    convert hneg using 1
    abel
  obtain ⟨η,hη,h⟩ := (mem_globalDeRhamBoundaries_iff (a.val-b.val)).mp hd
  unfold cycleToTotal
  exact globalCurvatureTotal_eq_of_exact_difference a.val b.val
    ((mem_globalDeRhamCocycles_iff a.val).mp a.property).1
    ((mem_globalDeRhamCocycles_iff b.val).mp b.property).1
    ((mem_globalDeRhamCocycles_iff a.val).mp a.property).2
    ((mem_globalDeRhamCocycles_iff b.val).mp b.property).2 η hη h

/-- The actual augmentation of the ordinary global de Rham quotient. -/
def deRhamH2ToGlobalTotal (q : DeRhamCohomology E B (univ : Set B) 2) :
    GlobalTotalH2 (E := E) (B := B) := by
  let S : Setoid (cyclesH2 E B) := (boundariesH2 E B).quotientRel
  have q' : Quotient S := q
  let f : cyclesH2 E B → GlobalTotalH2 (E := E) (B := B) := cycleToTotal (E := E) (B := B)
  have hf : ∀ a b : cyclesH2 E B, S.r a b → f a = f b :=
    cycleToTotal_relation (E := E) (B := B)
  exact @Quotient.liftOn (cyclesH2 E B) (GlobalTotalH2 (E := E) (B := B)) S q' f hf

#print axioms deRhamH2ToGlobalTotal
end CannasHarness.Smooth.Ch30Chern

