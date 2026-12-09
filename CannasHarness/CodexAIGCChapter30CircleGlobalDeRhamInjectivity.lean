import CannasHarness.CodexAIGCChapter30CircleFixedCoverDeRhamInjectivity
import CannasHarness.CodexAIGCChapter30CircleGlobalDeRhamSurjectivity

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

/-- Equality in the actual directed quotient produces a smooth global primitive,
provided the common point-open refinement carries a subordinate partition. -/
theorem globalCurvatureTotal_eq_implies_exact_difference
    (hp : ∀ O : PointOpenCover B, ∃ p : SmoothPartitionOfUnity B 𝓘(ℝ,E) B (univ : Set B),
      p.IsSubordinate O.opens)
    (a b : Form E B 2) (ha : a.IsSmooth) (hb : b.IsSmooth)
    (hda : a.exteriorDerivative = 0) (hdb : b.exteriorDerivative = 0)
    (he : globalCurvatureTotal a ha hda = globalCurvatureTotal b hb hdb) :
    ∃ η : Form E B 1, η.IsSmooth ∧ η.exteriorDerivative = a - b := by
  let A : PointOpenCover B := ⟨fun _ => univ, fun _ => isOpen_univ, fun _ => mem_univ _⟩
  let qa : FixedCoverTotalH2 (E := E) A.isOpen_opens :=
    Quotient.mk _ (curvatureTotal A.isOpen_opens a ha hda)
  let qb : FixedCoverTotalH2 (E := E) A.isOpen_opens :=
    Quotient.mk _ (curvatureTotal A.isOpen_opens b hb hdb)
  have hr : GlobalTotalH2Related (⟨A,qa⟩ : GlobalTotalH2Representative (E := E) (B := B)) ⟨A,qb⟩ :=
    (globalTotalH2_mk_eq_iff _ _).mp he
  obtain ⟨O,ra,rb,h⟩ := hr
  obtain ⟨p,hpO⟩ := hp O
  apply fixedCoverCurvature_eq_implies_exact_difference O.isOpen_opens
    (fun x => ⟨x,O.mem_opens x⟩) p hpO a b ha hb hda hdb
  exact h

private abbrev actualH2Cycles (E B : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [ChartedSpace E B] :=
  deRhamCocycles E B (univ : Set B) 2

private abbrev actualH2Boundaries (E B : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [ChartedSpace E B] : Submodule ℝ (actualH2Cycles E B) :=
  (deRhamBoundaries E B (univ : Set B) 2).comap (actualH2Cycles E B).subtype

/-- Injectivity into the true global total quotient, with the partition
condition made explicit for every actual point-open cover. -/
theorem deRhamH2ToGlobalTotal_injective_of_partitions
    (hp : ∀ O : PointOpenCover B, ∃ p : SmoothPartitionOfUnity B 𝓘(ℝ,E) B (univ : Set B),
      p.IsSubordinate O.opens) :
    Function.Injective (deRhamH2ToGlobalTotal (E := E) (B := B)) := by
  intro x y
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      intro he
      have ha := (mem_globalDeRhamCocycles_iff a.val).mp a.property
      have hb := (mem_globalDeRhamCocycles_iff b.val).mp b.property
      have he' : globalCurvatureTotal a.val ha.1 ha.2 = globalCurvatureTotal b.val hb.1 hb.2 := he
      have hη := globalCurvatureTotal_eq_implies_exact_difference hp
        a.val b.val ha.1 hb.1 ha.2 hb.2 he'
      have hd := (mem_globalDeRhamBoundaries_iff (a.val-b.val)).mpr
        (by obtain ⟨η,hη,hdη⟩ := hη; exact ⟨η,hη,hdη.symm⟩)
      apply Quotient.sound
      change (actualH2Boundaries E B).quotientRel a b
      rw [Submodule.quotientRel, QuotientAddGroup.leftRel_apply]
      change -a.val + b.val ∈ deRhamBoundaries E B (univ : Set B) 2
      have hneg := (deRhamBoundaries E B (univ : Set B) 2).neg_mem hd
      convert hneg using 1
      abel

/-- Native de Rham injectivity for Hausdorff σ-compact manifolds over a
finite-dimensional real model space. -/
theorem deRhamH2ToGlobalTotal_injective
    [FiniteDimensional ℝ E] [T2Space B] [SigmaCompactSpace B] :
    Function.Injective (deRhamH2ToGlobalTotal (E := E) (B := B)) :=
  deRhamH2ToGlobalTotal_injective_of_partitions
    (PointOpenCover.exists_subordinateSmoothPartition (E := E))

#print axioms globalCurvatureTotal_eq_implies_exact_difference
#print axioms deRhamH2ToGlobalTotal_injective_of_partitions
#print axioms deRhamH2ToGlobalTotal_injective
end CannasHarness.Smooth.Ch30Chern
