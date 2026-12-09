import CannasHarness.CodexAIGCChapter30CircleFixedCoverTotalH2Add


set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
  {U : ι → Set B}

theorem totalD2_sub_curv (hU : ∀ i, IsOpen (U i)) (a b : TotalTwo (E := E) U)
    (i : ι) (x : U i) :
    ((totalD2 hU (a.difference b)).curv i).form x =
      ((totalD2 hU a).curv i).form x - ((totalD2 hU b).curv i).form x :=
  exteriorDerivative_sub_at (a.curv i).form (b.curv i).form (x : B)
    ((a.curv i).differentiableAt (hU i) x) ((b.curv i).differentiableAt (hU i) x)

theorem totalD2_sub_mixed (hU : ∀ i, IsOpen (U i)) (a b : TotalTwo (E := E) U)
    (i j : ι) (x : ↥(U i ∩ U j)) :
    ((totalD2 hU (a.difference b)).mixed i j).form x =
      ((totalD2 hU a).mixed i j).form x - ((totalD2 hU b).mixed i j).form x := by
  dsimp [totalD2, TotalTwo.difference, delta0, OverlapForm.add, OverlapForm.sub,
    OverlapForm.restrict, OverlapForm.d]
  rw [exteriorDerivative_sub_at (a.mixed i j).form (b.mixed i j).form (x : B)
    ((a.mixed i j).differentiableAt ((hU i).inter (hU j)) x)
    ((b.mixed i j).differentiableAt ((hU i).inter (hU j)) x)]
  abel

theorem totalD2_sub_c (hU : ∀ i, IsOpen (U i)) (a b : TotalTwo (E := E) U)
    (i j l : ι) (x : triple U i j l) :
    ((totalD2 hU (a.difference b)).c i j l).form x =
      ((totalD2 hU a).c i j l).form x - ((totalD2 hU b).c i j l).form x := by
  dsimp [totalD2, TotalTwo.difference, delta1, OverlapForm.add, OverlapForm.sub,
    OverlapForm.restrict, OverlapForm.d]
  have ho := ((hU i).inter (hU j)).inter (hU l)
  rw [exteriorDerivative_sub_at (a.c i j l).form (b.c i j l).form (x : B)
    ((a.c i j l).differentiableAt ho x) ((b.c i j l).differentiableAt ho x)]
  abel

theorem totalD2_sub_u (hU : ∀ i, IsOpen (U i)) (a b : TotalTwo (E := E) U)
    (i j k l : ι) (x : quad U i j k l) :
    ((totalD2 hU (a.difference b)).u i j k l).form x =
      ((totalD2 hU a).u i j k l).form x - ((totalD2 hU b).u i j k l).form x := by
  dsimp [totalD2, TotalTwo.difference, delta2, OverlapForm.add, OverlapForm.sub, OverlapForm.restrict]
  abel

theorem TotalTwo.IsClosed.difference {hU : ∀ i, IsOpen (U i)} {a b : TotalTwo (E := E) U}
    (ha : a.IsClosed hU) (hb : b.IsClosed hU) : (a.difference b).IsClosed hU := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x
    rw [totalD2_sub_curv, ha.1, hb.1, sub_zero]
  · intro i j x
    rw [totalD2_sub_mixed, ha.2.1, hb.2.1, sub_zero]
  · intro i j l x
    rw [totalD2_sub_c, ha.2.2.1, hb.2.2.1, sub_zero]
  · intro i j k l x
    rw [totalD2_sub_u, ha.2.2.2, hb.2.2.2, sub_zero]

/-- Negation of a total cocycle is computed by subtracting from the native zero cocycle. -/
def TotalTwo.nativeNeg (hU : ∀ i, IsOpen (U i))
    (a : TotalTwo (E := E) U) : TotalTwo (E := E) U :=
  (totalD1 hU TotalOne.zero).difference a

theorem TotalTwo.Rel.nativeNeg {hU : ∀ i, IsOpen (U i)} {a b : TotalTwo (E := E) U}
    (hab : a.Rel hU b) : (a.nativeNeg hU).Rel hU (b.nativeNeg hU) := by
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := hab
  let z : TotalTwo (E := E) U := totalD1 hU TotalOne.zero
  have hz := totalD1_zero_self hU z
  refine ⟨TotalOne.zero.sub w, ?_, ?_, ?_⟩
  · intro i x
    rw [totalD1_sub_curv, ← hz.1 i x, ← hw₁ i x]
    dsimp [TotalTwo.nativeNeg, TotalTwo.difference, OverlapForm.sub]
    abel
  · intro i j x
    rw [totalD1_sub_mixed, ← hz.2.1 i j x, ← hw₂ i j x]
    dsimp [TotalTwo.nativeNeg, TotalTwo.difference, OverlapForm.sub]
    abel
  · intro i j l x
    rw [totalD1_sub_c, ← hz.2.2 i j l x, ← hw₃ i j l x]
    dsimp [TotalTwo.nativeNeg, TotalTwo.difference, OverlapForm.sub]
    abel

/-- Actual degree-two cohomology negation, descended using a native total boundary. -/
def fixedCoverTotalH2Neg (hU : ∀ i, IsOpen (U i)) :
    FixedCoverTotalH2 (E := E) hU → FixedCoverTotalH2 (E := E) hU :=
  Quotient.map (fun a => ⟨a.val.nativeNeg hU,
    TotalTwo.IsClosed.difference (totalD2_totalD1_zero hU TotalOne.zero) a.property⟩)
    (fun _ _ hs => TotalTwo.Rel.nativeNeg hs)

theorem fixedCoverTotalH2Add_neg (hU : ∀ i, IsOpen (U i))
    (q : FixedCoverTotalH2 (E := E) hU) :
    fixedCoverTotalH2Add hU q (fixedCoverTotalH2Neg hU q) = fixedCoverTotalH2Zero hU := by
  induction q using Quotient.inductionOn with
  | h a =>
    apply Quotient.sound
    apply TotalTwo.OverlapEq.rel hU
    refine ⟨?_, ?_, ?_⟩
    · intro i x
      change (a.val.curv i).form x + (((totalD1 hU TotalOne.zero).curv i).form x -
        (a.val.curv i).form x) = _
      abel
    · intro i j x
      change (a.val.mixed i j).form x + (((totalD1 hU TotalOne.zero).mixed i j).form x -
        (a.val.mixed i j).form x) = _
      abel
    · intro i j l x
      change (a.val.c i j l).form x + (((totalD1 hU TotalOne.zero).c i j l).form x -
        (a.val.c i j l).form x) = _
      abel

theorem fixedCoverTotalH2Neg_add (hU : ∀ i, IsOpen (U i))
    (q : FixedCoverTotalH2 (E := E) hU) :
    fixedCoverTotalH2Add hU (fixedCoverTotalH2Neg hU q) q = fixedCoverTotalH2Zero hU :=
  (fixedCoverTotalH2Add_comm hU _ _).trans (fixedCoverTotalH2Add_neg hU q)

#print axioms TotalTwo.IsClosed.difference
#print axioms TotalTwo.Rel.nativeNeg
#print axioms fixedCoverTotalH2Neg
#print axioms fixedCoverTotalH2Add_neg
#print axioms fixedCoverTotalH2Neg_add
end CannasHarness.Smooth.Ch30Chern
