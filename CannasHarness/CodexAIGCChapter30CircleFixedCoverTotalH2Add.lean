import CannasHarness.CodexAIGCChapter30CircleFixedCoverTotalH2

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

def TotalTwo.add (a b : TotalTwo (E := E) U) : TotalTwo (E := E) U :=
  ⟨fun i => (a.curv i).add (b.curv i),
    fun i j => (a.mixed i j).add (b.mixed i j),
    fun i j l => (a.c i j l).add (b.c i j l)⟩

theorem totalD2_add_curv (hU : ∀ i, IsOpen (U i)) (a b : TotalTwo (E := E) U)
    (i : ι) (x : U i) :
    ((totalD2 hU (a.add b)).curv i).form x =
      ((totalD2 hU a).curv i).form x + ((totalD2 hU b).curv i).form x :=
  exteriorDerivative_add_at (a.curv i).form (b.curv i).form (x : B)
    ((a.curv i).differentiableAt (hU i) x) ((b.curv i).differentiableAt (hU i) x)

theorem totalD2_add_mixed (hU : ∀ i, IsOpen (U i)) (a b : TotalTwo (E := E) U)
    (i j : ι) (x : ↥(U i ∩ U j)) :
    ((totalD2 hU (a.add b)).mixed i j).form x =
      ((totalD2 hU a).mixed i j).form x + ((totalD2 hU b).mixed i j).form x := by
  dsimp [totalD2, TotalTwo.add, delta0, OverlapForm.add, OverlapForm.sub,
    OverlapForm.restrict, OverlapForm.d]
  rw [exteriorDerivative_add_at (a.mixed i j).form (b.mixed i j).form (x : B)
    ((a.mixed i j).differentiableAt ((hU i).inter (hU j)) x)
    ((b.mixed i j).differentiableAt ((hU i).inter (hU j)) x)]
  abel

theorem totalD2_add_c (hU : ∀ i, IsOpen (U i)) (a b : TotalTwo (E := E) U)
    (i j l : ι) (x : triple U i j l) :
    ((totalD2 hU (a.add b)).c i j l).form x =
      ((totalD2 hU a).c i j l).form x + ((totalD2 hU b).c i j l).form x := by
  dsimp [totalD2, TotalTwo.add, delta1, OverlapForm.add, OverlapForm.sub,
    OverlapForm.restrict, OverlapForm.d]
  have ho := ((hU i).inter (hU j)).inter (hU l)
  rw [exteriorDerivative_add_at (a.c i j l).form (b.c i j l).form (x : B)
    ((a.c i j l).differentiableAt ho x) ((b.c i j l).differentiableAt ho x)]
  abel

theorem totalD2_add_u (hU : ∀ i, IsOpen (U i)) (a b : TotalTwo (E := E) U)
    (i j k l : ι) (x : quad U i j k l) :
    ((totalD2 hU (a.add b)).u i j k l).form x =
      ((totalD2 hU a).u i j k l).form x + ((totalD2 hU b).u i j k l).form x := by
  dsimp [totalD2, TotalTwo.add, delta2, OverlapForm.add, OverlapForm.sub, OverlapForm.restrict]
  abel

theorem TotalTwo.IsClosed.add {hU : ∀ i, IsOpen (U i)} {a b : TotalTwo (E := E) U}
    (ha : a.IsClosed hU) (hb : b.IsClosed hU) : (a.add b).IsClosed hU := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x
    rw [totalD2_add_curv, ha.1, hb.1, zero_add]
  · intro i j x
    rw [totalD2_add_mixed, ha.2.1, hb.2.1, zero_add]
  · intro i j l x
    rw [totalD2_add_c, ha.2.2.1, hb.2.2.1, zero_add]
  · intro i j k l x
    rw [totalD2_add_u, ha.2.2.2, hb.2.2.2, zero_add]

theorem TotalTwo.Rel.add {hU : ∀ i, IsOpen (U i)} {a b c d : TotalTwo (E := E) U}
    (hab : a.Rel hU b) (hcd : c.Rel hU d) : (a.add c).Rel hU (b.add d) := by
  obtain ⟨w,hw₁,hw₂,hw₃⟩ := hab
  obtain ⟨v,hv₁,hv₂,hv₃⟩ := hcd
  refine ⟨w.add v, ?_, ?_, ?_⟩
  · intro i x
    rw [totalD1_add_curv, ← hw₁ i x, ← hv₁ i x]
    dsimp [TotalTwo.difference, TotalTwo.add, OverlapForm.sub, OverlapForm.add]
    abel
  · intro i j x
    rw [totalD1_add_mixed, ← hw₂ i j x, ← hv₂ i j x]
    dsimp [TotalTwo.difference, TotalTwo.add, OverlapForm.sub, OverlapForm.add]
    abel
  · intro i j l x
    rw [totalD1_add_c, ← hw₃ i j l x, ← hv₃ i j l x]
    dsimp [TotalTwo.difference, TotalTwo.add, OverlapForm.sub, OverlapForm.add]
    abel

theorem TotalTwo.OverlapEq.rel (hU : ∀ i, IsOpen (U i))
    {a b : TotalTwo (E := E) U} (h : a.OverlapEq b) : a.Rel hU b := by
  refine ⟨TotalOne.zero, ?_, ?_, ?_⟩
  · intro i x
    rw [← (totalD1_zero_self hU a).1 i x]
    change (a.curv i).form x - (b.curv i).form x = (a.curv i).form x - (a.curv i).form x
    rw [← h.1 i x]
  · intro i j x
    rw [← (totalD1_zero_self hU a).2.1 i j x]
    change (a.mixed i j).form x - (b.mixed i j).form x = (a.mixed i j).form x - (a.mixed i j).form x
    rw [← h.2.1 i j x]
  · intro i j l x
    rw [← (totalD1_zero_self hU a).2.2 i j l x]
    change (a.c i j l).form x - (b.c i j l).form x = (a.c i j l).form x - (a.c i j l).form x
    rw [← h.2.2 i j l x]

/-- Addition on actual fixed-cover total cohomology by adding cocycles. -/
def fixedCoverTotalH2Add (hU : ∀ i, IsOpen (U i)) :
    FixedCoverTotalH2 (E := E) hU → FixedCoverTotalH2 (E := E) hU →
      FixedCoverTotalH2 (E := E) hU :=
  Quotient.map₂ (fun a b => ⟨a.val.add b.val, a.property.add b.property⟩)
    (fun _ _ ha _ _ hb => TotalTwo.Rel.add ha hb)

theorem fixedCoverTotalH2Add_comm (hU : ∀ i, IsOpen (U i))
    (q r : FixedCoverTotalH2 (E := E) hU) :
    fixedCoverTotalH2Add hU q r = fixedCoverTotalH2Add hU r q := by
  induction q using Quotient.inductionOn with
  | h a =>
    induction r using Quotient.inductionOn with
    | h b =>
      apply Quotient.sound
      exact TotalTwo.OverlapEq.rel hU
        ⟨fun i x => add_comm ((a.val.curv i).form x) _,
         fun i j x => add_comm ((a.val.mixed i j).form x) _,
         fun i j l x => add_comm ((a.val.c i j l).form x) _⟩

theorem fixedCoverTotalH2Add_assoc (hU : ∀ i, IsOpen (U i))
    (q r s : FixedCoverTotalH2 (E := E) hU) :
    fixedCoverTotalH2Add hU (fixedCoverTotalH2Add hU q r) s =
      fixedCoverTotalH2Add hU q (fixedCoverTotalH2Add hU r s) := by
  induction q using Quotient.inductionOn with
  | h a =>
    induction r using Quotient.inductionOn with
    | h b =>
      induction s using Quotient.inductionOn with
      | h c =>
        apply Quotient.sound
        exact TotalTwo.OverlapEq.rel hU
          ⟨fun i x => add_assoc ((a.val.curv i).form x) _ _,
           fun i j x => add_assoc ((a.val.mixed i j).form x) _ _,
           fun i j l x => add_assoc ((a.val.c i j l).form x) _ _⟩

/-- The native zero class represented by the total boundary of the zero cochain. -/
def fixedCoverTotalH2Zero (hU : ∀ i, IsOpen (U i)) : FixedCoverTotalH2 (E := E) hU :=
  Quotient.mk _ ⟨totalD1 hU TotalOne.zero, totalD2_totalD1_zero hU TotalOne.zero⟩

theorem fixedCoverTotalH2Add_zero (hU : ∀ i, IsOpen (U i))
    (q : FixedCoverTotalH2 (E := E) hU) :
    fixedCoverTotalH2Add hU q (fixedCoverTotalH2Zero hU) = q := by
  induction q using Quotient.inductionOn with
  | h a =>
    apply Quotient.sound
    apply TotalTwo.OverlapEq.rel hU
    have hz := totalD1_zero_self hU a.val
    refine ⟨?_, ?_, ?_⟩
    · intro i x
      change (a.val.curv i).form x + ((totalD1 hU TotalOne.zero).curv i).form x = _
      rw [← hz.1 i x]
      simp [TotalTwo.difference, OverlapForm.sub]
    · intro i j x
      change (a.val.mixed i j).form x + ((totalD1 hU TotalOne.zero).mixed i j).form x = _
      rw [← hz.2.1 i j x]
      simp [TotalTwo.difference, OverlapForm.sub]
    · intro i j l x
      change (a.val.c i j l).form x + ((totalD1 hU TotalOne.zero).c i j l).form x = _
      rw [← hz.2.2 i j l x]
      simp [TotalTwo.difference, OverlapForm.sub]

theorem fixedCoverTotalH2Zero_add (hU : ∀ i, IsOpen (U i))
    (q : FixedCoverTotalH2 (E := E) hU) :
    fixedCoverTotalH2Add hU (fixedCoverTotalH2Zero hU) q = q :=
  (fixedCoverTotalH2Add_comm hU _ _).trans (fixedCoverTotalH2Add_zero hU q)

#print axioms TotalTwo.IsClosed.add
#print axioms TotalTwo.Rel.add
#print axioms fixedCoverTotalH2Add
#print axioms fixedCoverTotalH2Add_comm
#print axioms fixedCoverTotalH2Add_assoc
#print axioms fixedCoverTotalH2Add_zero
#print axioms fixedCoverTotalH2Zero_add
end CannasHarness.Smooth.Ch30Chern
