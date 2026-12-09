import CannasHarness.CodexAIGCChapter30CircleTotalDifferentials
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
variable {U : ι → Set B}

namespace OverlapForm
variable {S : Set B} {k : ℕ}

def zero : OverlapForm (E := E) S k :=
  ⟨0, fun p => by
    have he : Form.inChart (0 : Form E B k) p = 0 := by
      funext y
      apply ContinuousAlternatingMap.ext
      intro v
      rfl
    rw [he]
    exact contDiffOn_const⟩

omit [IsManifold 𝓘(ℝ,E) ∞ B] in
private theorem d_zero_at (x : B) :
    (0 : Form E B k).exteriorDerivative x = 0 := by
  have he : Form.inChart (0 : Form E B k) x = 0 := by
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  have h : ChartDifferentiableAt (0 : Form E B k) x := by
    unfold ChartDifferentiableAt
    rw [he]
    exact differentiableAt_const _
  have hsum := exteriorDerivative_add_at (0 : Form E B k) 0 x h h
  rw [zero_add] at hsum
  exact (add_left_cancel (hsum.symm.trans (add_zero _).symm))

end OverlapForm

def TotalOne.zero : TotalOne (E := E) U :=
  ⟨fun _ => OverlapForm.zero, fun _ _ => OverlapForm.zero⟩

def TotalOne.add (a b : TotalOne (E := E) U) : TotalOne (E := E) U :=
  ⟨fun i => (a.a i).add (b.a i), fun i j => (a.f i j).add (b.f i j)⟩

def TotalOne.sub (a b : TotalOne (E := E) U) : TotalOne (E := E) U :=
  ⟨fun i => (a.a i).sub (b.a i), fun i j => (a.f i j).sub (b.f i j)⟩

def TotalTwo.difference (a b : TotalTwo (E := E) U) : TotalTwo (E := E) U :=
  ⟨fun i => (a.curv i).sub (b.curv i), fun i j => (a.mixed i j).sub (b.mixed i j),
    fun i j k => (a.c i j k).sub (b.c i j k)⟩

def TotalTwo.IsClosed (hU : ∀ i, IsOpen (U i)) (z : TotalTwo (E := E) U) : Prop :=
  let q := totalD2 hU z
  (∀ i (x : U i), (q.curv i).form x = 0) ∧
  (∀ i j (x : ↥(U i ∩ U j)), (q.mixed i j).form x = 0) ∧
  (∀ i j l (x : triple U i j l), (q.c i j l).form x = 0) ∧
  (∀ i j k l (x : quad U i j k l), (q.u i j k l).form x = 0)

def TotalTwo.OverlapEq (a b : TotalTwo (E := E) U) : Prop :=
  (∀ i (x : U i), (a.curv i).form x = (b.curv i).form x) ∧
  (∀ i j (x : ↥(U i ∩ U j)), (a.mixed i j).form x = (b.mixed i j).form x) ∧
  (∀ i j k (x : triple U i j k), (a.c i j k).form x = (b.c i j k).form x)

theorem totalD1_add_curv (hU : ∀ i, IsOpen (U i)) (a b : TotalOne (E := E) U)
    (i : ι) (x : U i) :
    ((totalD1 hU (a.add b)).curv i).form x =
      ((totalD1 hU a).curv i).form x + ((totalD1 hU b).curv i).form x :=
  exteriorDerivative_add_at (a.a i).form (b.a i).form (x : B)
    ((a.a i).differentiableAt (hU i) x) ((b.a i).differentiableAt (hU i) x)

theorem totalD1_add_mixed (hU : ∀ i, IsOpen (U i)) (a b : TotalOne (E := E) U)
    (i j : ι) (x : ↥(U i ∩ U j)) :
    ((totalD1 hU (a.add b)).mixed i j).form x =
      ((totalD1 hU a).mixed i j).form x + ((totalD1 hU b).mixed i j).form x := by
  dsimp [totalD1, TotalOne.add, delta0, OverlapForm.add, OverlapForm.sub,
    OverlapForm.restrict, OverlapForm.d]
  rw [exteriorDerivative_add_at (a.f i j).form (b.f i j).form (x : B)
    ((a.f i j).differentiableAt ((hU i).inter (hU j)) x)
    ((b.f i j).differentiableAt ((hU i).inter (hU j)) x)]
  abel

theorem totalD1_add_c (hU : ∀ i, IsOpen (U i)) (a b : TotalOne (E := E) U)
    (i j k : ι) (x : triple U i j k) :
    ((totalD1 hU (a.add b)).c i j k).form x =
      ((totalD1 hU a).c i j k).form x + ((totalD1 hU b).c i j k).form x := by
  dsimp [totalD1, TotalOne.add, delta1, OverlapForm.add, OverlapForm.sub, OverlapForm.restrict]
  abel

theorem totalD1_sub_curv (hU : ∀ i, IsOpen (U i)) (a b : TotalOne (E := E) U)
    (i : ι) (x : U i) :
    ((totalD1 hU (a.sub b)).curv i).form x =
      ((totalD1 hU a).curv i).form x - ((totalD1 hU b).curv i).form x :=
  exteriorDerivative_sub_at (a.a i).form (b.a i).form (x : B)
    ((a.a i).differentiableAt (hU i) x) ((b.a i).differentiableAt (hU i) x)

theorem totalD1_sub_mixed (hU : ∀ i, IsOpen (U i)) (a b : TotalOne (E := E) U)
    (i j : ι) (x : ↥(U i ∩ U j)) :
    ((totalD1 hU (a.sub b)).mixed i j).form x =
      ((totalD1 hU a).mixed i j).form x - ((totalD1 hU b).mixed i j).form x := by
  dsimp [totalD1, TotalOne.sub, delta0, OverlapForm.sub, OverlapForm.restrict, OverlapForm.d]
  rw [exteriorDerivative_sub_at (a.f i j).form (b.f i j).form (x : B)
    ((a.f i j).differentiableAt ((hU i).inter (hU j)) x)
    ((b.f i j).differentiableAt ((hU i).inter (hU j)) x)]
  abel

theorem totalD1_sub_c (hU : ∀ i, IsOpen (U i)) (a b : TotalOne (E := E) U)
    (i j k : ι) (x : triple U i j k) :
    ((totalD1 hU (a.sub b)).c i j k).form x =
      ((totalD1 hU a).c i j k).form x - ((totalD1 hU b).c i j k).form x := by
  dsimp [totalD1, TotalOne.sub, delta1, OverlapForm.add, OverlapForm.sub, OverlapForm.restrict]
  abel

theorem totalD1_zero_self (hU : ∀ i, IsOpen (U i)) (t : TotalTwo (E := E) U) :
    (t.difference t).OverlapEq (totalD1 hU TotalOne.zero) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i x
    change (t.curv i).form x - (t.curv i).form x = (0 : Form E B 1).exteriorDerivative x
    rw [OverlapForm.d_zero_at, sub_self]
  · intro i j x
    change (t.mixed i j).form x - (t.mixed i j).form x =
      (0 : Form E B 1) x - 0 - (0 : Form E B 0).exteriorDerivative x
    rw [OverlapForm.d_zero_at, sub_self]
    simp
  · intro i j k x
    change (t.c i j k).form x - (t.c i j k).form x =
      (0 : Form E B 0) x - 0 + 0
    simp

def TotalTwo.Rel (hU : ∀ i, IsOpen (U i)) (a b : TotalTwo (E := E) U) : Prop :=
  ∃ w : TotalOne (E := E) U, (a.difference b).OverlapEq (totalD1 hU w)

/-- Genuine fixed-cover degree-two cohomology relation on actual closed total cochains. -/
def totalTwoSetoid (hU : ∀ i, IsOpen (U i)) :
    Setoid {z : TotalTwo (E := E) U // z.IsClosed hU} where
  r a b := TotalTwo.Rel hU a.val b.val
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact ⟨TotalOne.zero,totalD1_zero_self hU a.val⟩
    · rintro a b ⟨w, hw₁, hw₂, hw₃⟩
      refine ⟨TotalOne.zero.sub w, ?_, ?_, ?_⟩
      · intro i x
        have hz := (totalD1_zero_self hU a.val).1 i x
        have he := hw₁ i x
        change (a.val.curv i).form x - (a.val.curv i).form x = _ at hz
        change (a.val.curv i).form x - (b.val.curv i).form x = _ at he
        change (b.val.curv i).form x - (a.val.curv i).form x = _
        rw [totalD1_sub_curv hU _ _ i x, ← hz, ← he]
        abel
      · intro i j x
        have hz := (totalD1_zero_self hU a.val).2.1 i j x
        have he := hw₂ i j x
        change (a.val.mixed i j).form x - (a.val.mixed i j).form x = _ at hz
        change (a.val.mixed i j).form x - (b.val.mixed i j).form x = _ at he
        change (b.val.mixed i j).form x - (a.val.mixed i j).form x = _
        rw [totalD1_sub_mixed hU _ _ i j x, ← hz, ← he]
        abel
      · intro i j k x
        have hz := (totalD1_zero_self hU a.val).2.2 i j k x
        have he := hw₃ i j k x
        change (a.val.c i j k).form x - (a.val.c i j k).form x = _ at hz
        change (a.val.c i j k).form x - (b.val.c i j k).form x = _ at he
        change (b.val.c i j k).form x - (a.val.c i j k).form x = _
        rw [totalD1_sub_c hU _ _ i j k x, ← hz, ← he]
        abel
    · rintro a b c ⟨w, hw₁, hw₂, hw₃⟩ ⟨v,hv₁,hv₂,hv₃⟩
      refine ⟨w.add v, ?_, ?_, ?_⟩
      · intro i x
        have he := hw₁ i x
        have hf := hv₁ i x
        change (a.val.curv i).form x - (b.val.curv i).form x = _ at he
        change (b.val.curv i).form x - (c.val.curv i).form x = _ at hf
        change (a.val.curv i).form x - (c.val.curv i).form x = _
        rw [totalD1_add_curv hU _ _ i x, ← he, ← hf]
        abel
      · intro i j x
        have he := hw₂ i j x
        have hf := hv₂ i j x
        change (a.val.mixed i j).form x - (b.val.mixed i j).form x = _ at he
        change (b.val.mixed i j).form x - (c.val.mixed i j).form x = _ at hf
        change (a.val.mixed i j).form x - (c.val.mixed i j).form x = _
        rw [totalD1_add_mixed hU _ _ i j x, ← he, ← hf]
        abel
      · intro i j k x
        have he := hw₃ i j k x
        have hf := hv₃ i j k x
        change (a.val.c i j k).form x - (b.val.c i j k).form x = _ at he
        change (b.val.c i j k).form x - (c.val.c i j k).form x = _ at hf
        change (a.val.c i j k).form x - (c.val.c i j k).form x = _
        rw [totalD1_add_c hU _ _ i j k x, ← he, ← hf]
        abel

abbrev FixedCoverTotalH2 (hU : ∀ i, IsOpen (U i)) :=
  Quotient (totalTwoSetoid (E := E) hU)

#print axioms totalTwoSetoid
end CannasHarness.Smooth.Ch30Chern
