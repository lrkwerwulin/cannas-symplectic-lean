import CannasHarness.CodexAIGCChapter30CircleFixedCoverSignedClass
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
variable {U : ι → Set B} {V : κ → Set B} {W : ν → Set B}

namespace CechRefinement
variable (r : CechRefinement U V)

abbrev pairSubset (i j : κ) : V i ∩ V j ⊆ U (r.index i) ∩ U (r.index j) :=
  fun _ h => ⟨r.subset i h.1,r.subset j h.2⟩
abbrev quadSubset (i j k l : κ) :
    quad V i j k l ⊆ quad U (r.index i) (r.index j) (r.index k) (r.index l) :=
  fun _ h => ⟨r.triple_subset i j k h.1,r.subset l h.2⟩

def totalOne (a : TotalOne (E := E) U) : TotalOne (E := E) V :=
  ⟨fun i => (a.a (r.index i)).restrict (r.subset i),
   fun i j => (a.f (r.index i) (r.index j)).restrict (r.pairSubset i j)⟩
def totalTwo (a : TotalTwo (E := E) U) : TotalTwo (E := E) V :=
  ⟨fun i => (a.curv (r.index i)).restrict (r.subset i),
   fun i j => (a.mixed (r.index i) (r.index j)).restrict (r.pairSubset i j),
   fun i j k => (a.c (r.index i) (r.index j) (r.index k)).restrict (r.triple_subset i j k)⟩
def totalThree (a : TotalThree (E := E) U) : TotalThree (E := E) V :=
  ⟨fun i => (a.curv (r.index i)).restrict (r.subset i),
   fun i j => (a.mixed (r.index i) (r.index j)).restrict (r.pairSubset i j),
   fun i j k => (a.c (r.index i) (r.index j) (r.index k)).restrict (r.triple_subset i j k),
   fun i j k l => (a.u (r.index i) (r.index j) (r.index k) (r.index l)).restrict (r.quadSubset i j k l)⟩

/-- Commutativity with the actual native total differential, including smoothness proofs. -/
theorem totalD1_comm
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) (a : TotalOne (E := E) U) :
    totalD1 hV (r.totalOne a) = r.totalTwo (totalD1 hU a) := rfl
theorem totalD2_comm
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) (a : TotalTwo (E := E) U) :
    totalD2 hV (r.totalTwo a) = r.totalThree (totalD2 hU a) := rfl

theorem totalTwo_closed {hU : ∀ i, IsOpen (U i)} {hV : ∀ i, IsOpen (V i)}
    {a : TotalTwo (E := E) U} (ha : a.IsClosed hU) : (r.totalTwo a).IsClosed hV := by
  unfold TotalTwo.IsClosed at *
  dsimp only at *
  rw [r.totalD2_comm hU hV a]
  obtain ⟨h1,h2,h3,h4⟩ := ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x
    exact h1 (r.index i) ⟨x,r.subset i x.property⟩
  · intro i j x
    exact h2 (r.index i) (r.index j) ⟨x,r.pairSubset i j x.property⟩
  · intro i j k x
    exact h3 (r.index i) (r.index j) (r.index k) ⟨x,r.triple_subset i j k x.property⟩
  · intro i j k l x
    exact h4 (r.index i) (r.index j) (r.index k) (r.index l)
      ⟨x,r.quadSubset i j k l x.property⟩

theorem totalTwo_rel {hU : ∀ i, IsOpen (U i)} {hV : ∀ i, IsOpen (V i)}
    {a b : TotalTwo (E := E) U} (hab : TotalTwo.Rel hU a b) :
    TotalTwo.Rel hV (r.totalTwo a) (r.totalTwo b) := by
  obtain ⟨w,h1,h2,h3⟩ := hab
  refine ⟨r.totalOne w, ?_⟩
  rw [r.totalD1_comm hU hV w]
  refine ⟨?_, ?_, ?_⟩
  · intro i x
    exact h1 (r.index i) ⟨x,r.subset i x.property⟩
  · intro i j x
    exact h2 (r.index i) (r.index j) ⟨x,r.pairSubset i j x.property⟩
  · intro i j k x
    exact h3 (r.index i) (r.index j) (r.index k) ⟨x,r.triple_subset i j k x.property⟩

/-- The actual induced map on native fixed-cover total cohomology. -/
def totalH2 (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) :
    FixedCoverTotalH2 (E := E) hU → FixedCoverTotalH2 (E := E) hV :=
  Quotient.map (fun a => ⟨r.totalTwo a.val, r.totalTwo_closed a.property⟩)
    (fun _ _ h => r.totalTwo_rel h)

theorem totalH2_id (hU : ∀ i, IsOpen (U i)) (a : FixedCoverTotalH2 (E := E) hU) :
    (CechRefinement.id U).totalH2 hU hU a = a := by
  induction a using Quotient.inductionOn with
  | h a => rfl

theorem totalH2_comp (s : CechRefinement V W)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) (hW : ∀ i, IsOpen (W i))
    (a : FixedCoverTotalH2 (E := E) hU) :
    (r.comp s).totalH2 hU hW a = s.totalH2 hV hW (r.totalH2 hU hV a) := by
  induction a using Quotient.inductionOn with
  | h a => rfl

#print axioms totalD1_comm
#print axioms totalD2_comm
#print axioms totalTwo_closed
#print axioms totalTwo_rel
#print axioms totalH2
#print axioms totalH2_id
#print axioms totalH2_comp
end CechRefinement
end CannasHarness.Smooth.Ch30Chern
