import CannasHarness.CodexAIGCChapter30CircleGlobalTotalH2
import CannasHarness.CodexAIGCChapter30CircleFixedCoverTotalH2Group
import CannasHarness.CodexAIGCChapter30GlobalCechAdd

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]

/-- A genuine restriction using the identity index on a pointwise subcover. -/
def restrictPointTotalH2 (A W : PointOpenCover B) (ha : ∀ x, W.opens x ⊆ A.opens x) :
    FixedCoverTotalH2 (E := E) A.isOpen_opens →+ FixedCoverTotalH2 (E := E) W.isOpen_opens :=
  (PointOpenCover.refOfSubset ha).totalH2AddHom A.isOpen_opens W.isOpen_opens

theorem restrictPointTotalH2_comp (A W Z : PointOpenCover B)
    (ha : ∀ x, W.opens x ⊆ A.opens x) (hw : ∀ x, Z.opens x ⊆ W.opens x)
    (q : FixedCoverTotalH2 (E := E) A.isOpen_opens) :
    restrictPointTotalH2 W Z hw (restrictPointTotalH2 A W ha q) =
      restrictPointTotalH2 A Z (fun x => (hw x).trans (ha x)) q := by
  let r := PointOpenCover.refOfSubset ha
  let s := PointOpenCover.refOfSubset hw
  refine (r.totalH2_comp s A.isOpen_opens W.isOpen_opens Z.isOpen_opens q).symm.trans ?_
  exact (r.comp s).totalH2_index_independence
    (PointOpenCover.refOfSubset (fun x => (hw x).trans (ha x))) A.isOpen_opens Z.isOpen_opens q

theorem globalTotalH2OfCover_restrictPoint (A W : PointOpenCover B)
    (ha : ∀ x, W.opens x ⊆ A.opens x) (q : FixedCoverTotalH2 (E := E) A.isOpen_opens) :
    globalTotalH2OfCover W (restrictPointTotalH2 A W ha q) = globalTotalH2OfCover A q :=
  globalTotalH2OfCover_refine (PointOpenCover.refOfSubset ha) q

theorem GlobalTotalH2Related.aligned {a b : GlobalTotalH2Representative (E := E) (B := B)}
    (h : GlobalTotalH2Related a b) :
    ∃ W : PointOpenCover B, ∃ (ha : ∀ x, W.opens x ⊆ a.1.opens x)
      (hb : ∀ x, W.opens x ⊆ b.1.opens x),
      restrictPointTotalH2 a.1 W ha a.2 = restrictPointTotalH2 b.1 W hb b.2 := by
  obtain ⟨T,r,s,he⟩ := h
  let P := a.1.inter b.1
  let W := T.inter P
  let k := T.left P
  have ha : ∀ x, W.opens x ⊆ a.1.opens x := fun _ _ hx => hx.2.1
  have hb : ∀ x, W.opens x ⊆ b.1.opens x := fun _ _ hx => hx.2.2
  refine ⟨W,ha,hb,?_⟩
  calc
    restrictPointTotalH2 a.1 W ha a.2 = (r.comp k).totalH2 a.1.isOpen_opens W.isOpen_opens a.2 :=
      (r.comp k).totalH2_index_independence (PointOpenCover.refOfSubset ha)
        a.1.isOpen_opens W.isOpen_opens a.2
    _ = k.totalH2 T.isOpen_opens W.isOpen_opens (r.totalH2 a.1.isOpen_opens T.isOpen_opens a.2) :=
      r.totalH2_comp k a.1.isOpen_opens T.isOpen_opens W.isOpen_opens a.2
    _ = k.totalH2 T.isOpen_opens W.isOpen_opens (s.totalH2 b.1.isOpen_opens T.isOpen_opens b.2) :=
      congrArg (k.totalH2 T.isOpen_opens W.isOpen_opens) he
    _ = (s.comp k).totalH2 b.1.isOpen_opens W.isOpen_opens b.2 :=
      (s.totalH2_comp k b.1.isOpen_opens T.isOpen_opens W.isOpen_opens b.2).symm
    _ = restrictPointTotalH2 b.1 W hb b.2 :=
      (PointOpenCover.refOfSubset hb).totalH2_index_independence (s.comp k)
        b.1.isOpen_opens W.isOpen_opens b.2

def globalTotalH2AddRep (a b : GlobalTotalH2Representative (E := E) (B := B)) :
    GlobalTotalH2Representative (E := E) (B := B) :=
  ⟨a.1.inter b.1, restrictPointTotalH2 a.1 (a.1.inter b.1) (fun _ _ hx => hx.1) a.2 +
    restrictPointTotalH2 b.1 (a.1.inter b.1) (fun _ _ hx => hx.2) b.2⟩

theorem globalTotalH2AddRep_restrict (a b : GlobalTotalH2Representative (E := E) (B := B))
    (W : PointOpenCover B) (ha : ∀ x, W.opens x ⊆ a.1.opens x)
    (hb : ∀ x, W.opens x ⊆ b.1.opens x) :
    restrictPointTotalH2 (globalTotalH2AddRep a b).1 W (PointOpenCover.interSubset ha hb)
      (globalTotalH2AddRep a b).2 =
      restrictPointTotalH2 a.1 W ha a.2 + restrictPointTotalH2 b.1 W hb b.2 := by
  let P := a.1.inter b.1
  change restrictPointTotalH2 P W (PointOpenCover.interSubset ha hb)
    (restrictPointTotalH2 a.1 P (fun _ _ hx => hx.1) a.2 +
      restrictPointTotalH2 b.1 P (fun _ _ hx => hx.2) b.2) = _
  rw [map_add, restrictPointTotalH2_comp, restrictPointTotalH2_comp]

theorem globalTotalH2AddRep_related {a a' b b' : GlobalTotalH2Representative (E := E) (B := B)}
    (ha : GlobalTotalH2Related a a') (hb : GlobalTotalH2Related b b') :
    GlobalTotalH2Related (globalTotalH2AddRep a b) (globalTotalH2AddRep a' b') := by
  obtain ⟨W,ha₁,ha₂,ea⟩ := ha.aligned
  obtain ⟨T,hb₁,hb₂,eb⟩ := hb.aligned
  let L := W.inter T
  have sa₁ : ∀ x, L.opens x ⊆ a.1.opens x := fun x _ h => ha₁ x h.1
  have sa₂ : ∀ x, L.opens x ⊆ a'.1.opens x := fun x _ h => ha₂ x h.1
  have sb₁ : ∀ x, L.opens x ⊆ b.1.opens x := fun x _ h => hb₁ x h.2
  have sb₂ : ∀ x, L.opens x ⊆ b'.1.opens x := fun x _ h => hb₂ x h.2
  refine ⟨L,PointOpenCover.refOfSubset (PointOpenCover.interSubset sa₁ sb₁),
    PointOpenCover.refOfSubset (PointOpenCover.interSubset sa₂ sb₂),?_⟩
  have ea' := congrArg (restrictPointTotalH2 W L (fun _ _ h => h.1)) ea
  have eb' := congrArg (restrictPointTotalH2 T L (fun _ _ h => h.2)) eb
  rw [restrictPointTotalH2_comp, restrictPointTotalH2_comp] at ea' eb'
  exact (globalTotalH2AddRep_restrict a b L sa₁ sb₁).trans
    ((congrArg₂ (· + ·) ea' eb').trans (globalTotalH2AddRep_restrict a' b' L sa₂ sb₂).symm)

/-- Actual addition in the common-refinement quotient. -/
def globalTotalH2Add : GlobalTotalH2 (E := E) (B := B) →
    GlobalTotalH2 (E := E) (B := B) → GlobalTotalH2 (E := E) (B := B) :=
  Quotient.map₂ globalTotalH2AddRep (fun _ _ ha _ _ hb => globalTotalH2AddRep_related ha hb)

theorem globalTotalH2Add_ofCover (A Z W : PointOpenCover B)
    (ha : ∀ x, W.opens x ⊆ A.opens x) (hz : ∀ x, W.opens x ⊆ Z.opens x)
    (a : FixedCoverTotalH2 (E := E) A.isOpen_opens)
    (b : FixedCoverTotalH2 (E := E) Z.isOpen_opens) :
    globalTotalH2Add (globalTotalH2OfCover A a) (globalTotalH2OfCover Z b) =
      globalTotalH2OfCover W (restrictPointTotalH2 A W ha a + restrictPointTotalH2 Z W hz b) := by
  change globalTotalH2OfCover (globalTotalH2AddRep ⟨A,a⟩ ⟨Z,b⟩).1
    (globalTotalH2AddRep ⟨A,a⟩ ⟨Z,b⟩).2 = _
  rw [← globalTotalH2AddRep_restrict ⟨A,a⟩ ⟨Z,b⟩ W ha hz]
  exact (globalTotalH2OfCover_restrictPoint _ _ _ _).symm

theorem globalTotalH2Add_sameCover (A : PointOpenCover B)
    (a b : FixedCoverTotalH2 (E := E) A.isOpen_opens) :
    globalTotalH2Add (globalTotalH2OfCover A a) (globalTotalH2OfCover A b) =
      globalTotalH2OfCover A (a + b) := by
  rw [globalTotalH2Add_ofCover A A A (fun _ => Subset.rfl) (fun _ => Subset.rfl)]
  change globalTotalH2OfCover A
    ((CechRefinement.id A.opens).totalH2 A.isOpen_opens A.isOpen_opens a +
      (CechRefinement.id A.opens).totalH2 A.isOpen_opens A.isOpen_opens b) = _
  rw [CechRefinement.totalH2_id, CechRefinement.totalH2_id]

#print axioms GlobalTotalH2Related.aligned
#print axioms globalTotalH2AddRep_related
#print axioms globalTotalH2Add
#print axioms globalTotalH2Add_ofCover
#print axioms globalTotalH2Add_sameCover
end CannasHarness.Smooth.Ch30Chern
