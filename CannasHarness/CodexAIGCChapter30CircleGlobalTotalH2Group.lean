import CannasHarness.CodexAIGCChapter30CircleGlobalTotalH2Add

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]

private def universalPointCover : PointOpenCover B :=
  ⟨fun _ => univ,fun _ => isOpen_univ,fun _ => mem_univ _⟩

def globalTotalH2Zero : GlobalTotalH2 (E := E) (B := B) :=
  globalTotalH2OfCover universalPointCover 0

theorem globalTotalH2OfCover_zero (A : PointOpenCover B) :
    globalTotalH2OfCover (E := E) A 0 = globalTotalH2Zero := by
  have h := globalTotalH2OfCover_restrictPoint universalPointCover A
    (fun _ => subset_univ _) (0 : FixedCoverTotalH2 (E := E)
      (universalPointCover (B := B)).isOpen_opens)
  rwa [map_zero] at h

def globalTotalH2NegRep (a : GlobalTotalH2Representative (E := E) (B := B)) :
    GlobalTotalH2Representative (E := E) (B := B) :=
  ⟨a.1,-a.2⟩

theorem globalTotalH2NegRep_related {a b : GlobalTotalH2Representative (E := E) (B := B)}
    (h : GlobalTotalH2Related a b) :
    GlobalTotalH2Related (globalTotalH2NegRep a) (globalTotalH2NegRep b) := by
  obtain ⟨W,r,s,he⟩ := h
  refine ⟨W,r,s,?_⟩
  change r.totalH2 a.1.isOpen_opens W.isOpen_opens (-a.2) =
    s.totalH2 b.1.isOpen_opens W.isOpen_opens (-b.2)
  rw [r.totalH2_neg,s.totalH2_neg,he]

def globalTotalH2Neg : GlobalTotalH2 (E := E) (B := B) → GlobalTotalH2 (E := E) (B := B) :=
  Quotient.map globalTotalH2NegRep (fun _ _ h => globalTotalH2NegRep_related h)

theorem globalTotalH2Neg_ofCover (A : PointOpenCover B)
    (a : FixedCoverTotalH2 (E := E) A.isOpen_opens) :
    globalTotalH2Neg (globalTotalH2OfCover A a) = globalTotalH2OfCover A (-a) := rfl

theorem globalTotalH2Add_comm (a b : GlobalTotalH2 (E := E) (B := B)) :
    globalTotalH2Add a b = globalTotalH2Add b a := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      let W := a.1.inter b.1
      have ha : ∀ x, W.opens x ⊆ a.1.opens x := fun _ _ hx => hx.1
      have hb : ∀ x, W.opens x ⊆ b.1.opens x := fun _ _ hx => hx.2
      change globalTotalH2Add (globalTotalH2OfCover a.1 a.2) (globalTotalH2OfCover b.1 b.2) =
        globalTotalH2Add (globalTotalH2OfCover b.1 b.2) (globalTotalH2OfCover a.1 a.2)
      rw [globalTotalH2Add_ofCover a.1 b.1 W ha hb,globalTotalH2Add_ofCover b.1 a.1 W hb ha]
      rw [add_comm]

theorem globalTotalH2Add_assoc (a b c : GlobalTotalH2 (E := E) (B := B)) :
    globalTotalH2Add (globalTotalH2Add a b) c = globalTotalH2Add a (globalTotalH2Add b c) := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      induction c using Quotient.inductionOn with
      | h c =>
        let W := (a.1.inter b.1).inter c.1
        have ha : ∀ x, W.opens x ⊆ a.1.opens x := fun _ _ hx => hx.1.1
        have hb : ∀ x, W.opens x ⊆ b.1.opens x := fun _ _ hx => hx.1.2
        have hc : ∀ x, W.opens x ⊆ c.1.opens x := fun _ _ hx => hx.2
        let ar := restrictPointTotalH2 a.1 W ha a.2
        let br := restrictPointTotalH2 b.1 W hb b.2
        let cr := restrictPointTotalH2 c.1 W hc c.2
        have ea : globalTotalH2OfCover a.1 a.2 = globalTotalH2OfCover W ar :=
          (globalTotalH2OfCover_restrictPoint a.1 W ha a.2).symm
        have eb : globalTotalH2OfCover b.1 b.2 = globalTotalH2OfCover W br :=
          (globalTotalH2OfCover_restrictPoint b.1 W hb b.2).symm
        have ec : globalTotalH2OfCover c.1 c.2 = globalTotalH2OfCover W cr :=
          (globalTotalH2OfCover_restrictPoint c.1 W hc c.2).symm
        change globalTotalH2Add
          (globalTotalH2Add (globalTotalH2OfCover a.1 a.2) (globalTotalH2OfCover b.1 b.2))
          (globalTotalH2OfCover c.1 c.2) =
          globalTotalH2Add (globalTotalH2OfCover a.1 a.2)
            (globalTotalH2Add (globalTotalH2OfCover b.1 b.2) (globalTotalH2OfCover c.1 c.2))
        rw [ea,eb,ec]
        simp only [globalTotalH2Add_sameCover,add_assoc]

theorem globalTotalH2Add_zero (a : GlobalTotalH2 (E := E) (B := B)) :
    globalTotalH2Add a globalTotalH2Zero = a := by
  induction a using Quotient.inductionOn with
  | h a =>
    change globalTotalH2Add (globalTotalH2OfCover a.1 a.2) globalTotalH2Zero =
      globalTotalH2OfCover a.1 a.2
    rw [← globalTotalH2OfCover_zero a.1,globalTotalH2Add_sameCover,add_zero]

theorem globalTotalH2Zero_add (a : GlobalTotalH2 (E := E) (B := B)) :
    globalTotalH2Add globalTotalH2Zero a = a :=
  (globalTotalH2Add_comm _ _).trans (globalTotalH2Add_zero _)

theorem globalTotalH2Neg_add (a : GlobalTotalH2 (E := E) (B := B)) :
    globalTotalH2Add (globalTotalH2Neg a) a = globalTotalH2Zero := by
  induction a using Quotient.inductionOn with
  | h a =>
    change globalTotalH2Add (globalTotalH2Neg (globalTotalH2OfCover a.1 a.2))
      (globalTotalH2OfCover a.1 a.2) = _
    rw [globalTotalH2Neg_ofCover,globalTotalH2Add_sameCover,neg_add_cancel,globalTotalH2OfCover_zero]

/-- Native abelian group on genuine global total H², not via a comparison. -/
instance globalTotalH2AddCommGroup : AddCommGroup (GlobalTotalH2 (E := E) (B := B)) := by
  letI : Add (GlobalTotalH2 (E := E) (B := B)) := ⟨globalTotalH2Add⟩
  letI : Zero (GlobalTotalH2 (E := E) (B := B)) := ⟨globalTotalH2Zero⟩
  letI : Neg (GlobalTotalH2 (E := E) (B := B)) := ⟨globalTotalH2Neg⟩
  exact
    { add := globalTotalH2Add
      zero := globalTotalH2Zero
      neg := globalTotalH2Neg
      add_assoc := globalTotalH2Add_assoc
      zero_add := globalTotalH2Zero_add
      add_zero := globalTotalH2Add_zero
      neg_add_cancel := globalTotalH2Neg_add
      add_comm := globalTotalH2Add_comm
      nsmul := nsmulRec
      zsmul := zsmulRec }

def globalTotalH2OfCoverAddHom (A : PointOpenCover B) :
    FixedCoverTotalH2 (E := E) A.isOpen_opens →+ GlobalTotalH2 (E := E) (B := B) where
  toFun := globalTotalH2OfCover A
  map_zero' := globalTotalH2OfCover_zero A
  map_add' := fun a b => (globalTotalH2Add_sameCover A a b).symm

#print axioms globalTotalH2OfCover_zero
#print axioms globalTotalH2NegRep_related
#print axioms globalTotalH2Add_assoc
#print axioms globalTotalH2Add_comm
#print axioms globalTotalH2Add_zero
#print axioms globalTotalH2Neg_add
#print axioms globalTotalH2AddCommGroup
#print axioms globalTotalH2OfCoverAddHom
end CannasHarness.Smooth.Ch30Chern
