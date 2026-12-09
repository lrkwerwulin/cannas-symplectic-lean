import CannasHarness.CodexAIGCChapter30GlobalCechAdd

set_option autoImplicit false
set_option warningAsError true
open Set Topology
namespace CannasHarness.Smooth.Ch30Chern
variable {B ι κ : Type*} [TopologicalSpace B]
variable {U : ι → Set B} {V : κ → Set B}

section FixedMore

def zeroCocycle (U : ι → Set B) : IntegerCechTwo U :=
  ⟨fun _ _ _ _ => 0, fun _ _ _ => continuousOn_const, by intros; simp⟩

def negCocycle (a : IntegerCechTwo U) : IntegerCechTwo U where
  coeff i j k x := -a.coeff i j k x
  continuous i j k := (a.continuous i j k).neg
  cocycle i j k l x hi hj hk hl := by
    have h := a.cocycle i j k l x hi hj hk hl
    omega

theorem negCocycle_related {a b : IntegerCechTwo U}
    (h : FixedCoverCechRelation a b) :
    FixedCoverCechRelation (negCocycle a) (negCocycle b) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨⟨fun i j x => -v.coeff i j x, fun i j => (v.continuous i j).neg⟩,?_⟩
  intro i j k x hx
  have e := hv i j k x hx
  dsimp only [negCocycle,IntegerCechOne.d] at e ⊢
  omega

def fixedCechZero (U : ι → Set B) : FixedCoverCechClasses U :=
  Quotient.mk _ (zeroCocycle U)

def fixedCechNeg (a : FixedCoverCechClasses U) : FixedCoverCechClasses U :=
  Quotient.liftOn a (fun u => Quotient.mk _ (negCocycle u))
    (fun _ _ h => Quotient.sound (negCocycle_related h))

private theorem sameCocycle_coeff {a b : IntegerCechTwo U} (h : a.coeff = b.coeff) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem fixedCechAdd_assoc (a b c : FixedCoverCechClasses U) :
    fixedCechAdd (fixedCechAdd a b) c = fixedCechAdd a (fixedCechAdd b c) := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      induction c using Quotient.inductionOn with
      | h c =>
        change Quotient.mk _ (addCocycle (addCocycle a b) c) =
          Quotient.mk _ (addCocycle a (addCocycle b c))
        congr 1
        exact sameCocycle_coeff (by funext; exact add_assoc _ _ _)

theorem fixedCechAdd_comm (a b : FixedCoverCechClasses U) :
    fixedCechAdd a b = fixedCechAdd b a := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      change Quotient.mk _ (addCocycle a b) = Quotient.mk _ (addCocycle b a)
      congr 1
      exact sameCocycle_coeff (by funext; exact add_comm _ _)

theorem fixedCechZero_add (a : FixedCoverCechClasses U) :
    fixedCechAdd (fixedCechZero U) a = a := by
  induction a using Quotient.inductionOn with
  | h a =>
    change Quotient.mk _ (addCocycle (zeroCocycle U) a) = Quotient.mk _ a
    congr 1
    exact sameCocycle_coeff (by funext; exact zero_add _)

theorem fixedCechNeg_add (a : FixedCoverCechClasses U) :
    fixedCechAdd (fixedCechNeg a) a = fixedCechZero U := by
  induction a using Quotient.inductionOn with
  | h a =>
    change Quotient.mk _ (addCocycle (negCocycle a) a) = Quotient.mk _ (zeroCocycle U)
    congr 1
    exact sameCocycle_coeff (by funext; exact neg_add_cancel _)

theorem CechRefinement.classes_fixedCechZero (r : CechRefinement U V) :
    r.classes (fixedCechZero U) = fixedCechZero V := rfl

theorem CechRefinement.classes_fixedCechNeg (r : CechRefinement U V) (a : FixedCoverCechClasses U) :
    r.classes (fixedCechNeg a) = fixedCechNeg (r.classes a) := by
  induction a using Quotient.inductionOn with
  | h a => rfl

end FixedMore

section GlobalMore

private def univCover (B : Type*) [TopologicalSpace B] : PointOpenCover B :=
  ⟨fun _ => Set.univ, fun _ => isOpen_univ, fun _ => mem_univ _⟩

def globalCechZero (B : Type*) [TopologicalSpace B] : GlobalCechTwo B :=
  Quotient.mk _ ⟨univCover B, fixedCechZero (univCover B).opens⟩

def globalCechNegRep (a : GlobalCechTwoRepresentative B) : GlobalCechTwoRepresentative B :=
  ⟨a.1, fixedCechNeg a.2⟩

def globalCechNeg (a : GlobalCechTwo B) : GlobalCechTwo B :=
  Quotient.liftOn a (fun u => Quotient.mk _ (globalCechNegRep u)) (fun a b h => by
    obtain ⟨W,r,s,he⟩ := h
    apply Quotient.sound
    exact ⟨W,r,s,(r.classes_fixedCechNeg _).trans
      ((congrArg fixedCechNeg he).trans (s.classes_fixedCechNeg _).symm)⟩)

instance : Zero (GlobalCechTwo B) := ⟨globalCechZero B⟩
instance : Neg (GlobalCechTwo B) := ⟨globalCechNeg⟩

theorem globalCech_add_comm (a b : GlobalCechTwo B) : a + b = b + a := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      change Quotient.mk _ (globalCechAddRep a b) = Quotient.mk _ (globalCechAddRep b a)
      apply Quotient.sound
      let W := a.1.inter b.1
      have ha : ∀ x, W.opens x ⊆ a.1.opens x := fun _ _ h => h.1
      have hb : ∀ x, W.opens x ⊆ b.1.opens x := fun _ _ h => h.2
      refine ⟨W,PointOpenCover.refOfSubset (PointOpenCover.interSubset ha hb),
        PointOpenCover.refOfSubset (PointOpenCover.interSubset hb ha),?_⟩
      exact (globalCechAddRep_restrict a b W ha hb).trans
        ((fixedCechAdd_comm _ _).trans (globalCechAddRep_restrict b a W hb ha).symm)

theorem globalCech_zero_add (a : GlobalCechTwo B) : 0 + a = a := by
  induction a using Quotient.inductionOn with
  | h a =>
    let z : GlobalCechTwoRepresentative B := ⟨univCover B, fixedCechZero (univCover B).opens⟩
    change Quotient.mk _ (globalCechAddRep z a) = Quotient.mk _ a
    apply Quotient.sound
    have hz : ∀ x, a.1.opens x ⊆ z.1.opens x := fun _ _ _ => mem_univ _
    have ha : ∀ x, a.1.opens x ⊆ a.1.opens x := fun _ => Subset.rfl
    refine ⟨a.1,PointOpenCover.refOfSubset (PointOpenCover.interSubset hz ha),
      CechRefinement.id _,?_⟩
    refine (globalCechAddRep_restrict z a a.1 hz ha).trans ?_
    change fixedCechAdd ((PointOpenCover.refOfSubset hz).classes (fixedCechZero _))
      ((PointOpenCover.refOfSubset ha).classes a.2) = _
    rw [CechRefinement.classes_fixedCechZero,fixedCechZero_add]
    exact (PointOpenCover.refOfSubset ha).classes_eq_apply_of_same_target _ _

theorem globalCech_neg_add_cancel (a : GlobalCechTwo B) : -a + a = 0 := by
  induction a using Quotient.inductionOn with
  | h a =>
    let z : GlobalCechTwoRepresentative B := ⟨univCover B, fixedCechZero (univCover B).opens⟩
    change Quotient.mk _ (globalCechAddRep (globalCechNegRep a) a) = Quotient.mk _ z
    apply Quotient.sound
    have hz : ∀ x, a.1.opens x ⊆ z.1.opens x := fun _ _ _ => mem_univ _
    have ha : ∀ x, a.1.opens x ⊆ a.1.opens x := fun _ => Subset.rfl
    refine ⟨a.1,PointOpenCover.refOfSubset (PointOpenCover.interSubset ha ha),
      PointOpenCover.refOfSubset hz,?_⟩
    refine (globalCechAddRep_restrict (globalCechNegRep a) a a.1 ha ha).trans ?_
    change fixedCechAdd ((PointOpenCover.refOfSubset ha).classes (fixedCechNeg a.2))
      ((PointOpenCover.refOfSubset ha).classes a.2) =
      (PointOpenCover.refOfSubset hz).classes (fixedCechZero _)
    rw [CechRefinement.classes_fixedCechNeg,fixedCechNeg_add,CechRefinement.classes_fixedCechZero]

theorem globalCech_add_assoc (a b c : GlobalCechTwo B) :
    a + b + c = a + (b + c) := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b =>
      induction c using Quotient.inductionOn with
      | h c =>
        change Quotient.mk _ (globalCechAddRep (globalCechAddRep a b) c) =
          Quotient.mk _ (globalCechAddRep a (globalCechAddRep b c))
        apply Quotient.sound
        let W := (a.1.inter b.1).inter c.1
        have ha : ∀ x, W.opens x ⊆ a.1.opens x := fun _ _ h => h.1.1
        have hb : ∀ x, W.opens x ⊆ b.1.opens x := fun _ _ h => h.1.2
        have hc : ∀ x, W.opens x ⊆ c.1.opens x := fun _ _ h => h.2
        have hab := PointOpenCover.interSubset ha hb
        have hbc := PointOpenCover.interSubset hb hc
        refine ⟨W,PointOpenCover.refOfSubset (PointOpenCover.interSubset hab hc),
          PointOpenCover.refOfSubset (PointOpenCover.interSubset ha hbc),?_⟩
        refine Eq.trans (globalCechAddRep_restrict (globalCechAddRep a b) c W hab hc)
          (Eq.trans ?_ (globalCechAddRep_restrict a (globalCechAddRep b c) W ha hbc).symm)
        exact (congrArg (fun x => fixedCechAdd x ((PointOpenCover.refOfSubset hc).classes c.2))
          (globalCechAddRep_restrict a b W ha hb)).trans
          ((fixedCechAdd_assoc _ _ _).trans
            (congrArg (fixedCechAdd ((PointOpenCover.refOfSubset ha).classes a.2))
              (globalCechAddRep_restrict b c W hb hc).symm))

instance globalCechTwoAddCommGroup : AddCommGroup (GlobalCechTwo B) where
  add_assoc := globalCech_add_assoc
  zero_add := globalCech_zero_add
  add_zero a := (globalCech_add_comm a 0).trans (globalCech_zero_add a)
  neg_add_cancel := globalCech_neg_add_cancel
  add_comm := globalCech_add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

#print axioms globalCechTwoAddCommGroup

end GlobalMore

end CannasHarness.Smooth.Ch30Chern
