import CannasHarness.CodexAIGCChapter30GlobalCechTwo

set_option autoImplicit false
set_option warningAsError true
open Set Topology
namespace CannasHarness.Smooth.Ch30Chern
variable {B ι κ : Type*} [TopologicalSpace B]
variable {U : ι → Set B} {V : κ → Set B}

def addCocycle (a b : IntegerCechTwo U) : IntegerCechTwo U where
  coeff i j k x := a.coeff i j k x + b.coeff i j k x
  continuous i j k := (a.continuous i j k).add (b.continuous i j k)
  cocycle i j k l x hi hj hk hl := by
    have ha := a.cocycle i j k l x hi hj hk hl
    have hb := b.cocycle i j k l x hi hj hk hl
    omega

theorem addCocycle_related {a a' b b' : IntegerCechTwo U}
    (ha : FixedCoverCechRelation a a') (hb : FixedCoverCechRelation b b') :
    FixedCoverCechRelation (addCocycle a b) (addCocycle a' b') := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨⟨fun i j x => u.coeff i j x + v.coeff i j x,
    fun i j => (u.continuous i j).add (v.continuous i j)⟩, ?_⟩
  intro i j k x hx
  have hu' := hu i j k x hx
  have hv' := hv i j k x hx
  dsimp only [addCocycle, IntegerCechOne.d] at hu' hv' ⊢
  omega

def fixedCechAdd (a b : FixedCoverCechClasses U) : FixedCoverCechClasses U :=
  Quotient.liftOn₂ a b (fun u v => Quotient.mk _ (addCocycle u v))
    (fun _ _ _ _ hu hv => Quotient.sound (addCocycle_related hu hv))

theorem CechRefinement.classes_fixedCechAdd (r : CechRefinement U V)
    (a b : FixedCoverCechClasses U) :
    r.classes (fixedCechAdd a b) = fixedCechAdd (r.classes a) (r.classes b) := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b => rfl

namespace PointOpenCover
variable {A C D : PointOpenCover B}

def refOfSubset (h : ∀ x, D.opens x ⊆ A.opens x) : CechRefinement A.opens D.opens :=
  ⟨id, fun x => h x⟩

def interSubset (hA : ∀ x, D.opens x ⊆ A.opens x)
    (hC : ∀ x, D.opens x ⊆ C.opens x) : ∀ x, D.opens x ⊆ (A.inter C).opens x :=
  fun x _ hx => ⟨hA x hx, hC x hx⟩

end PointOpenCover

/-- A quotient comparison can always be made with pointwise inclusion
maps by shrinking its comparison cover and using prism independence. -/
theorem GlobalCechTwoRelated.aligned {a b : GlobalCechTwoRepresentative B}
    (h : GlobalCechTwoRelated a b) :
    ∃ W : PointOpenCover B, ∃ (ha : ∀ x, W.opens x ⊆ a.1.opens x)
      (hb : ∀ x, W.opens x ⊆ b.1.opens x),
      (PointOpenCover.refOfSubset ha).classes a.2 =
        (PointOpenCover.refOfSubset hb).classes b.2 := by
  obtain ⟨T,r,s,he⟩ := h
  let W := T.inter (a.1.inter b.1)
  let k := T.left (a.1.inter b.1)
  have ha : ∀ x, W.opens x ⊆ a.1.opens x := fun _ _ hx => hx.2.1
  have hb : ∀ x, W.opens x ⊆ b.1.opens x := fun _ _ hx => hx.2.2
  refine ⟨W,ha,hb,?_⟩
  calc
    (PointOpenCover.refOfSubset ha).classes a.2 = (r.comp k).classes a.2 :=
      (PointOpenCover.refOfSubset ha).classes_eq_apply_of_same_target (r.comp k) _
    _ = k.classes (r.classes a.2) := r.classes_comp k _
    _ = k.classes (s.classes b.2) := congrArg k.classes he
    _ = (s.comp k).classes b.2 := (s.classes_comp k _).symm
    _ = (PointOpenCover.refOfSubset hb).classes b.2 :=
      (s.comp k).classes_eq_apply_of_same_target (PointOpenCover.refOfSubset hb) _

def globalCechAddRep (a b : GlobalCechTwoRepresentative B) : GlobalCechTwoRepresentative B :=
  ⟨a.1.inter b.1, fixedCechAdd ((a.1.left b.1).classes a.2) ((a.1.right b.1).classes b.2)⟩

/-- Computing representative addition after shrinking to any pointwise
common subcover is the same as adding the two restricted classes there. -/
theorem globalCechAddRep_restrict (a b : GlobalCechTwoRepresentative B)
    (W : PointOpenCover B) (ha : ∀ x, W.opens x ⊆ a.1.opens x)
    (hb : ∀ x, W.opens x ⊆ b.1.opens x) :
    (PointOpenCover.refOfSubset (PointOpenCover.interSubset ha hb)).classes
      (globalCechAddRep a b).2 =
      fixedCechAdd ((PointOpenCover.refOfSubset ha).classes a.2)
        ((PointOpenCover.refOfSubset hb).classes b.2) := by
  let k := PointOpenCover.refOfSubset (PointOpenCover.interSubset ha hb)
  change k.classes (fixedCechAdd ((a.1.left b.1).classes a.2) ((a.1.right b.1).classes b.2)) = _
  rw [k.classes_fixedCechAdd, ← (a.1.left b.1).classes_comp, ← (a.1.right b.1).classes_comp]
  rw [((a.1.left b.1).comp k).classes_eq_apply_of_same_target (PointOpenCover.refOfSubset ha),
    ((a.1.right b.1).comp k).classes_eq_apply_of_same_target (PointOpenCover.refOfSubset hb)]

theorem globalCechAddRep_related {a a' b b' : GlobalCechTwoRepresentative B}
    (ha : GlobalCechTwoRelated a a') (hb : GlobalCechTwoRelated b b') :
    GlobalCechTwoRelated (globalCechAddRep a b) (globalCechAddRep a' b') := by
  obtain ⟨W,ha₁,ha₂,ea⟩ := ha.aligned
  obtain ⟨T,hb₁,hb₂,eb⟩ := hb.aligned
  let L := W.inter T
  have sa₁ : ∀ x, L.opens x ⊆ a.1.opens x := fun x _ h => ha₁ x h.1
  have sa₂ : ∀ x, L.opens x ⊆ a'.1.opens x := fun x _ h => ha₂ x h.1
  have sb₁ : ∀ x, L.opens x ⊆ b.1.opens x := fun x _ h => hb₁ x h.2
  have sb₂ : ∀ x, L.opens x ⊆ b'.1.opens x := fun x _ h => hb₂ x h.2
  refine ⟨L, PointOpenCover.refOfSubset (PointOpenCover.interSubset sa₁ sb₁),
    PointOpenCover.refOfSubset (PointOpenCover.interSubset sa₂ sb₂), ?_⟩
  have ea' := congrArg (W.left T).classes ea
  rw [← (PointOpenCover.refOfSubset ha₁).classes_comp,
    ← (PointOpenCover.refOfSubset ha₂).classes_comp] at ea'
  rw [((PointOpenCover.refOfSubset ha₁).comp (W.left T)).classes_eq_apply_of_same_target
    (PointOpenCover.refOfSubset sa₁),
    ((PointOpenCover.refOfSubset ha₂).comp (W.left T)).classes_eq_apply_of_same_target
    (PointOpenCover.refOfSubset sa₂)] at ea'
  have eb' := congrArg (W.right T).classes eb
  rw [← (PointOpenCover.refOfSubset hb₁).classes_comp,
    ← (PointOpenCover.refOfSubset hb₂).classes_comp] at eb'
  rw [((PointOpenCover.refOfSubset hb₁).comp (W.right T)).classes_eq_apply_of_same_target
    (PointOpenCover.refOfSubset sb₁),
    ((PointOpenCover.refOfSubset hb₂).comp (W.right T)).classes_eq_apply_of_same_target
    (PointOpenCover.refOfSubset sb₂)] at eb'
  exact (globalCechAddRep_restrict a b L sa₁ sb₁).trans
    ((congrArg₂ fixedCechAdd ea' eb').trans (globalCechAddRep_restrict a' b' L sa₂ sb₂).symm)

def globalCechAdd (a b : GlobalCechTwo B) : GlobalCechTwo B :=
  Quotient.liftOn₂ a b (fun u v => Quotient.mk _ (globalCechAddRep u v))
    (fun _ _ _ _ hu hv => Quotient.sound (globalCechAddRep_related hu hv))

instance : Add (GlobalCechTwo B) := ⟨globalCechAdd⟩

#print axioms fixedCechAdd
#print axioms CechRefinement.classes_fixedCechAdd
#print axioms GlobalCechTwoRelated.aligned
#print axioms globalCechAddRep_related
#print axioms globalCechAdd

end CannasHarness.Smooth.Ch30Chern
