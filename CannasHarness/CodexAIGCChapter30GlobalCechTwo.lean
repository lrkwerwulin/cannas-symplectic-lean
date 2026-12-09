import CannasHarness.CodexAIGCChapter30CircleLocalGaugeLogs
import CannasHarness.CodexAIGCChapter30CechRefinementChoice

/-! Integral Čech degree-two classes over all point-indexed open covers.
This is a common-refinement quotient; it is not a curvature comparison. -/
set_option autoImplicit false
set_option warningAsError true
open Set Topology
namespace CannasHarness.Smooth.Ch30Chern

variable (B : Type*) [TopologicalSpace B]

structure PointOpenCover where
  opens : B → Set B
  isOpen_opens : ∀ x, IsOpen (opens x)
  mem_opens : ∀ x, x ∈ opens x

variable {B}

namespace PointOpenCover

def inter (U V : PointOpenCover B) : PointOpenCover B :=
  ⟨fun x => U.opens x ∩ V.opens x,
    fun x => (U.isOpen_opens x).inter (V.isOpen_opens x),
    fun x => ⟨U.mem_opens x, V.mem_opens x⟩⟩

def left (U V : PointOpenCover B) : CechRefinement U.opens (U.inter V).opens :=
  ⟨id, fun _ _ hx => hx.1⟩

def right (U V : PointOpenCover B) : CechRefinement V.opens (U.inter V).opens :=
  ⟨id, fun _ _ hx => hx.2⟩

end PointOpenCover

def GlobalCechTwoRepresentative (B : Type*) [TopologicalSpace B] :=
  Σ U : PointOpenCover B, FixedCoverCechClasses U.opens

def GlobalCechTwoRelated (a b : GlobalCechTwoRepresentative B) : Prop :=
  ∃ W : PointOpenCover B, ∃ (r : CechRefinement a.1.opens W.opens)
    (s : CechRefinement b.1.opens W.opens), r.classes a.2 = s.classes b.2

theorem GlobalCechTwoRelated.refl (a : GlobalCechTwoRepresentative B) :
    GlobalCechTwoRelated a a :=
  ⟨a.1, CechRefinement.id _, CechRefinement.id _, rfl⟩

theorem GlobalCechTwoRelated.symm {a b : GlobalCechTwoRepresentative B}
    (h : GlobalCechTwoRelated a b) : GlobalCechTwoRelated b a := by
  obtain ⟨W,r,s,he⟩ := h
  exact ⟨W,s,r,he.symm⟩

theorem GlobalCechTwoRelated.trans {a b c : GlobalCechTwoRepresentative B}
    (h : GlobalCechTwoRelated a b) (h' : GlobalCechTwoRelated b c) :
    GlobalCechTwoRelated a c := by
  obtain ⟨U,r,s,he⟩ := h
  obtain ⟨V,t,u,hf⟩ := h'
  let l := U.left V
  let k := U.right V
  refine ⟨U.inter V,r.comp l,u.comp k,?_⟩
  calc
    (r.comp l).classes a.2 = l.classes (r.classes a.2) := r.classes_comp l _
    _ = l.classes (s.classes b.2) := congrArg l.classes he
    _ = (s.comp l).classes b.2 := (s.classes_comp l _).symm
    _ = (t.comp k).classes b.2 := (s.comp l).classes_eq_apply_of_same_target (t.comp k) _
    _ = k.classes (t.classes b.2) := t.classes_comp k _
    _ = k.classes (u.classes c.2) := congrArg k.classes hf
    _ = (u.comp k).classes c.2 := (u.classes_comp k _).symm

def globalCechTwoSetoid (B : Type*) [TopologicalSpace B] :
    Setoid (GlobalCechTwoRepresentative B) where
  r := GlobalCechTwoRelated
  iseqv := ⟨GlobalCechTwoRelated.refl, GlobalCechTwoRelated.symm, GlobalCechTwoRelated.trans⟩

/-- Integral Čech degree-two carrier with refinement comparison, independent
of the principal bundle to which it may later be applied. -/
abbrev GlobalCechTwo (B : Type*) [TopologicalSpace B] :=
  Quotient (globalCechTwoSetoid B)

theorem globalCechTwo_mk_eq_iff (a b : GlobalCechTwoRepresentative B) :
    (Quotient.mk (globalCechTwoSetoid B) a : GlobalCechTwo B) = Quotient.mk _ b ↔
      GlobalCechTwoRelated a b :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ (globalCechTwoSetoid B) a b h⟩

noncomputable section
variable {D E F P ι : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D Circle]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace E P] [ChartedSpace F B]
  {σ : SmoothAction D Circle E P} {π : P → B}

def principalPointOpenCover
    (C : B → PrincipalChart (F := F) σ π)
    (hC : ∀ x, x ∈ (C x).patch) : PointOpenCover B :=
  ⟨chartPatches C, fun x => (C x).open_patch, hC⟩

/-- The global Čech class represented by this supplied point-indexed
principal-chart cover and supplied real transition lifts. -/
def principalGlobalCechClass
    (h : IsPrincipalBundle (F := F) σ π)
    (C : B → PrincipalChart (F := F) σ π) (hC : ∀ x, x ∈ (C x).patch)
    (f : RealTransitionLifts C) : GlobalCechTwo B :=
  Quotient.mk _ ⟨principalPointOpenCover C hC, principalFixedCoverClass h f⟩

theorem principalGlobalCechClass_eq
    (h : IsPrincipalBundle (F := F) σ π)
    (C C' : B → PrincipalChart (F := F) σ π)
    (hC : ∀ x, x ∈ (C x).patch) (hC' : ∀ x, x ∈ (C' x).patch)
    (f : RealTransitionLifts C) (f' : RealTransitionLifts C') :
    principalGlobalCechClass h C hC f = principalGlobalCechClass h C' hC' f' := by
  obtain ⟨W,hW,r,s,he⟩ := exists_commonRefinement_gaugeClass_eq h
    (fun x => ⟨x,hC x⟩) (fun x => ⟨x,hC' x⟩) f f'
  apply (globalCechTwo_mk_eq_iff _ _).2
  exact ⟨⟨W,fun x => (hW x).1,fun x => (hW x).2⟩,r,s,he.symm⟩

/-- A lifted cover with an arbitrary index type can always be used in
this carrier by choosing one of its covering charts at each point. -/
theorem exists_pointIndexedPrincipalLiftCover
    (C : ι → PrincipalChart (F := F) σ π)
    (hC : ∀ x, ∃ i, x ∈ (C i).patch) (f : RealTransitionLifts C) :
    ∃ i : B → ι, (∀ x, x ∈ (C (i x)).patch) ∧
      Nonempty (RealTransitionLifts (fun x => C (i x))) := by
  classical
  choose i hi using hC
  exact ⟨i,hi,⟨⟨fun x y => f.coeff (i x) (i y),
    fun x y => f.continuous (i x) (i y),
    fun x y z => f.lift (i x) (i y) z⟩⟩⟩

#print axioms exists_pointIndexedPrincipalLiftCover
#print axioms principalGlobalCechClass
#print axioms principalGlobalCechClass_eq
#print axioms GlobalCechTwoRelated.trans
#print axioms globalCechTwo_mk_eq_iff

end

end CannasHarness.Smooth.Ch30Chern
