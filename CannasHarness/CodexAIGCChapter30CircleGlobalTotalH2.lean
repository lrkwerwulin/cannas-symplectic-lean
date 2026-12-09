import CannasHarness.CodexAIGCChapter30CircleTotalPrism
import CannasHarness.CodexAIGCChapter30GlobalCechTwo

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]

/-- A fixed-cover total cohomology class together with its point-indexed open cover. -/
def GlobalTotalH2Representative :=
  Σ U : PointOpenCover B, FixedCoverTotalH2 (E := E) U.isOpen_opens

def GlobalTotalH2Related (a b : GlobalTotalH2Representative (E := E) (B := B)) : Prop :=
  ∃ W : PointOpenCover B, ∃ (r : CechRefinement a.1.opens W.opens)
    (s : CechRefinement b.1.opens W.opens),
    r.totalH2 a.1.isOpen_opens W.isOpen_opens a.2 =
      s.totalH2 b.1.isOpen_opens W.isOpen_opens b.2

theorem GlobalTotalH2Related.refl (a : GlobalTotalH2Representative (E := E) (B := B)) :
    GlobalTotalH2Related a a :=
  ⟨a.1, CechRefinement.id _, CechRefinement.id _, rfl⟩

theorem GlobalTotalH2Related.symm {a b : GlobalTotalH2Representative (E := E) (B := B)}
    (h : GlobalTotalH2Related a b) : GlobalTotalH2Related b a := by
  obtain ⟨W,r,s,he⟩ := h
  exact ⟨W,s,r,he.symm⟩

theorem GlobalTotalH2Related.trans {a b c : GlobalTotalH2Representative (E := E) (B := B)}
    (h : GlobalTotalH2Related a b) (h' : GlobalTotalH2Related b c) :
    GlobalTotalH2Related a c := by
  obtain ⟨U,r,s,he⟩ := h
  obtain ⟨V,t,u,hf⟩ := h'
  let l := U.left V
  let k := U.right V
  let W := U.inter V
  refine ⟨W,r.comp l,u.comp k,?_⟩
  calc
    (r.comp l).totalH2 a.1.isOpen_opens W.isOpen_opens a.2 =
      l.totalH2 U.isOpen_opens W.isOpen_opens (r.totalH2 a.1.isOpen_opens U.isOpen_opens a.2) :=
        r.totalH2_comp l a.1.isOpen_opens U.isOpen_opens W.isOpen_opens a.2
    _ = l.totalH2 U.isOpen_opens W.isOpen_opens (s.totalH2 b.1.isOpen_opens U.isOpen_opens b.2) :=
      congrArg (l.totalH2 U.isOpen_opens W.isOpen_opens) he
    _ = (s.comp l).totalH2 b.1.isOpen_opens W.isOpen_opens b.2 :=
      (s.totalH2_comp l b.1.isOpen_opens U.isOpen_opens W.isOpen_opens b.2).symm
    _ = (t.comp k).totalH2 b.1.isOpen_opens W.isOpen_opens b.2 :=
      CechRefinement.totalH2_index_independence (t.comp k) (s.comp l)
        b.1.isOpen_opens W.isOpen_opens b.2
    _ = k.totalH2 V.isOpen_opens W.isOpen_opens (t.totalH2 b.1.isOpen_opens V.isOpen_opens b.2) :=
      t.totalH2_comp k b.1.isOpen_opens V.isOpen_opens W.isOpen_opens b.2
    _ = k.totalH2 V.isOpen_opens W.isOpen_opens (u.totalH2 c.1.isOpen_opens V.isOpen_opens c.2) :=
      congrArg (k.totalH2 V.isOpen_opens W.isOpen_opens) hf
    _ = (u.comp k).totalH2 c.1.isOpen_opens W.isOpen_opens c.2 :=
      (u.totalH2_comp k c.1.isOpen_opens V.isOpen_opens W.isOpen_opens c.2).symm

def globalTotalH2Setoid : Setoid (GlobalTotalH2Representative (E := E) (B := B)) where
  r := GlobalTotalH2Related
  iseqv := ⟨GlobalTotalH2Related.refl, GlobalTotalH2Related.symm, GlobalTotalH2Related.trans⟩

/-- The directed cover-limit carrier of the actual total degree-two cohomology.
This definition alone supplies no comparison isomorphism. -/
abbrev GlobalTotalH2 := Quotient (globalTotalH2Setoid (E := E) (B := B))

def globalTotalH2OfCover (U : PointOpenCover B)
    (a : FixedCoverTotalH2 (E := E) U.isOpen_opens) : GlobalTotalH2 (E := E) (B := B) :=
  Quotient.mk globalTotalH2Setoid ⟨U,a⟩

theorem globalTotalH2_mk_eq_iff (a b : GlobalTotalH2Representative (E := E) (B := B)) :
    (Quotient.mk globalTotalH2Setoid a : GlobalTotalH2 (E := E) (B := B)) =
      Quotient.mk globalTotalH2Setoid b ↔ GlobalTotalH2Related a b :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ globalTotalH2Setoid a b h⟩

theorem globalTotalH2OfCover_refine {U V : PointOpenCover B} (r : CechRefinement U.opens V.opens)
    (a : FixedCoverTotalH2 (E := E) U.isOpen_opens) :
    globalTotalH2OfCover V (r.totalH2 U.isOpen_opens V.isOpen_opens a) =
      globalTotalH2OfCover U a := by
  apply Quotient.sound
  refine ⟨V,CechRefinement.id _,r,?_⟩
  exact CechRefinement.totalH2_id V.isOpen_opens (r.totalH2 U.isOpen_opens V.isOpen_opens a)

#print axioms GlobalTotalH2Related.trans
#print axioms globalTotalH2Setoid
#print axioms globalTotalH2_mk_eq_iff
#print axioms globalTotalH2OfCover_refine
end CannasHarness.Smooth.Ch30Chern

