import CannasHarness.CodexAIGCChapter30CircleCech

/-! Thm 30.8 PDF202:b005–203:b001: pullback of the actual fixed-cover
integer Čech cocycle and class along a specified refinement.
No independence of refinement choice or global Chern class is asserted. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30Chern

section Refine
variable {B ι κ ν : Type*} [TopologicalSpace B]
variable {U : ι → Set B} {V : κ → Set B} {W : ν → Set B}

structure CechRefinement (U : ι → Set B) (V : κ → Set B) where
  index : κ → ι
  subset : ∀ i, V i ⊆ U (index i)

omit [TopologicalSpace B] in
theorem CechRefinement.triple_subset (r : CechRefinement U V) (i j k : κ) :
    triple V i j k ⊆ triple U (r.index i) (r.index j) (r.index k) :=
  fun _ h => ⟨⟨r.subset i h.1.1,r.subset j h.1.2⟩,r.subset k h.2⟩

def CechRefinement.one (r : CechRefinement U V) (a : IntegerCechOne U) : IntegerCechOne V where
  coeff i j := a.coeff (r.index i) (r.index j)
  continuous i j := (a.continuous (r.index i) (r.index j)).mono
    (fun _ h => ⟨r.subset i h.1,r.subset j h.2⟩)

def CechRefinement.two (r : CechRefinement U V) (a : IntegerCechTwo U) : IntegerCechTwo V where
  coeff i j k := a.coeff (r.index i) (r.index j) (r.index k)
  continuous i j k := (a.continuous (r.index i) (r.index j) (r.index k)).mono (r.triple_subset i j k)
  cocycle i j k l x hi hj hk hl :=
    a.cocycle (r.index i) (r.index j) (r.index k) (r.index l) x
      (r.subset i hi) (r.subset j hj) (r.subset k hk) (r.subset l hl)

theorem CechRefinement.coboundary (r : CechRefinement U V) (a c : IntegerCechTwo U)
    (h : FixedCoverCechRelation a c) : FixedCoverCechRelation (r.two a) (r.two c) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨r.one b,fun i j k x hx => ?_⟩
  exact hb (r.index i) (r.index j) (r.index k) x (r.triple_subset i j k hx)

def CechRefinement.classes (r : CechRefinement U V) :
    FixedCoverCechClasses U → FixedCoverCechClasses V :=
  Quotient.map r.two (fun a b h => r.coboundary a b h)

def CechRefinement.id (U : ι → Set B) : CechRefinement U U :=
  ⟨(fun i => i),fun _ => Subset.rfl⟩

def CechRefinement.comp (r : CechRefinement U V) (s : CechRefinement V W) :
    CechRefinement U W :=
  ⟨r.index ∘ s.index,fun i => (s.subset i).trans (r.subset (s.index i))⟩

theorem CechRefinement.classes_id (a : FixedCoverCechClasses U) :
    (CechRefinement.id U).classes a = a := by
  induction a using Quotient.inductionOn with
  | h a => rfl

theorem CechRefinement.classes_comp (r : CechRefinement U V) (s : CechRefinement V W)
    (a : FixedCoverCechClasses U) :
    (r.comp s).classes a = s.classes (r.classes a) := by
  induction a using Quotient.inductionOn with
  | h a => rfl

/-- Overlap equality, not arbitrary values off overlaps, determines the
fixed-cover class. -/
theorem fixedCoverClass_eq_of_overlap_eq (a c : IntegerCechTwo U)
    (h : ∀ i j k x, x ∈ triple U i j k → a.coeff i j k x = c.coeff i j k x) :
    (Quotient.mk (fixedCoverCechSetoid U) a : FixedCoverCechClasses U) = Quotient.mk _ c := by
  apply Quotient.sound
  refine ⟨⟨fun _ _ _ => 0,fun _ _ => continuousOn_const⟩,fun i j k x hx => ?_⟩
  rw [h i j k x hx]
  simp [IntegerCechOne.d]

end Refine

variable {D E F P B ι κ : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D Circle]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace E P]
  [TopologicalSpace B] [ChartedSpace F B]
  {σ : SmoothAction D Circle E P} {π : P → B}
  {C : ι → PrincipalChart (F := F) σ π} {C' : κ → PrincipalChart (F := F) σ π}

theorem principalIntegerCechCocycle_refine_coeff
    (bundle : IsPrincipalBundle (F := F) σ π)
    (r : CechRefinement (chartPatches C) (chartPatches C'))
    (a : RealTransitionLifts C) (a' : RealTransitionLifts C')
    (hr : ∀ i j x, x ∈ (C' i).patch → x ∈ (C' j).patch →
      a'.coeff i j x = a.coeff (r.index i) (r.index j) x)
    (i j k : κ) (x : B) (hx : x ∈ triple (chartPatches C') i j k) :
    (r.two (principalIntegerCechCocycle bundle a)).coeff i j k x =
      (principalIntegerCechCocycle bundle a').coeff i j k x := by
  have he :
      (integerDefect bundle a (r.index i) (r.index j) (r.index k) x : ℝ) =
        (integerDefect bundle a' i j k x : ℝ) := by
    rw [integerDefect_cast bundle a _ _ _ x (r.triple_subset i j k hx),
      integerDefect_cast bundle a' i j k x hx]
    unfold realDefect
    rw [hr j k x hx.1.2 hx.2,hr i k x hx.1.1 hx.2,hr i j x hx.1.1 hx.1.2]
  change integerDefect bundle a (r.index i) (r.index j) (r.index k) x =
    integerDefect bundle a' i j k x
  exact_mod_cast he

/-- If the real lifts on the actual refined principal charts restrict
those on the original charts, the independent fixed-cover class is its
specified refinement pullback; values outside overlaps do not matter. -/
theorem principalFixedCoverClass_refine
    (bundle : IsPrincipalBundle (F := F) σ π)
    (r : CechRefinement (chartPatches C) (chartPatches C'))
    (a : RealTransitionLifts C) (a' : RealTransitionLifts C')
    (hr : ∀ i j x, x ∈ (C' i).patch → x ∈ (C' j).patch →
      a'.coeff i j x = a.coeff (r.index i) (r.index j) x) :
    r.classes (principalFixedCoverClass bundle a) = principalFixedCoverClass bundle a' :=
  fixedCoverClass_eq_of_overlap_eq _ _ (principalIntegerCechCocycle_refine_coeff bundle r a a' hr)

#print axioms CechRefinement.classes_id
#print axioms CechRefinement.classes_comp
#print axioms principalIntegerCechCocycle_refine_coeff
#print axioms principalFixedCoverClass_refine
end CannasHarness.Smooth.Ch30Chern
