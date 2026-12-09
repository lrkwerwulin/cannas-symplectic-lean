import CannasHarness.CodexAIGCChapter30CircleRefinement

/-! Thm 30.8, PDF202:b005–203:b001: actual fixed-cover Čech quotient
pullback is independent of refinement index map to the same target.
No global first Chern class or curvature comparison. -/
set_option autoImplicit false
set_option warningAsError true

namespace CannasHarness.Smooth.Ch30Chern
open Set Topology

variable {B ι κ : Type*} [TopologicalSpace B]
variable {U : ι → Set B} {V : κ → Set B}

namespace CechRefinement

/-- Dual of the oriented prism, restricted to the actual overlaps. -/
def prismOne (r s : CechRefinement U V) (a : IntegerCechTwo U) : IntegerCechOne V where
  coeff i j x := a.coeff (r.index i) (s.index i) (s.index j) x -
    a.coeff (r.index i) (r.index j) (s.index j) x
  continuous i j :=
    ((a.continuous (r.index i) (s.index i) (s.index j)).mono
      (fun _ hx => ⟨⟨r.subset i hx.1, s.subset i hx.1⟩, s.subset j hx.2⟩)).sub
    ((a.continuous (r.index i) (r.index j) (s.index j)).mono
      (fun _ hx => ⟨⟨r.subset i hx.1, r.subset j hx.2⟩, s.subset j hx.2⟩))

/-- On the actual triple overlap, the prism differential is s* − r*. -/
theorem prismOne_d (r s : CechRefinement U V) (a : IntegerCechTwo U)
    (i j k : κ) (x : B) (hx : x ∈ triple V i j k) :
    (s.two a).coeff i j k x - (r.two a).coeff i j k x =
      (r.prismOne s a).d i j k x := by
  obtain ⟨⟨hi, hj⟩, hk⟩ := hx
  have h₁ := a.cocycle (r.index i) (s.index i) (s.index j) (s.index k)
    x (r.subset i hi) (s.subset i hi) (s.subset j hj) (s.subset k hk)
  have h₂ := a.cocycle (r.index i) (r.index j) (s.index j) (s.index k)
    x (r.subset i hi) (r.subset j hj) (s.subset j hj) (s.subset k hk)
  have h₃ := a.cocycle (r.index i) (r.index j) (r.index k) (s.index k)
    x (r.subset i hi) (r.subset j hj) (r.subset k hk) (s.subset k hk)
  simp only [two, IntegerCechOne.d, prismOne]
  omega

theorem two_related_of_same_target (r s : CechRefinement U V) (a : IntegerCechTwo U) :
    FixedCoverCechRelation (s.two a) (r.two a) :=
  ⟨r.prismOne s a, r.prismOne_d s a⟩

/-- Equality of the two actual pullbacks on each quotient class. -/
theorem classes_eq_apply_of_same_target (r s : CechRefinement U V)
    (A : FixedCoverCechClasses U) : r.classes A = s.classes A := by
  induction A using Quotient.inductionOn with
  | h a =>
    change (Quotient.mk (fixedCoverCechSetoid V) (r.two a)) = Quotient.mk _ (s.two a)
    exact (Quotient.sound (r.two_related_of_same_target s a)).symm

theorem classes_eq_of_same_target (r s : CechRefinement U V) :
    r.classes = s.classes :=
  funext (r.classes_eq_apply_of_same_target s)

end CechRefinement

#print axioms CechRefinement.prismOne
#print axioms CechRefinement.prismOne_d
#print axioms CechRefinement.two_related_of_same_target
#print axioms CechRefinement.classes_eq_apply_of_same_target
#print axioms CechRefinement.classes_eq_of_same_target

end CannasHarness.Smooth.Ch30Chern
