import CannasHarness.CodexAIGCUnnumbered15
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! §15.2 in all bidegrees, using the genuine local complex-valued
cotangent forms. No Dolbeault comparison is asserted as an axiom. -/
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 1500000
noncomputable section
open scoped ContDiff Manifold
open Set CategoryTheory CategoryTheory.Abelian TopologicalSpace Opposite

namespace CannasHarness.Smooth

variable {n : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (HolomorphicChartModel n) X]
  [IsManifold 𝓘(ℝ, HolomorphicChartModel n) ∞ X]
  [IsManifold 𝓘(ℂ, HolomorphicChartModel n) ∞ X]
local notation "D" => HolomorphicChartModel n

/-- The real cotangent-form fibers already used by the actual complex forms. -/
abbrev HolomorphicFormFiber (p : ℕ) (x : X) :=
  TangentSpace 𝓘(ℝ, D) x [⋀^Fin p]→L[ℝ] ℂ

/-- Coordinates where the given chart represents points of the given open. -/
def holomorphicFormChartDomain (U : Opens X) (x : X) : Set D :=
  (chartAt D x).target ∩ (chartAt D x).symm ⁻¹' (U : Set X)

private theorem holomorphicFormChartDomain_mono
    {U V : Opens X} (h : U ≤ V) (x : X) :
    holomorphicFormChartDomain (n := n) U x ⊆ holomorphicFormChartDomain (n := n) V x :=
  fun _ hw => ⟨hw.1,h hw.2⟩

/-- In each actual complex chart, a holomorphic cotangent form is complex
linear in each slot, and its coefficient functions are complex smooth.
For fixed complex tangent tuples these are precisely the chart-evaluation
functions; testing all tuples is independent of a choice of basis. -/
def IsHolomorphicFormOn {p : ℕ} (a : ComplexForm D X p) (U : Opens X) : Prop :=
  (∀ x : X, ∀ z ∈ holomorphicFormChartDomain U x,
    ∀ (t : Fin p → D) (i : Fin p) (c : ℂ),
      ComplexForm.inChart a x z (Function.update t i (c • t i)) =
        c * ComplexForm.inChart a x z t) ∧
  ∀ (x : X) (t : Fin p → D),
    ContDiffOn ℂ ∞ (fun z => ComplexForm.inChart a x z t) (holomorphicFormChartDomain U x)

theorem IsHolomorphicFormOn.mono {p : ℕ} {a : ComplexForm D X p} {U V : Opens X}
    (ha : IsHolomorphicFormOn a V) (h : U ≤ V) : IsHolomorphicFormOn a U :=
  ⟨fun x z hz => ha.1 x z (holomorphicFormChartDomain_mono h x hz),
    fun x t => (ha.2 x t).mono (holomorphicFormChartDomain_mono h x)⟩

private theorem holomorphicFormOn_zero (p : ℕ) (U : Opens X) :
    IsHolomorphicFormOn (0 : ComplexForm D X p) U := by
  constructor
  · intros
    change (0 : ℂ) = _ * 0
    simp
  · intro x t
    exact (contDiffOn_const : ContDiffOn ℂ ∞ (fun _ : D => (0 : ℂ)) (holomorphicFormChartDomain U x))

private theorem IsHolomorphicFormOn.add {p : ℕ} {a b : ComplexForm D X p} {U : Opens X}
    (ha : IsHolomorphicFormOn a U) (hb : IsHolomorphicFormOn b U) :
    IsHolomorphicFormOn (a+b) U := by
  constructor
  · intro x z hz t i c
    change ComplexForm.inChart a x z (Function.update t i (c • t i)) +
      ComplexForm.inChart b x z (Function.update t i (c • t i)) =
      c * (ComplexForm.inChart a x z t + ComplexForm.inChart b x z t)
    rw [ha.1 x z hz, hb.1 x z hz, mul_add]
  · intro x t
    exact (ha.2 x t).add (hb.2 x t)

private theorem IsHolomorphicFormOn.smul {p : ℕ} {a : ComplexForm D X p} {U : Opens X}
    (ha : IsHolomorphicFormOn a U) (c : ℂ) : IsHolomorphicFormOn (c • a) U := by
  constructor
  · intro x z hz t i k
    change c * ComplexForm.inChart a x z (Function.update t i (k • t i)) =
      k * (c * ComplexForm.inChart a x z t)
    rw [ha.1 x z hz, mul_left_comm]
  · intro x t
    exact (ha.2 x t).const_smul c

/-- The intrinsic form is represented by a locally holomorphic ambient
form on the given open. Sheafification below only makes this condition local. -/
def holomorphicPFormPrelocal (p : ℕ) :
    TopCat.PrelocalPredicate (X := TopCat.of X) (HolomorphicFormFiber (n := n) p) where
  pred {U} a := ∃ g : ComplexForm D X p, IsHolomorphicFormOn g U ∧ ∀ x : U, a x = g x
  res i _ h := by
    obtain ⟨g,hg,he⟩ := h
    exact ⟨g,hg.mono i.le,fun x => he ⟨x,i.le x.2⟩⟩

def holomorphicPFormSections (p : ℕ) (U : Opens X) :
    Submodule ℂ ((x : U) → HolomorphicFormFiber (n := n) p (x : X)) := by
  let P := holomorphicPFormPrelocal (n := n) (X := X) p
  refine { carrier := {a | P.sheafify.pred a}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }
  · intro a b ha hb
    apply P.sheafify_inductionOn₂' P P (fun a b => a + b) _ ha hb
    intro V W α β hα hβ
    obtain ⟨g,hg,he⟩ := hα
    obtain ⟨k,hk,hf⟩ := hβ
    exact ⟨g+k, (hg.mono inf_le_left).add (hk.mono inf_le_right),
      fun x => congrArg₂ (· + ·) (he ⟨x,x.2.1⟩) (hf ⟨x,x.2.2⟩)⟩
  · apply P.sheafifyOf
    exact ⟨0,holomorphicFormOn_zero p U,fun _ => rfl⟩
  · intro c a ha
    apply P.sheafify_inductionOn' (fun a => c • a) _ ha
    intro V α hα
    obtain ⟨g,hg,he⟩ := hα
    exact ⟨c • g,hg.smul c,fun x => congrArg (c • ·) (he x)⟩

def holomorphicPFormPresheaf (p : ℕ) : TopCat.Presheaf AddCommGrpCat (TopCat.of X) where
  obj U := AddCommGrpCat.of (holomorphicPFormSections (n := n) p U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := fun f => ⟨fun x => f.1 ⟨x,i.unop.le x.2⟩,
        (holomorphicPFormPrelocal (n := n) (X := X) p).sheafify.res i.unop f.1 f.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem holomorphicPFormPresheaf_isSheaf (p : ℕ) :
    (holomorphicPFormPresheaf (n := n) (X := X) p).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).2
  exact TopCat.subpresheafToTypes.isSheaf
    (holomorphicPFormPrelocal (n := n) (X := X) p).sheafify

/-- At degree zero retain the existing literal holomorphic-function sheaf;
in higher degrees use the genuine local cotangent-form construction. -/
def holomorphicFormSheaf (p : ℕ) : TopCat.Sheaf AddCommGrpCat (TopCat.of X) :=
  match p with
  | 0 => holomorphicZeroFormSheaf (n := n)
  | k + 1 => ⟨holomorphicPFormPresheaf (n := n) (k+1), holomorphicPFormPresheaf_isSheaf (k+1)⟩

abbrev holomorphicFormSheafCohomology
    [hExt : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X))] (p q : ℕ) :=
  @CategoryTheory.Sheaf.H (Opens X) _ _ (holomorphicFormSheaf (n := n) (X := X) p)
    (by infer_instance) hExt q

/-- Cannas §15.2, printed p.88: the actual Dolbeault quotient and the actual
Ext-defined sheaf cohomology of holomorphic p-forms, in arbitrary p,q.
This is a statement, not a proof. Its Ab-valued target gives an additive
equivalence, not a separately postulated complex scalar action. -/
def dolbeaultAllBidegreesComparisonStatement
    [hExt : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X))]
    (J : AlmostComplexStructure D X) : Prop :=
  (∀ x y : X, y ∈ (chartAt D x).source →
    ∀ u : TangentSpace 𝓘(ℝ, D) y,
      let de : D →L[ℝ] D := mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) (chartAt D x) y
      de (J.endomorphism y u) = Complex.I • de u) →
    ∀ p q : ℕ,
      letI : HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := hExt
      letI : AddCommGroup (holomorphicFormSheafCohomology (n := n) (X := X) (hExt := hExt) p q) :=
        @CategoryTheory.Abelian.Ext.instAddCommGroup
          (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) _ _ hExt
          ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj
            (AddCommGrpCat.of (ULift.{0} ℤ))) (holomorphicFormSheaf (n := n) (X := X) p) q
      Nonempty (DolbeaultCohomology J p q ≃+
        holomorphicFormSheafCohomology (n := n) (X := X) (hExt := hExt) p q)

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.holomorphicPFormPresheaf_isSheaf
#print axioms CannasHarness.Smooth.dolbeaultAllBidegreesComparisonStatement
