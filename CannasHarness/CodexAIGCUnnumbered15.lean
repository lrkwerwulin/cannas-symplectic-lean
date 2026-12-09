import CannasHarness.CodexAIGCDolbeault
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open CategoryTheory TopologicalSpace Opposite

namespace CannasHarness.Smooth

abbrev HolomorphicChartModel (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {n : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (HolomorphicChartModel n) X]
  [IsManifold 𝓘(ℂ, HolomorphicChartModel n) ∞ X]

/-- An open section is tested by locally extending it to an ambient function
and checking the complex manifold derivative on that open. -/
def holomorphicZeroFormPrelocal :
    TopCat.PrelocalPredicate (X := TopCat.of X) (fun _ ↦ ℂ) where
  pred {U} f := ∃ g : X → ℂ, ContMDiffOn 𝓘(ℂ, HolomorphicChartModel n) 𝓘(ℂ, ℂ) ∞ g U ∧
    ∀ x : U, f x = g x
  res i _ h := by
    obtain ⟨g, hg, hfg⟩ := h
    exact ⟨g, hg.mono i.le, fun x ↦ hfg ⟨x, i.le x.2⟩⟩

/-- Actual locally holomorphic functions, as a subset of functions on an open. -/
def holomorphicZeroFormSections (U : Opens X) : Submodule ℂ (U → ℂ) := by
  let P := holomorphicZeroFormPrelocal (n := n) (X := X)
  refine { carrier := {f | P.sheafify.pred f}, zero_mem' := ?_,
           add_mem' := ?_, smul_mem' := ?_ }
  · intro f g hf hg
    apply P.sheafify_inductionOn₂' P P (fun a b ↦ a + b) _ hf hg
    intro V W a b ha hb
    obtain ⟨α, hα, hfa⟩ := ha
    obtain ⟨β, hβ, hgb⟩ := hb
    refine ⟨fun x ↦ α x + β x, (hα.mono inf_le_left).add (hβ.mono inf_le_right), ?_⟩
    intro x
    exact congrArg₂ (· + ·) (hfa ⟨x, x.2.1⟩) (hgb ⟨x, x.2.2⟩)
  · apply P.sheafifyOf
    exact ⟨fun _ ↦ 0, contMDiffOn_const, fun _ ↦ rfl⟩
  · intro c f hf
    apply P.sheafify_inductionOn' (fun a ↦ c • a) _ hf
    intro V a ha
    obtain ⟨α, hα, hfa⟩ := ha
    let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ c
    exact ⟨L ∘ α, L.contMDiff.comp_contMDiffOn hα, fun x ↦ congrArg L (hfa x)⟩

/-- The actual restriction presheaf of abelian groups, before imposing gluing. -/
def holomorphicZeroFormPresheaf : TopCat.Presheaf AddCommGrpCat (TopCat.of X) where
  obj U := AddCommGrpCat.of (holomorphicZeroFormSections (n := n) U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := fun f ↦ ⟨fun x ↦ f.1 ⟨x, i.unop.le x.2⟩,
        (holomorphicZeroFormPrelocal (n := n) (X := X)).sheafify.res i.unop f.1 f.2⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Gluing is the local-predicate sheaf argument for the literal functions. -/
theorem holomorphicZeroFormPresheaf_isSheaf :
    (holomorphicZeroFormPresheaf (n := n) (X := X)).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).2
  exact TopCat.subpresheafToTypes.isSheaf (holomorphicZeroFormPrelocal (n := n) (X := X)).sheafify

/-- The genuine holomorphic function sheaf, with its underlying additive structure. -/
def holomorphicZeroFormSheaf : TopCat.Sheaf AddCommGrpCat (TopCat.of X) :=
  ⟨holomorphicZeroFormPresheaf (n := n) (X := X), holomorphicZeroFormPresheaf_isSheaf⟩

open CategoryTheory.Abelian

/-- Actual additive sheaf cohomology of the sheaf of holomorphic functions. -/
abbrev holomorphicZeroFormSheafCohomology
    [hExt : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X))] (q : ℕ) :=
  @CategoryTheory.Sheaf.H (Opens X) _ _ (holomorphicZeroFormSheaf (n := n) (X := X)) (by infer_instance) hExt q

/-- Global holomorphic functions, using the complex-smooth structure on X. -/
def globalHolomorphicFunctions : Submodule ℂ (X → ℂ) where
  carrier := {f | ContMDiff 𝓘(ℂ, HolomorphicChartModel n) 𝓘(ℂ, ℂ) ∞ f}
  zero_mem' := contMDiff_const
  add_mem' hf hg := hf.add hg
  smul_mem' c f hf := by
    let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ c
    exact L.contMDiff.comp hf

/-- Printed p. 88, Dolbeault comparison restricted to holomorphic zero-forms.
This version records a bijection on the underlying groups, not the linear
canonical comparison; the sheaf on the right is the actual sheaf of local
holomorphic functions above. -/
def dolbeaultHolomorphicFunctionsComparisonStatement
    [IsManifold 𝓘(ℝ, HolomorphicChartModel n) ∞ X]
    [hExt : HasExt.{0} (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X))]
    (J : AlmostComplexStructure (HolomorphicChartModel n) X) : Prop :=
  (∀ p q : X, q ∈ (chartAt (HolomorphicChartModel n) p).source →
    ∀ u : TangentSpace 𝓘(ℝ, HolomorphicChartModel n) q,
      let de : HolomorphicChartModel n →L[ℝ] HolomorphicChartModel n := mfderiv 𝓘(ℝ, HolomorphicChartModel n) 𝓘(ℝ, HolomorphicChartModel n)
        (chartAt (HolomorphicChartModel n) p) q
      de (J.endomorphism q u) = Complex.I • de u) →
    ∀ q : ℕ, Nonempty (DolbeaultCohomology J 0 q ≃
      holomorphicZeroFormSheafCohomology (n := n) (X := X) (hExt := hExt) q)

#print axioms holomorphicZeroFormPresheaf_isSheaf
#print axioms holomorphicZeroFormSheafCohomology

end CannasHarness.Smooth
