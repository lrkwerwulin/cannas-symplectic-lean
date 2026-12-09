import CannasHarness.CodexAIGCChapter30CircleCurvatureLocalSmoothness

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B]
variable {U : ι → Set B} {k : ℕ}

/-- Genuine compatibility in the common dependent fiber at each overlap point. -/
def PatchForms.Compatible (a : PatchForms (E := E) U k) : Prop :=
  ∀ i j (x : ↥(U i ∩ U j)), (a i).form x = (a j).form x

/-- Glue by choosing an index at each base point, without identifying
distinct tangent fibers or making the chosen index locally constant. -/
def PatchForms.glue (a : PatchForms (E := E) U k)
    (hcover : ∀ x : B, ∃ i, x ∈ U i) : Form E B k :=
  fun x => (a (Classical.choose (hcover x))).form x

theorem PatchForms.glue_eq (a : PatchForms (E := E) U k)
    (hcover : ∀ x : B, ∃ i, x ∈ U i) (ha : a.Compatible)
    (i : ι) {x : B} (hx : x ∈ U i) :
    a.glue hcover x = (a i).form x :=
  ha (Classical.choose (hcover x)) i ⟨x,Classical.choose_spec (hcover x),hx⟩

theorem PatchForms.glue_unique (a : PatchForms (E := E) U k)
    (hcover : ∀ x : B, ∃ i, x ∈ U i) (A : Form E B k)
    (hA : ∀ i (x : U i), A x = (a i).form x) :
    A = a.glue hcover := by
  funext x
  exact hA (Classical.choose (hcover x)) ⟨x,Classical.choose_spec (hcover x)⟩

theorem PatchForms.glue_isSmooth (a : PatchForms (E := E) U k)
    (hcover : ∀ x : B, ∃ i, x ∈ U i) (hU : ∀ i, IsOpen (U i)) (ha : a.Compatible) :
    (a.glue hcover).IsSmooth := by
  apply form_isSmooth_of_open_germ
  intro x
  obtain ⟨i,hi⟩ := hcover x
  exact ⟨U i,(a i).form,hU i,hi,(a i).smooth,fun _ hy => a.glue_eq hcover ha i hy⟩

theorem PatchForms.exteriorDerivative_glue_eq (a : PatchForms (E := E) U k)
    (hcover : ∀ x : B, ∃ i, x ∈ U i) (hU : ∀ i, IsOpen (U i)) (ha : a.Compatible)
    (i : ι) (x : U i) :
    (a.glue hcover).exteriorDerivative x = (a i).form.exteriorDerivative x :=
  exteriorDerivative_restrict_at (hU i) (fun _ hy => a.glue_eq hcover ha i hy) x

/-- A family of compatible smooth local primitives gives an actual global primitive. -/
theorem PatchForms.exteriorDerivative_glue_eq_global (a : PatchForms (E := E) U k)
    (hcover : ∀ x : B, ∃ i, x ∈ U i) (hU : ∀ i, IsOpen (U i)) (ha : a.Compatible)
    (β : Form E B (k+1)) (hβ : ∀ i (x : U i), (a i).form.exteriorDerivative x = β x) :
    (a.glue hcover).exteriorDerivative = β := by
  funext y
  obtain ⟨i,hi⟩ := hcover y
  exact (a.exteriorDerivative_glue_eq hcover hU ha i ⟨y,hi⟩).trans (hβ i ⟨y,hi⟩)

theorem PatchForms.glue_exteriorDerivative_zero (a : PatchForms (E := E) U k)
    (hcover : ∀ x : B, ∃ i, x ∈ U i) (hU : ∀ i, IsOpen (U i)) (ha : a.Compatible)
    (hc : ∀ i (x : U i), (a i).form.exteriorDerivative x = 0) :
    (a.glue hcover).exteriorDerivative = 0 :=
  a.exteriorDerivative_glue_eq_global hcover hU ha 0 hc

#print axioms PatchForms.glue_eq
#print axioms PatchForms.glue_unique
#print axioms PatchForms.glue_isSmooth
#print axioms PatchForms.exteriorDerivative_glue_eq
#print axioms PatchForms.exteriorDerivative_glue_eq_global
#print axioms PatchForms.glue_exteriorDerivative_zero
end CannasHarness.Smooth.Ch30Chern

