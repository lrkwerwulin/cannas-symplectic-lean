import CannasHarness.CodexAIGCChapter27CriticalChartTransport

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {E F P X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [TopologicalSpace X]

/-- A single actual chart section through any chosen point on the zero normal section. -/
theorem CriticalChart.exists_continuous_section {h : X → ℝ} {U : Opens X} {rp rm c : ℝ}
    (A : CriticalChart (E := E) (F := F) (P := P) h U rp rm c) (p : P)
    (hrp : 0 < rp) (hrm : 0 < rm) :
    ∃ s : (modelHeightDomain (E := E) (F := F) rp rm) → (U : Set X),
      Continuous s ∧ (∀ t, h (s t) = c + t.val) ∧
        ∀ t, t.val = 0 → (A.coord (s t)).1 = p ∧ (A.coord (s t)).2.val = 0 := by
  obtain ⟨g,hg,hg0,hmem⟩ := exists_continuous_modelHeightDomain_section (E := E) (F := F) hrp hrm
  let D := modelHeightDomain (E := E) (F := F) rp rm
  let u : D → normalBox (E := E) (F := F) rp rm := fun t ↦
    ⟨g t.val,boxSlice_subset_normalBox rp rm t.val (hmem t.val t.property)⟩
  have hu : Continuous u := (hg.comp continuous_subtype_val).subtype_mk _
  let s : D → (U : Set X) := fun t ↦ A.coord.symm (p,u t)
  have hs : Continuous s := A.coord.symm.continuous.comp (continuous_const.prodMk hu)
  have hcoords (t : D) : A.coord (s t) = (p,u t) := A.coord.apply_symm_apply _
  refine ⟨s,hs,?_,?_⟩
  · intro t
    rw [A.height_eq (s t),hcoords t]
    exact congrArg (fun z : ℝ ↦ c + z) (hmem t.val t.property).2.2
  · intro t ht
    rw [hcoords t]
    exact ⟨rfl,show g t.val = 0 by rw [ht,hg0]⟩

end CannasHarness.Smooth.Ch27QuadraticSlice
