import CannasHarness.CodexAIGCChapter30CircleCechRowContraction
import CannasHarness.CodexAIGCChapter30CircleCompatibleFormsGluing
import CannasHarness.CodexAIGCChapter30CircleFixedCoverSignedClass

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff BigOperators
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]
  {U : ι → Set B}

theorem primitive_of_fixedCoverTotal_boundary
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x : B, ∃ i, x ∈ U i)
    (rho : SmoothPartitionOfUnity ι 𝓘(ℝ,E) B (univ : Set B)) (hsub : rho.IsSubordinate U)
    (β : Form E B 2) (w : TotalOne (E := E) U)
    (hcurv : ∀ i (x : U i), ((totalD1 hU w).curv i).form x = β x)
    (hmixed : ∀ i j (x : ↥(U i ∩ U j)), ((totalD1 hU w).mixed i j).form x = 0)
    (hc : ∀ i j l (x : ↥(triple U i j l)), ((totalD1 hU w).c i j l).form x = 0) :
    ∃ η : Form E B 1, η.IsSmooth ∧ η.exteriorDerivative = β := by
  let h := rowH1 rho hU hsub w.f
  let a : PatchForms (E := E) U 1 := fun i => (w.a i).sub ((h i).d (hU i))
  have hrow (i j : ι) (x : ↥(U i ∩ U j)) :
      (delta0 h i j).form x = (w.f i j).form x := by
    have hh := cechRowHomotopy_one rho hU hsub w.f i j x
    have hz : (rowH2 rho hU hsub (delta1 w.f) i j).form x = 0 := by
      change (∑ᶠ r, rho r x • (delta1 w.f r i j).form x) = 0
      have hzero : (fun r => rho r x • (delta1 w.f r i j).form x) = 0 := by
        funext r
        by_cases hr : rho r x = 0
        · simp [hr]
        · have hxr : (x : B) ∈ U r := hsub r (subset_closure hr)
          have he := hc r i j ⟨x,⟨⟨hxr,x.property.1⟩,x.property.2⟩⟩
          change (delta1 w.f r i j).form x = 0 at he
          simp [he]
      rw [hzero]
      exact finsum_zero
    rw [hz, add_zero] at hh
    exact hh
  have ha : a.Compatible := by
    intro i j x
    have ho := (hU i).inter (hU j)
    have hd := exteriorDerivative_restrict_at ho
      (fun y hy => hrow i j ⟨y,hy⟩) x
    have hδd := exteriorDerivative_cechDeltaZero_at (U := U) (fun l => (h l).form)
      (fun l y => (h l).differentiableAt (hU l) y) i j x
    change ((h j).form - (h i).form).exteriorDerivative x =
      (w.f i j).form.exteriorDerivative x at hd
    rw [hδd] at hd
    have hm := hmixed i j x
    change (w.a j).form x - (w.a i).form x - (w.f i j).form.exteriorDerivative x = 0 at hm
    rw [← hd] at hm
    change (w.a i).form x - (h i).form.exteriorDerivative x =
      (w.a j).form x - (h j).form.exteriorDerivative x
    exact (sub_eq_zero.mp (show
      ((w.a j).form x - (h j).form.exteriorDerivative x) -
        ((w.a i).form x - (h i).form.exteriorDerivative x) = 0 by
      calc
        _ = (w.a j).form x - (w.a i).form x -
          ((h j).form.exteriorDerivative x - (h i).form.exteriorDerivative x) := by abel
        _ = 0 := hm)).symm
  refine ⟨a.glue hcover, a.glue_isSmooth hcover hU ha,
    a.exteriorDerivative_glue_eq_global hcover hU ha β ?_⟩
  intro i x
  change ((w.a i).form - (h i).form.exteriorDerivative).exteriorDerivative x = β x
  rw [exteriorDerivative_sub_at (w.a i).form (h i).form.exteriorDerivative (x : B) ((w.a i).differentiableAt (hU i) x)
    (((h i).d (hU i)).differentiableAt (hU i) x),
    exteriorDerivative_sq_onOpen (h i).form (hU i) (h i).smooth x x.property, sub_zero]
  exact hcurv i x

/-- Equality of the two genuine fixed-cover augmentation classes forces an actual smooth primitive
for the difference of the global closed forms. -/
theorem fixedCoverCurvature_eq_implies_exact_difference
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x : B, ∃ i, x ∈ U i)
    (rho : SmoothPartitionOfUnity ι 𝓘(ℝ,E) B (univ : Set B)) (hsub : rho.IsSubordinate U)
    (β γ : Form E B 2) (hβ : β.IsSmooth) (hγ : γ.IsSmooth)
    (hdβ : β.exteriorDerivative = 0) (hdγ : γ.exteriorDerivative = 0)
    (he : Quotient.mk (totalTwoSetoid (E := E) hU) (curvatureTotal hU β hβ hdβ) =
      Quotient.mk (totalTwoSetoid (E := E) hU) (curvatureTotal hU γ hγ hdγ)) :
    ∃ η : Form E B 1, η.IsSmooth ∧ η.exteriorDerivative = β - γ := by
  have hr : TotalTwo.Rel hU (curvatureTotal hU β hβ hdβ).val
    (curvatureTotal hU γ hγ hdγ).val := Quotient.exact he
  obtain ⟨w, hwc, hwm, hwf⟩ := hr
  refine primitive_of_fixedCoverTotal_boundary hU hcover rho hsub (β - γ) w ?_ ?_ ?_
  · intro i x
    exact (hwc i x).symm
  · intro i j x
    have h := (hwm i j x).symm
    change ((totalD1 hU w).mixed i j).form x = 0 - 0 at h
    simpa only [sub_zero] using h
  · intro i j l x
    have h := (hwf i j l x).symm
    change ((totalD1 hU w).c i j l).form x = 0 - 0 at h
    simpa only [sub_zero] using h

#print axioms primitive_of_fixedCoverTotal_boundary
#print axioms fixedCoverCurvature_eq_implies_exact_difference
end CannasHarness.Smooth.Ch30Chern
