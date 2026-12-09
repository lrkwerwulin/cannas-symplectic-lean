import CannasHarness.CodexAIGCChapter30CircleCechRowContraction
import CannasHarness.CodexAIGCChapter30CircleCompatibleFormsGluing
import CannasHarness.CodexAIGCChapter30CircleOrdinaryCurvatureAugmentation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]

/-- Each degree-two total cocycle is cohomologous on the very same cover to
a globally smooth closed two-form, for an actual subordinate smooth partition. -/
theorem fixedCoverTotalH2_represented_by_closedForm
    (O : PointOpenCover B) (p : SmoothPartitionOfUnity B 𝓘(ℝ,E) B (univ : Set B))
    (hp : p.IsSubordinate O.opens) (q : FixedCoverTotalH2 (E := E) O.isOpen_opens) :
    ∃ (β : Form E B 2) (hs : β.IsSmooth) (hc : β.exteriorDerivative = 0),
      q = Quotient.mk (totalTwoSetoid O.isOpen_opens) (curvatureTotal O.isOpen_opens β hs hc) := by
  induction q using Quotient.inductionOn with
  | h t =>
    let z := t.val
    let U := O.opens
    let hU := O.isOpen_opens
    obtain ⟨h0,h1,h2,h3⟩ := t.property
    let f := rowH2 p hU hp z.c
    have hf (i j k : B) (x : triple U i j k) :
        (delta1 f i j k).form x = (z.c i j k).form x := by
      have he := cechRowHomotopy_two p hU hp z.c i j k x
      have hz := rowWeighted_congr p hp (fun r => (delta2 z.c r i j k).form)
        (fun _ => (0 : Form E B 0)) (V := triple U i j k)
        (fun r y hy => h3 r i j k ⟨y,⟨⟨⟨hy.1,hy.2.1.1⟩,hy.2.1.2⟩,hy.2.2⟩⟩)
        x x.property
      change (rowH3 p hU hp (delta2 z.c) i j k).form x = _ at hz
      have hzero : (rowH3 p hU hp (delta2 z.c) i j k).form x = 0 := by
        simpa using hz
      rw [hzero,add_zero] at he
      exact he
    let a' : PairForms (E := E) U 1 := fun i j =>
      (z.mixed i j).add ((f i j).d ((hU i).inter (hU j)))
    have ha' (i j k : B) (x : triple U i j k) :
        (delta1 a' i j k).form x = 0 := by
      let a (r s : B) := (z.mixed r s).form
      let b (r s : B) := (f r s).form
      have hO : IsOpen (triple U i j k) := ((hU i).inter (hU j)).inter (hU k)
      have hd := exteriorDerivative_restrict_at (A := b j k - b i k + b i j) (H := (z.c i j k).form)
        hO (fun y hy => hf i j k ⟨y,hy⟩) x
      rw [exteriorDerivative_cechDeltaOne_at (U := U) b
        (fun r s y => (f r s).differentiableAt ((hU r).inter (hU s)) y) i j k x] at hd
      have hc := h2 i j k x
      change a j k x - a i k x + a i j x + (z.c i j k).form.exteriorDerivative x = 0 at hc
      change (a j k x + (b j k).exteriorDerivative x) -
        (a i k x + (b i k).exteriorDerivative x) +
        (a i j x + (b i j).exteriorDerivative x) = 0
      rw [← hd] at hc
      exact (show _ = _ from by
        calc
          _ = (a j k x - a i k x + a i j x) + ((b j k).exteriorDerivative x -
              (b i k).exteriorDerivative x + (b i j).exteriorDerivative x) := by abel
          _ = 0 := hc)
    let A := rowH1 p hU hp a'
    have hA (i j : B) (x : ↥(U i ∩ U j)) :
        (delta0 A i j).form x = (a' i j).form x := by
      have he := cechRowHomotopy_one p hU hp a' i j x
      have hz := rowWeighted_congr p hp (fun r => (delta1 a' r i j).form)
        (fun _ => (0 : Form E B 1)) (V := U i ∩ U j)
        (fun r y hy => ha' r i j ⟨y,⟨⟨hy.1,hy.2.1⟩,hy.2.2⟩⟩)
        x x.property
      change (rowH2 p hU hp (delta1 a') i j).form x = _ at hz
      have hzero : (rowH2 p hU hp (delta1 a') i j).form x = 0 := by
        simpa using hz
      rw [hzero,add_zero] at he
      exact he
    let R : PatchForms (E := E) U 2 := fun i => (z.curv i).sub ((A i).d (hU i))
    have hR : R.Compatible := by
      intro i j x
      let v (i : B) := (z.curv i).form
      let a (i : B) := (A i).form
      let b := (z.mixed i j).form
      let c := (f i j).form
      have hO := (hU i).inter (hU j)
      have hd := exteriorDerivative_restrict_at (A := a j - a i) (H := b + c.exteriorDerivative)
        hO (fun y hy => hA i j ⟨y,hy⟩) x
      rw [exteriorDerivative_cechDeltaZero_at (U := U) a
        (fun i y => (A i).differentiableAt (hU i) y) i j x,
        exteriorDerivative_add_at b c.exteriorDerivative (x : B)
          ((z.mixed i j).differentiableAt hO x) (((f i j).d hO).differentiableAt hO x),
        exteriorDerivative_sq_onOpen c hO (f i j).smooth (x : B) x.property,add_zero] at hd
      have hv := h1 i j x
      change v j x - v i x - b.exteriorDerivative x = 0 at hv
      have he : v j x - v i x = (a j).exteriorDerivative x - (a i).exteriorDerivative x :=
        (sub_eq_zero.mp hv).trans hd.symm
      change v i x - (a i).exteriorDerivative x = v j x - (a j).exteriorDerivative x
      calc
        _ = (v j x - (a j).exteriorDerivative x) +
          ((a j).exteriorDerivative x - (a i).exteriorDerivative x - (v j x - v i x)) := by abel
        _ = _ := by rw [← he,sub_self,add_zero]
    have hRc (i : B) (x : U i) : (R i).form.exteriorDerivative x = 0 := by
      change ((z.curv i).form - (A i).form.exteriorDerivative).exteriorDerivative x = 0
      rw [exteriorDerivative_sub_at (z.curv i).form (A i).form.exteriorDerivative (x : B)
        ((z.curv i).differentiableAt (hU i) x) (((A i).d (hU i)).differentiableAt (hU i) x),
        exteriorDerivative_sq_onOpen (A i).form (hU i) (A i).smooth (x : B) x.property]
      exact (sub_zero _).trans (h0 i x)
    let hcover (x : B) : ∃ i, x ∈ U i := ⟨x,O.mem_opens x⟩
    let β := R.glue hcover
    let hs := R.glue_isSmooth hcover hU hR
    let hc := R.glue_exteriorDerivative_zero hcover hU hR hRc
    refine ⟨β,hs,hc,?_⟩
    apply Quotient.sound
    refine ⟨⟨A,f⟩, ?_, ?_, ?_⟩
    · intro i x
      have he := R.glue_eq hcover hR i x.property
      change β x = (z.curv i).form x - (A i).form.exteriorDerivative x at he
      change (z.curv i).form x - β x = (A i).form.exteriorDerivative x
      rw [he]
      abel
    · intro i j x
      have he := hA i j x
      change (A j).form x - (A i).form x = (z.mixed i j).form x + (f i j).form.exteriorDerivative x at he
      change (z.mixed i j).form x - 0 = (A j).form x - (A i).form x - (f i j).form.exteriorDerivative x
      rw [he, sub_zero, add_sub_cancel_right]
    · intro i j k x
      change (z.c i j k).form x - 0 = (delta1 f i j k).form x
      rw [sub_zero,hf i j k x]

#print axioms fixedCoverTotalH2_represented_by_closedForm

theorem fixedCoverTotalH2_in_global_ordinary_image
    (O : PointOpenCover B) (p : SmoothPartitionOfUnity B 𝓘(ℝ,E) B (univ : Set B))
    (hp : p.IsSubordinate O.opens) (q : FixedCoverTotalH2 (E := E) O.isOpen_opens) :
    ∃ x : DeRhamCohomology E B (univ : Set B) 2,
      deRhamH2ToGlobalTotal x = globalTotalH2OfCover O q := by
  obtain ⟨β,hs,hc,hq⟩ := fixedCoverTotalH2_represented_by_closedForm O p hp q
  refine ⟨ordinaryClosedTwoFormClass β hs hc,?_⟩
  rw [deRhamH2ToGlobalTotal_closedTwoForm,hq]
  exact (globalCurvatureTotal_ofCover O β hs hc).symm

#print axioms fixedCoverTotalH2_in_global_ordinary_image

end CannasHarness.Smooth.Ch30Chern

