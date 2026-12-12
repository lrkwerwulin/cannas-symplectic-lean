import CannasHarness.CodexAIGCChapter23SliceSmoothInverse
import CannasHarness.CodexAIGCChapter23NativeOrbitConstantRank

/-! Narrow public local submersion chart for the missing constant-rank
fiber bridge. Uses the checked smooth-inverse shrink, not an assumed
constant-rank local graph or a missing historical provider. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28EuclideanSmoothImplicitPatch
open CannasHarness.Smooth.Ch23ProperSlice
variable {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Actual smooth submersion chart on one open neighborhood. It only
constructs the projected-map product; equality of the ORIGINAL map's
fibers is not assumed and is a separate rank argument. -/
theorem exists_actual_smooth_implicit_patch (f : V → W) (x : V)
    (O : Set V) (hO : IsOpen O) (hx : x ∈ O) (hf : ContDiffOn ℝ ∞ f O)
    (hSur : Function.Surjective (fderiv ℝ f x)) :
    let L := fderiv ℝ f x
    ∃ d : OpenPartialHomeomorph V (W × L.ker), x ∈ d.source ∧ d.source ⊆ O ∧
      d x = (f x,0) ∧ (∀ y ∈ d.source, (d y).1 = f y) ∧
      ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target := by
  let L := fderiv ℝ f x
  have hTop : L.range = ⊤ := LinearMap.range_eq_top.mpr hSur
  have hs : HasStrictFDerivAt f L x :=
    ((hf x hx).contDiffAt (hO.mem_nhds hx)).hasStrictFDerivAt (by simp)
  let hc : L.ker.ClosedComplemented := L.ker_closedComplemented_of_finiteDimensional_range
  let P := HasStrictFDerivAt.implicitFunctionDataOfComplemented f L hs hTop hc
  let d₀ := hs.implicitToOpenPartialHomeomorphOfComplemented f L hTop hc
  let d := d₀.restrOpen O hO
  have hdx : x ∈ d.source := ⟨hs.mem_implicitToOpenPartialHomeomorphOfComplemented_source hTop hc,hx⟩
  have hF : ContDiffOn ℝ ∞ d d.source := by
    have hSmooth : ContDiffOn ℝ ∞ (fun y : V ↦ Classical.choose hc (y-x)) O :=
      (Classical.choose hc).contDiff.comp_contDiffOn ((contDiff_id.sub contDiff_const).contDiffOn)
    apply (hf.prodMk hSmooth).mono (fun _ hy ↦ hy.2) |>.congr
    intro y _
    exact hs.implicitToOpenPartialHomeomorphOfComplemented_apply hTop hc y
  let A : V ≃L[ℝ] (W × L.ker) :=
    L.equivProdOfSurjectiveOfIsCompl P.rightDeriv hTop P.range_rightDeriv P.isCompl_ker
  have hA : A.toContinuousLinearMap = mfderiv 𝓘(ℝ,V) 𝓘(ℝ,W × L.ker) d x := by
    rw [mfderiv_eq_fderiv]
    exact P.hasStrictFDerivAt.hasFDerivAt.fderiv.symm
  obtain ⟨e,he,hSub,hEq,heF,heI⟩ := exists_smooth_inverse_shrink d x hdx hF.contMDiffOn A hA
  have hSubO : e.source ⊆ O := fun _ hy ↦ (hSub hy).2
  have hEqx : e x = d x := hEq he
  refine ⟨e,he,hSubO,?_,?_,heF.contDiffOn,heI.contDiffOn⟩
  · rw [hEqx]
    exact hs.implicitToOpenPartialHomeomorphOfComplemented_self hTop hc
  · intro y hy
    rw [hEq hy]
    exact hs.implicitToOpenPartialHomeomorphOfComplemented_fst hTop hc y

end CannasHarness.Chapter28EuclideanSmoothImplicitPatch
