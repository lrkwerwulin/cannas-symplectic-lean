import CannasHarness.CodexAIGCChapter30CircleGaugeRefinement

/-! Local existence of actual period-one gauge logs on a common
principal-chart refinement. No simultaneous transition lifts on all
double overlaps, and no global first Chern class. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology

namespace CannasHarness.Smooth.Ch30Chern

/-- A continuous circle-valued function on an open set admits a continuous
period-one logarithm after shrinking about any chosen point. -/
theorem exists_periodOneLog_on_open_refinement {B : Type*} [TopologicalSpace B]
    {U : Set B} (hU : IsOpen U) (u : B → Circle) (hu : ContinuousOn u U)
    {x : B} (hx : x ∈ U) :
    ∃ W : Set B, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ f : B → ℝ, ContinuousOn f W ∧
        ∀ y ∈ W, Circle.exp (2*Real.pi*f y) = u y := by
  let v : B → Circle := fun y => u y * (u x)⁻¹
  let vC : B → ℂ := fun y => (v y : ℂ)
  have hv : ContinuousOn v U := hu.mul continuousOn_const
  have hvC : ContinuousOn vC U := continuous_subtype_val.comp_continuousOn hv
  let W := U ∩ vC ⁻¹' Complex.slitPlane
  have hWo : IsOpen W := hvC.isOpen_inter_preimage hU Complex.isOpen_slitPlane
  have hxW : x ∈ W := ⟨hx, by simp [vC, v]⟩
  refine ⟨W,hWo,hxW,inter_subset_left,?_⟩
  let f : B → ℝ := fun y => (Complex.arg (vC y) + Complex.arg (u x : ℂ)) / (2*Real.pi)
  refine ⟨f, ?_, ?_⟩
  · exact ((Complex.continuousOn_arg.comp (hvC.mono inter_subset_left) (fun _ hy => hy.2)).add
      continuousOn_const).div_const _
  · intro y _
    have hpi : (2:ℝ)*Real.pi ≠ 0 := by positivity
    change Circle.exp (2*Real.pi*((Complex.arg (vC y) + Complex.arg (u x : ℂ)) /
      (2*Real.pi))) = u y
    rw [mul_div_cancel₀ _ hpi, Circle.exp_add]
    change Circle.exp (Complex.arg (v y : ℂ)) * Circle.exp (Complex.arg (u x : ℂ)) = u y
    rw [Circle.exp_arg, Circle.exp_arg]
    exact inv_mul_cancel_right (u y) (u x)

variable {D E F P B ι κ : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D Circle]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace E P]
  [TopologicalSpace B] [ChartedSpace F B]
  {σ : SmoothAction D Circle E P} {π : P → B}
  {C : ι → PrincipalChart (F := F) σ π} {C' : κ → PrincipalChart (F := F) σ π}

/-- Any two covers by actual principal charts admit a common open
refinement with actual continuous logs for the section-change gauges. -/
theorem exists_commonRefinement_realGaugeLifts
    (hC : ∀ x : B, ∃ i, x ∈ (C i).patch)
    (hC' : ∀ x : B, ∃ j, x ∈ (C' j).patch) :
    ∃ W : B → Set B, (∀ x, IsOpen (W x) ∧ x ∈ W x) ∧
      ∃ (r : CechRefinement (chartPatches C) W) (s : CechRefinement (chartPatches C') W),
        Nonempty (RealGaugeLifts r s) := by
  classical
  choose i hi using hC
  choose j hj using hC'
  have hl (x : B) :=
    exists_periodOneLog_on_open_refinement ((C (i x)).open_patch.inter (C' (j x)).open_patch)
      (transition (C (i x)) (C' (j x)))
      (transition_contMDiffOn (C (i x)) (C' (j x))).continuousOn (show
        x ∈ (C (i x)).patch ∩ (C' (j x)).patch from ⟨hi x,hj x⟩)
  choose W hWo hxW hW f hf he using hl
  let r : CechRefinement (chartPatches C) W := ⟨i, fun x _ h => (hW x h).1⟩
  let s : CechRefinement (chartPatches C') W := ⟨j, fun x _ h => (hW x h).2⟩
  exact ⟨W, fun x => ⟨hWo x,hxW x⟩,r,s,⟨⟨f,hf,he⟩⟩⟩

/-- For any two lifted principal-chart cocycles, a common open refinement
identifies their classes without assuming that gauge logs exist globally. -/
theorem exists_commonRefinement_gaugeClass_eq
    (h : IsPrincipalBundle (F := F) σ π)
    (hC : ∀ x : B, ∃ i, x ∈ (C i).patch)
    (hC' : ∀ x : B, ∃ j, x ∈ (C' j).patch)
    (f : RealTransitionLifts C) (f' : RealTransitionLifts C') :
    ∃ W : B → Set B, (∀ x, IsOpen (W x) ∧ x ∈ W x) ∧
      ∃ (r : CechRefinement (chartPatches C) W) (s : CechRefinement (chartPatches C') W),
        s.classes (principalFixedCoverClass h f') = r.classes (principalFixedCoverClass h f) := by
  obtain ⟨W, hW, r, s, ⟨g⟩⟩ := exists_commonRefinement_realGaugeLifts hC hC'
  exact ⟨W, hW, r, s, principalFixedCoverClass_gauge_eq r s h f f' g⟩

#print axioms exists_commonRefinement_gaugeClass_eq
#print axioms exists_periodOneLog_on_open_refinement
#print axioms exists_commonRefinement_realGaugeLifts

end CannasHarness.Smooth.Ch30Chern
