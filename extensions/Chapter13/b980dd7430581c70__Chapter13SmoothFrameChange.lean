import CannasHarness.Chapter13ActualFrameChange

/-! # The constructed local frame is smooth relative to the original atlas
The actual new trivialization comes from Chapter13ActualFrameChange.
Both directions of every native atlas transition are computed and proved
smooth; membership in a saturated atlas is not assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch13SmoothFrameChange
open Ch13Bundle Ch13SymplecticAtlasToForm Ch13ActualFrameChange
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
variable (B : M → Type*) [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)]
  [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]
local notation "IE" => 𝓘(ℝ,E)

def changedChart (a : M) (U : Set M) (hU : IsOpen U)
    (hsub : U ⊆ (trivializationAt F B a).baseSet) (A : M → F ≃L[ℝ] F)
    (hA : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (fun x => (A x : F →L[ℝ] F)) U)
    (hAi : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (fun x => ((A x).symm : F →L[ℝ] F)) U) : Trivialization F (π F B) :=
  changeFrame B a U hU hsub A hA.continuousOn hAi.continuousOn
instance changedChart_linear (a : M) (U : Set M) (hU : IsOpen U)
    (hsub : U ⊆ (trivializationAt F B a).baseSet) (A : M → F ≃L[ℝ] F)
    (hA : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (fun x => (A x : F →L[ℝ] F)) U)
    (hAi : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (fun x => ((A x).symm : F →L[ℝ] F)) U) : (changedChart B a U hU hsub A hA hAi).IsLinear ℝ := by
  unfold changedChart
  exact changeFrame_linear B a U hU hsub A hA.continuousOn hAi.continuousOn

omit [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)] in
theorem toAtlas_eq (a : M) (U : Set M) (hU : IsOpen U)
    (hsub : U ⊆ (trivializationAt F B a).baseSet) (A : M → F ≃L[ℝ] F)
    (hA : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (fun x => (A x : F →L[ℝ] F)) U)
    (hAi : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (fun x => ((A x).symm : F →L[ℝ] F)) U) (b x : M) (hxU : x ∈ U) (hxb : x ∈ (trivializationAt F B b).baseSet) :
    ((changedChart B a U hU hsub A hA hAi).coordChangeL ℝ (trivializationAt F B b) x : F →L[ℝ] F) =
      ((trivializationAt F B a).coordChangeL ℝ (trivializationAt F B b) x : F →L[ℝ] F).comp
        ((A x).symm : F →L[ℝ] F) := by
  apply ContinuousLinearMap.ext
  intro u
  change (changedChart B a U hU hsub A hA hAi).coordChangeL ℝ (trivializationAt F B b) x u =
    (trivializationAt F B a).coordChangeL ℝ (trivializationAt F B b) x ((A x).symm u)
  rw [coordChange_eval B _ _ x ⟨hxU,hxb⟩]
  change (trivializationAt F B b).continuousLinearMapAt ℝ x
    ((changeFrame B a U hU hsub A hA.continuousOn hAi.continuousOn).symmL ℝ x u) = _
  rw [changeFrame_inverse B a U hU hsub A hA.continuousOn hAi.continuousOn x hxU]
  exact (coordChange_eval B _ _ x ⟨hsub hxU,hxb⟩ _).symm

omit [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)] in
theorem fromAtlas_eq (a : M) (U : Set M) (hU : IsOpen U)
    (hsub : U ⊆ (trivializationAt F B a).baseSet) (A : M → F ≃L[ℝ] F)
    (hA : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (fun x => (A x : F →L[ℝ] F)) U)
    (hAi : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (fun x => ((A x).symm : F →L[ℝ] F)) U) (b x : M) (hxb : x ∈ (trivializationAt F B b).baseSet) (hxU : x ∈ U) :
    ((trivializationAt F B b).coordChangeL ℝ (changedChart B a U hU hsub A hA hAi) x : F →L[ℝ] F) =
      (A x : F →L[ℝ] F).comp
        ((trivializationAt F B b).coordChangeL ℝ (trivializationAt F B a) x : F →L[ℝ] F) := by
  apply ContinuousLinearMap.ext
  intro u
  change (trivializationAt F B b).coordChangeL ℝ (changedChart B a U hU hsub A hA hAi) x u =
    A x ((trivializationAt F B b).coordChangeL ℝ (trivializationAt F B a) x u)
  rw [coordChange_eval B _ _ x ⟨hxb,hxU⟩]
  change (changeFrame B a U hU hsub A hA.continuousOn hAi.continuousOn).continuousLinearMapAt ℝ x
    ((trivializationAt F B b).symmL ℝ x u) = _
  rw [changeFrame_forward B a U hU hsub A hA.continuousOn hAi.continuousOn x hxU]
  rw [coordChange_eval B _ _ x ⟨hxb,hsub hxU⟩]

/-- An actual smooth frame, constructed rather than supplied as a provider. -/
def smoothFrame (a : M) (U : Set M) (hU : IsOpen U)
    (hsub : U ⊆ (trivializationAt F B a).baseSet) (A : M → F ≃L[ℝ] F)
    (hA : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (fun x => (A x : F →L[ℝ] F)) U)
    (hAi : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (fun x => ((A x).symm : F →L[ℝ] F)) U) : SmoothBundleFrame (E := E) (F := F) B where
  chart := changedChart B a U hU hsub A hA hAi
  linear := inferInstance
  toAtlas := by
    intro b
    have hC := contMDiffOn_coordChangeL (IB := IE) (trivializationAt F B a) (trivializationAt F B b) (n := ∞)
    have hCm := hC.mono (fun x (hx : x ∈ U ∩ (trivializationAt F B b).baseSet) => ⟨hsub hx.1,hx.2⟩)
    exact (hCm.clm_comp (hAi.mono inter_subset_left)).congr
      (fun x hx => toAtlas_eq B a U hU hsub A hA hAi b x hx.1 hx.2)
  fromAtlas := by
    intro b
    have hC := contMDiffOn_coordChangeL (IB := IE) (trivializationAt F B b) (trivializationAt F B a) (n := ∞)
    have hCm := hC.mono (fun x (hx : x ∈ (trivializationAt F B b).baseSet ∩ U) => ⟨hx.1,hsub hx.2⟩)
    exact ((hA.mono inter_subset_right).clm_comp hCm).congr
      (fun x hx => fromAtlas_eq B a U hU hsub A hA hAi b x hx.1 hx.2)

end CannasHarness.Smooth.Ch13SmoothFrameChange
