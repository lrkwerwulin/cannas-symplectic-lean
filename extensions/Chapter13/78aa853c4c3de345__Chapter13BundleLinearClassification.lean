import CannasHarness.CodexAIGCChapter01LinearClassification
import CannasHarness.Chapter13FormPullbackSmooth

/-! # The exact accepted linear classification in native continuous tensor form
Only a bridge to the arbitrary bundle model is new; the standard-basis
classification itself is reused unchanged from its recovered exact source. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CannasHarness.Smooth.Ch13BundleLinearClassification
open Ch13RawTwoFormPairing Ch13FormPullbackSmooth
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem twoForm_isAlt (w : TwoForm F) : (asBilinear w).IsAlt := by
  intro u
  rw [asBilinear_apply]
  have h := twoForm_swap w u u
  linarith

omit [FiniteDimensional ℝ F] in
theorem twoForm_nondegenerate (w : TwoForm F)
    (hN : ∀ u : F, (∀ v : F, w ![u,v] = 0) → u = 0) : (asBilinear w).Nondegenerate := by
  constructor
  · intro u hu
    exact hN u (fun v => (asBilinear_apply w u v).symm.trans (hu v))
  · intro u hu
    apply hN u
    intro v
    have hv := hu v
    rw [asBilinear_apply] at hv
    have hs := twoForm_swap w u v
    linarith

/-- All model fibers of this fixed dimension use one common standard form,
without choosing a global smooth basis or an isomorphism as a hypothesis. -/
theorem exists_symplecticEquiv (std w : TwoForm F)
    (hstd : ∀ u : F, (∀ v : F, std ![u,v] = 0) → u = 0)
    (hw : ∀ u : F, (∀ v : F, w ![u,v] = 0) → u = 0) :
    ∃ C : F ≃L[ℝ] F, w.compContinuousLinearMap C.toContinuousLinearMap = std := by
  have hc := CannasHarness.Linear.symplecticLinearClassification (asBilinear std) (asBilinear w)
    (twoForm_isAlt std) (twoForm_nondegenerate std hstd) (twoForm_isAlt w) (twoForm_nondegenerate w hw)
  obtain ⟨e⟩ := hc.mpr rfl
  let C : F ≃L[ℝ] F := e.toLinearEquiv.toContinuousLinearEquiv
  refine ⟨C,?_⟩
  apply ContinuousAlternatingMap.ext
  intro z
  have hz : z = ![z 0,z 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hz,pullback_eval]
  have he := e.map_app' (z 0) (z 1)
  rw [asBilinear_apply,asBilinear_apply] at he
  exact he

end CannasHarness.Smooth.Ch13BundleLinearClassification
