import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Complex.Circle

/-! A native, positive-dimensional symplectic manifold with two disjoint
components. No supplied topology, chart, or symplectic-form assumptions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27DisconnectedRefutation

abbrev Planes := ℂ ⊕ ℂ

def planeAreaBilinear : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM

theorem planeAreaBilinear_eval (u v : ℂ) :
    planeAreaBilinear u v = u.re*v.im-u.im*v.re := rfl

def planeArea : ℂ [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := planeAreaBilinear (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i <;> simp
  map_update_smul' v i a x := by
    fin_cases i <;> simp [planeAreaBilinear_eval,Complex.mul_re,Complex.mul_im] <;> ring
  map_eq_zero_of_eq' v i j he hne := by
    fin_cases i <;> fin_cases j
    · exact False.elim (hne rfl)
    · change v 0=v 1 at he
      rw [he, planeAreaBilinear_eval, mul_comm (v 1).re (v 1).im, sub_self]
    · change v 1=v 0 at he
      rw [he, planeAreaBilinear_eval, mul_comm (v 0).re (v 0).im, sub_self]
    · exact False.elim (hne rfl)
  cont := (planeAreaBilinear.continuous.comp (continuous_apply 0)).clm_apply (continuous_apply 1)

theorem planeArea_eval (v : Fin 2 → ℂ) :
    planeArea v = (v 0).re*(v 1).im-(v 0).im*(v 1).re := rfl

/-- The actual inverse charts are exactly the open coproduct inclusions. -/
theorem plane_chart_symm_inl (z : ℂ) :
    ((chartAt ℂ (Sum.inl z : Planes)).symm : ℂ → Planes) = Sum.inl := by
  rw [ChartedSpace.sum_chartAt_inl, OpenPartialHomeomorph.lift_openEmbedding_symm,
    chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
  rfl

theorem plane_chart_symm_inr (z : ℂ) :
    ((chartAt ℂ (Sum.inr z : Planes)).symm : ℂ → Planes) = Sum.inr := by
  rw [ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_symm,
    chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
  rfl

def planesForm : Form ℂ Planes 2 := fun _ ↦ planeArea

theorem planesForm_chart (z : Planes) : Form.inChart planesForm z = fun _ ↦ planeArea := by
  funext x
  have hD : (show ℂ →L[ℝ] ℂ from
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (chartAt ℂ z).symm x)=ContinuousLinearMap.id ℝ ℂ := by
    cases z with
    | inl u =>
      rw [plane_chart_symm_inl]
      exact mfderiv_sumInl (p := (Sum.inl x : Planes)) (q := x) (M' := ℂ)
    | inr u =>
      rw [plane_chart_symm_inr]
      exact mfderiv_sumInr (q' := x) (M := ℂ)
  change planeArea.compContinuousLinearMap
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (chartAt ℂ z).symm x)=planeArea
  rw [hD]
  ext v
  rfl

theorem planesForm_smooth : Form.IsSmooth planesForm := by
  intro p
  rw [planesForm_chart]
  exact contDiffOn_const

theorem planesForm_closed : Form.IsClosed planesForm := by
  intro p y _hy
  rw [planesForm_chart]
  unfold extDerivWithin
  rw [fderivWithin_const_apply, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  exact map_zero _

theorem planesForm_eval (p : Planes) (u v : ℂ) :
    Form.eval₂ planesForm p u v=u.re*v.im-u.im*v.re := rfl

theorem planesForm_nondegenerate : Form.IsNondegenerate planesForm := by
  intro p u hu
  change ℂ at u
  have hz : Complex.normSq u=0 := by
    have h := hu (Complex.I*u)
    rw [planesForm_eval] at h
    simpa [Complex.mul_re, Complex.mul_im, Complex.normSq_apply, sub_neg_eq_add] using h
  exact Complex.normSq_eq_zero.mp hz

/-- True standard positive area on each actual complex-plane component. -/
def planesSymplectic : SymplecticForm ℂ Planes :=
  ⟨planesForm, planesForm_smooth, planesForm_closed, planesForm_nondegenerate⟩

#print axioms planesForm_chart
#print axioms planesForm_smooth
#print axioms planesForm_closed
#print axioms planesForm_nondegenerate
#print axioms planesSymplectic
end CannasHarness.Smooth.Ch27DisconnectedRefutation
