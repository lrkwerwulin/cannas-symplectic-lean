import CannasHarness.Chapter10GrayNativeAtlasRepair

/-! # Native smoothness and closedness of an exact two-form
This is the real atlas-level d²=0 calculation needed for original
Cannas Proposition11.2. It uses the actual one-form exterior derivative,
not an abstract de Rham complex or a supplied closedness certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11NativeExactOneForm
open Ch10GrayNativeAtlasRepair
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual native exterior derivative of a smooth one-form is smooth. -/
theorem oneFormExterior_smooth (α : Form E M 1) (hα : α.IsSmooth) :
    α.exteriorDerivative.IsSmooth := by
  intro p
  let e := chartAt E p
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (α.inChart p)) e.target :=
    (hα p).fderiv_of_isOpen e.open_target (by simp)
  have hs0 := (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ E ℝ).contDiff.comp_contDiffOn hd
  have hs : ContDiffOn ℝ ∞ (extDeriv (α.inChart p)) e.target :=
    hs0.congr (fun y _ =>
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply (fderiv ℝ (α.inChart p) y)).symm)
  exact hs.congr (fun y hy => (inChart_exteriorDerivative α hα p hy).symm)

/-- d²=0 for the actual intrinsic derivative, on every open atlas target. -/
theorem oneFormExterior_closed (α : Form E M 1) (hα : α.IsSmooth) :
    α.exteriorDerivative.IsClosed := by
  intro p y hy
  let e := chartAt E p
  have hEq : EqOn (α.exteriorDerivative.inChart p)
      (extDerivWithin (α.inChart p) e.target) e.target := by
    intro z hz
    have he : extDerivWithin (α.inChart p) e.target z = extDeriv (α.inChart p) z := by
      unfold extDerivWithin extDeriv
      rw [fderivWithin_of_isOpen e.open_target hz]
    exact (inChart_exteriorDerivative α hα p hz).symm.trans he.symm
  rw [extDerivWithin_congr' hEq hy]
  apply extDerivWithin_extDerivWithin_apply (hα p y hy) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top) e.open_target.uniqueDiffOn ?_ hy
  apply subset_closure
  rwa [e.open_target.interior_eq]

end CannasHarness.Smooth.Ch11NativeExactOneForm
