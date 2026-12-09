import CannasHarness.CannasSix.Ch18.LieFieldGeometry
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! The actual smooth chart representatives of two genuine tangent
fields with zero native Lie bracket satisfy the signed real coordinate
commutation identity. This is exactly the analytically meaningful
input for comparison with the derivative of the signed Picard map. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

noncomputable section
open Set Function Filter Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch18ChartBracket

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)

/-- Real value of the original field under the genuine chart derivative. -/
def coordinateField (X : (x : M) → TangentSpace IE x) (p : M) (y : E) : E :=
  let e := chartAt E p
  mfderiv IE IE e (e.symm y) (X (e.symm y))

private theorem pullback_eq_coordinateField
    (X : (x : M) → TangentSpace IE x) (p : M) :
    EqOn (VectorField.mpullback IE IE (chartAt E p).symm X) (coordinateField X p)
      (chartAt E p).target := by
  intro y hy
  let e := chartAt E p
  let q := e.symm y
  let D : E →L[ℝ] E := (mfderiv IE IE e.symm y)
  let A : E →L[ℝ] E := (mfderiv IE IE e q)
  have he : e.MDifferentiable IE IE := mdifferentiable_chart p
  have H := he.symm_comp_deriv (e.map_target hy)
  have hQ : e q = y := e.right_inv hy
  have hM : (show E →L[ℝ] E from mfderiv IE IE e.symm (e q)) = D :=
    congrArg (fun u : E => (show E →L[ℝ] E from mfderiv IE IE e.symm u)) hQ
  change (show E →L[ℝ] E from mfderiv IE IE e.symm (e q)).comp A = ContinuousLinearMap.id ℝ E at H
  have hDA : D.comp A = ContinuousLinearMap.id ℝ E := hM ▸ H
  have hAD : A.comp D = ContinuousLinearMap.id ℝ E := he.comp_symm_deriv hy
  change D.inverse (X q) = A (X q)
  exact congrArg (fun L : E →L[ℝ] E => L (X q)) (ContinuousLinearMap.inverse_eq hDA hAD)

/-- The true coordinate bracket identity, at every target point of
the fixed smooth chart, with no separately supplied coordinate hypothesis. -/
theorem coordinateField_commute_of_mlieBracket_eq_zero [CompleteSpace E]
    (X Y : SmoothVectorField E M) (p : M) (y : E) (hy : y ∈ (chartAt E p).target)
    (hzero : VectorField.mlieBracket IE X.atPoint Y.atPoint ((chartAt E p).symm y) = 0) :
    fderiv ℝ (coordinateField Y.atPoint p) y (coordinateField X.atPoint p y) =
      fderiv ℝ (coordinateField X.atPoint p) y (coordinateField Y.atPoint p y) := by
  let e := chartAt E p
  have hE : ContMDiffAt IE IE ∞ e.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IE) p) hy
  have hX : MDifferentiableAt IE 𝓘(ℝ,E).tangent
      (fun x => (⟨x,X.atPoint x⟩ : TangentBundle IE M)) (e.symm y) :=
    X.smooth.mdifferentiableAt (by simp)
  have hY : MDifferentiableAt IE 𝓘(ℝ,E).tangent
      (fun x => (⟨x,Y.atPoint x⟩ : TangentBundle IE M)) (e.symm y) :=
    Y.smooth.mdifferentiableAt (by simp)
  have hn : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  letI : IsManifold IE (minSmoothness ℝ 2) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) hn
  have h := VectorField.mpullback_mlieBracket (I := IE) (I' := IE)
    (f := (e.symm : E → M)) (V := X.atPoint) (W := Y.atPoint) (x₀ := y) hX hY hE hn
  have hZ : VectorField.mpullback IE IE e.symm (VectorField.mlieBracket IE X.atPoint Y.atPoint) y = 0 := by
    rw [VectorField.mpullback_apply,hzero,map_zero]
  have hXc : VectorField.mpullback IE IE e.symm X.atPoint =ᶠ[𝓝 y] coordinateField X.atPoint p := by
    filter_upwards [e.open_target.mem_nhds hy] with u hu
    exact pullback_eq_coordinateField X.atPoint p hu
  have hYc : VectorField.mpullback IE IE e.symm Y.atPoint =ᶠ[𝓝 y] coordinateField Y.atPoint p := by
    filter_upwards [e.open_target.mem_nhds hy] with u hu
    exact pullback_eq_coordinateField Y.atPoint p hu
  have hh := (hXc.mlieBracket_vectorField_eq (I := IE) hYc).symm.trans (h.symm.trans hZ)
  rw [← VectorField.mlieBracketWithin_univ,VectorField.mlieBracketWithin_eq_lieBracketWithin,
    VectorField.lieBracketWithin_univ] at hh
  exact sub_eq_zero.mp hh

end CannasHarness.Smooth.Ch18ChartBracket
