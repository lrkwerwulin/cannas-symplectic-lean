import CannasHarness.CodexAIGCChapter26InvariantDerivative
import CannasHarness.CodexAIGCChapter25RightTranslationChart
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField

/-! §26.2 PDF173:b003: actual left-frame Cartan; the upper index is shifted by one. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter VectorField
namespace CannasHarness.Smooth.Ch26InvariantExtension
open Ch25Curvature

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "c" => chartAt D (1 : G)
local notation "br" => lieBracketAtUnit (D := D) (G := G)
local notation "W" => leftInvariantFieldUnitCoordinates (D := D) (G := G)

private theorem chartDerivative :
    (show D →L[ℝ] D from mfderiv ID ID c 1) = ContinuousLinearMap.id ℝ D := by
  have he : (⇑(extChartAt ID (1 : G)) : G → D) = c := by rw [extChartAt_coe]; rfl
  rw [← he,mfderiv_extChartAt_self]
  rfl

private theorem mfderiv_Left_inv (g : G) :
    (show D →L[ℝ] D from mfderiv ID ID (fun h : G => g⁻¹*h) g).comp
      (mfderiv ID ID (fun h : G => g*h) 1) = ContinuousLinearMap.id ℝ D := by
  let f : G → G := fun h => g * h
  let i : G → G := fun h => g⁻¹ * h
  have hs₁ : ContMDiff ID ID ∞ f := contMDiff_const.mul contMDiff_id
  have hs₂ : ContMDiff ID ID ∞ i := contMDiff_const.mul contMDiff_id
  have h := mfderiv_comp (x := (1 : G)) (hs₂.mdifferentiableAt (x := f 1) (by simp))
    (hs₁.mdifferentiableAt (by simp))
  have he : i ∘ f = id := by funext h; simp [i,f]
  rw [he, mfderiv_id,show f 1 = g from mul_one g] at h
  exact h.symm

/-- The actual chart coefficients evaluated on the actual moving left frame
are constant, in every degree and on the full chart domain. -/
theorem extendLeftInvariant_inChart_on_leftFrame {k : ℕ} (a : Ch26ChevalleyCochain D k)
    (v : Fin k → D) {y : D} (hy : y ∈ (c).target) :
    Form.inChart (extendLeftInvariant (G := G) a) (1 : G) y (fun i => W (v i) y) = a v := by
  let q := (c).symm y
  let S : D →L[ℝ] D := mfderiv ID ID (c).symm y
  let T : D →L[ℝ] D := mfderiv ID ID c q
  let L : D →L[ℝ] D := mfderiv ID ID (fun h : G => q*h) 1
  let K : D →L[ℝ] D := mfderiv ID ID (fun h : G => q⁻¹*h) q
  have hST : S.comp T = ContinuousLinearMap.id ℝ D := by
    let S' (z : D) : D →L[ℝ] D := mfderiv ID ID (c).symm z
    have h := Ch15ChartNaturality.chartInverse_forwardDeriv (1 : G) q ((c).map_target hy)
    change (S' (c q)).comp T = _ at h
    rw [show c q = y from (c).right_inv hy] at h
    exact h
  have hKL : K.comp L = ContinuousLinearMap.id ℝ D := mfderiv_Left_inv q
  change a (fun i => K (S (T (L (v i))))) = a v
  apply congrArg a
  funext i
  change K ((S.comp T) (L (v i))) = v i
  rw [hST]
  exact DFunLike.congr_fun hKL (v i)

private theorem W_center (X : D) : W X (c 1) = X := by
  let T (g : G) : D →L[ℝ] D := mfderiv ID ID c g
  let V (g : G) : D := leftInvariantField (G := G) X g
  change T ((c).symm (c 1)) (V ((c).symm (c 1))) = X
  rw [(c).left_inv (mem_chart_source D 1),show T 1 = _ from chartDerivative (G := G)]
  change (mfderiv ID ID (fun h : G => (1 : G)*h) 1) X = X
  rw [show (fun h : G => (1 : G)*h) = id from funext one_mul, mfderiv_id]
  rfl

/-- All-positive-degree Cartan formula with the shifted upper index of Mathlib. -/
theorem invariantTransportDifferential_Cartan (n : ℕ)
    (a : Ch26ChevalleyCochain D (n+1)) (v : Fin (n+2) → D) :
    invariantTransportDifferential (G := G) (n+1) a v =
      -(∑ i : Fin (n+1), ∑ j ∈ Finset.Ici i,
        (-1 : ℝ) ^ (i.val + j.val) *
          a (Matrix.vecCons (br (v i.castSucc) (v j.succ))
            (j.removeNth (i.castSucc.removeNth v)))) := by
  let y := c (1 : G)
  have hy : y ∈ (c).target := (c).map_source (mem_chart_source D 1)
  let A := extendLeftInvariant (G := G) a
  let B := Form.inChart A (1 : G)
  let V (i : Fin (n+2)) : D → D := W (v i)
  have hB : DifferentiableAt ℝ B y :=
    (((extendLeftInvariant_smooth a) 1 y hy).contDiffAt ((c).open_target.mem_nhds hy)).differentiableAt (by simp)
  have hV (i) : DifferentiableAt ℝ (V i) y := by
    let H := rightTranslationChartFamily (G := G) (v i)
    have h : (localFlowVelocity H) =ᶠ[𝓝 y] V i := by
      filter_upwards [(c).open_target.mem_nhds hy] with z hz
      exact rightTranslationChartFamily_velocity (v i) hz
    have hh := ((rightTranslationChartFamily_smoothAt (G := G) (v i) hy).fderiv_right (m := ∞) (by simp))
    have hpair : DifferentiableAt ℝ (fun z : D => ((0 : ℝ),z)) y :=
      (differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id
    have hh' := (hh.differentiableAt (by simp)).comp y hpair
    exact (hh'.clm_apply (differentiableAt_const ((1,0) : ℝ × D))).congr_of_eventuallyEq h.symm
  have hc (i : Fin (n+2)) :
      (fun z => B z (i.removeNth (fun j => V j z))) =ᶠ[𝓝 y] fun _ => a (i.removeNth v) := by
    filter_upwards [(c).open_target.mem_nhds hy] with z hz
    exact extendLeftInvariant_inChart_on_leftFrame a (i.removeNth v) hz
  have hv : (fun j => V j y) = v := funext fun i => W_center (v i)
  have ht : B y = a := by
    apply ContinuousAlternatingMap.ext
    intro u
    have he := extendLeftInvariant_inChart_on_leftFrame a u hy
    change B y (fun i => W (u i) y) = a u at he
    rwa [show (fun i => W (u i) y) = u from funext fun i => W_center (u i)] at he
  have hb (i j : Fin (n+2)) : lieBracket ℝ (V i) (V j) y = br (v i) (v j) :=
    (lieBracketAtUnit_eq_coordinateBracket (v i) (v j)).symm
  have hd (i : Fin (n+2)) :
      fderiv ℝ (fun z => B z (i.removeNth (fun j => V j z))) y = 0 :=
    (hc i).fderiv_eq.trans (by simp)
  have h := extDeriv_apply_vectorField hB hV
  simp only [hd, zero_apply, smul_zero, Finset.sum_const_zero,
    zero_sub, ht, hb, hv] at h
  rw [invariantTransportDifferential_apply]
  unfold Form.exteriorDerivative
  change (extDerivWithin B (c).target y).compContinuousLinearMap (mfderiv ID ID c 1) v = _
  have hdc : (show D →L[ℝ] D from mfderiv ID ID c 1) = _ := chartDerivative (G := G)
  change (extDerivWithin B (c).target y) (fun i => (mfderiv ID ID c 1) (v i)) = _
  rw [show (fun i => (mfderiv ID ID c 1) (v i)) = v from funext fun i =>
    DFunLike.congr_fun hdc (v i), extDerivWithin, fderivWithin_of_mem_nhds ((c).open_target.mem_nhds hy)]
  simpa [extDeriv,zsmul_eq_mul] using h

#print axioms extendLeftInvariant_inChart_on_leftFrame
#print axioms invariantTransportDifferential_Cartan
end CannasHarness.Smooth.Ch26InvariantExtension
