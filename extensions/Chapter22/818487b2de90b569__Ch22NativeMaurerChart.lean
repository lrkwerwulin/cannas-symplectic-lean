import CannasHarness.Ch22NativeAdjointBracket
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Cannas HW17(4),(5), p.139/PDF147:b003. On each actual group chart,
the continuous inverse left frame is smooth, and the coordinate
bracket of the genuine left invariants is the actual tangent bracket.
These are derived from smooth group multiplication and native chart
derivatives, removing the corresponding realization assumptions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch22NativeMaurerChart
open Ch22NativeGroupOrbitDerivative Ch22NativeAdjointBracket VectorField

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- The true left-invariant frame written in a given chart. Outside the
chart the total function is immaterial; inside the chart both factors
are actual continuous derivative equivalences. -/
def groupChartLeftFrame (c : G) (y : D) : D ≃L[ℝ] D := by
  classical
  let e := chartAt D c
  exact if hy : y ∈ e.target then
    (leftTangentContinuous (D := D) (e.symm y)).trans
      ((mdifferentiable_chart (I := 𝓘(ℝ,D)) c).mfderiv (e.map_target hy))
    else ContinuousLinearEquiv.refl ℝ D

theorem groupChartLeftFrame_apply (c : G) {y : D} (hy : y ∈ (chartAt D c).target) (X : D) :
    groupChartLeftFrame c y X =
      mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (chartAt D c) ((chartAt D c).symm y)
        (leftField (G := G) X ((chartAt D c).symm y)) := by
  classical
  rw [groupChartLeftFrame,dif_pos hy]
  rfl

private def groupMultiplyInCharts (c : G) (z : D × D) : D :=
  let e := chartAt D c
  let u := chartAt D (1 : G)
  e (e.symm z.1 * u.symm z.2)

private theorem groupMultiplyInCharts_contDiffAt (c : G) {y : D} (hy : y ∈ (chartAt D c).target) :
    ContDiffAt ℝ ∞ (groupMultiplyInCharts c) (y,chartAt D (1 : G) 1) := by
  let e := chartAt D c
  let u := chartAt D (1 : G)
  let x := u (1 : G)
  let p : D × D := (y,x)
  have hx : x ∈ u.target := u.map_source (mem_chart_source D 1)
  have h1 : u.symm x = (1 : G) := u.left_inv (mem_chart_source D 1)
  have hOut : e.symm y * u.symm x ∈ e.source := by rw [h1,mul_one]; exact e.map_target hy
  have hSymm₁ : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ e.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas c) hy
  have hSymm₂ : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ u.symm x :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (1 : G)) hx
  have hf : ContMDiffAt 𝓘(ℝ,D × D) 𝓘(ℝ,D) ∞ (Prod.fst : D × D → D) p :=
    (ContinuousLinearMap.fst ℝ D D).contDiff.contDiffAt.contMDiffAt
  have hs : ContMDiffAt 𝓘(ℝ,D × D) 𝓘(ℝ,D) ∞ (Prod.snd : D × D → D) p :=
    (ContinuousLinearMap.snd ℝ D D).contDiff.contDiffAt.contMDiffAt
  have hProd := (hSymm₁.comp p hf).mul (hSymm₂.comp p hs)
  have hChart : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ e (e.symm y * u.symm x) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas c) hOut
  exact (hChart.comp p hProd).contDiffAt

private theorem chart_leftFrame_eq_coordinate_partial (c : G) {y : D}
    (hy : y ∈ (chartAt D c).target) :
    (groupChartLeftFrame c y).toContinuousLinearMap =
      (fderiv ℝ (groupMultiplyInCharts c) (y,chartAt D (1 : G) 1)).comp
        (ContinuousLinearMap.inr ℝ D D) := by
  let e := chartAt D c
  let u := chartAt D (1 : G)
  let x := u (1 : G)
  let z := e.symm y
  let j : D → D × D := fun v => ContinuousLinearMap.inr ℝ D D v + (y,0)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ D D) x :=
    (ContinuousLinearMap.inr ℝ D D).hasFDerivAt.add_const _
  have hjx : j x = (y,x) := by simp [j]
  have hx : x ∈ u.target := u.map_source (mem_chart_source D 1)
  have h₁ : u.symm x = (1 : G) := u.left_inv (mem_chart_source D 1)
  let L : G → G := fun a => z*a
  have hLj : L (u.symm x) = z := by rw [h₁]; exact mul_one z
  have hEq : groupMultiplyInCharts c ∘ j = (e : G → D) ∘ L ∘ u.symm := by
    funext a
    simp [groupMultiplyInCharts,j,e,u,z,L]
  have hn : DifferentiableAt ℝ (groupMultiplyInCharts c) (j x) := by
    rw [hjx]
    exact (groupMultiplyInCharts_contDiffAt c hy).differentiableAt (by simp)
  have hd := (hn.hasFDerivAt.comp x hj).fderiv
  rw [hEq,hjx] at hd
  have hUi : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) u.symm x :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (1:G)) hx :
      ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ u.symm x).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) L (u.symm x) :=
    contMDiff_mul_left.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have he : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D) e (L (u.symm x)) := by
    rw [hLj]; exact (mdifferentiable_chart c).mdifferentiableAt (e.map_target hy)
  have hi : (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) u.symm x) = ContinuousLinearMap.id ℝ D := by
    have h := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,D)) (x := (1 : G))
    rw [show range (𝓘(ℝ,D)) = (univ : Set D) by simp,mfderivWithin_univ] at h
    exact h
  rw [← mfderiv_eq_fderiv,mfderiv_comp x he (hL.comp x hUi),mfderiv_comp x hL hUi] at hd
  let dE (p : G) : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) e p
  let dL (p : G) : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) L p
  let dU : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) u.symm x
  have hI : dU = ContinuousLinearMap.id ℝ D := hi
  change (dE (L (u.symm x))).comp ((dL (u.symm x)).comp dU) = _ at hd
  rw [hLj,h₁,hI] at hd
  ext X
  have hs := congrArg (fun A : D →L[ℝ] D => A X) hd
  change (groupChartLeftFrame c y) X =
    ((fderiv ℝ (groupMultiplyInCharts c) (y,x)).comp (ContinuousLinearMap.inr ℝ D D)) X
  exact (groupChartLeftFrame_apply c hy X).trans hs

/-- Genuine smoothness of the native left frame in every actual chart. -/
theorem groupChartLeftFrame_contDiffOn (c : G) :
    ContDiffOn ℝ ∞ (fun y => (groupChartLeftFrame c y).toContinuousLinearMap)
      (chartAt D c).target := by
  let e := chartAt D c
  let x := chartAt D (1 : G) 1
  let j : D → D × D := fun y => (y,x)
  let Q := (ContinuousLinearMap.compL ℝ D (D × D) D).flip (ContinuousLinearMap.inr ℝ D D)
  have hj : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
  intro y hy
  have hd := (groupMultiplyInCharts_contDiffAt c hy).fderiv_right (m := ∞) (by simp)
  have hDS : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (groupMultiplyInCharts c) (j z)) y :=
    hd.comp y hj.contDiffAt
  have h := Q.contDiff.contDiffAt.comp y hDS
  refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [e.open_target.mem_nhds hy] with t ht
  exact chart_leftFrame_eq_coordinate_partial c ht

variable [CompleteSpace D]

/-- The inverse of the true chart left frame is smooth as an operator;
this supplies the actual negative Maurer form regularity. -/
theorem groupChartLeftFrame_inv_contDiffOn (c : G) :
    ContDiffOn ℝ ∞ (fun y => (groupChartLeftFrame c y).symm.toContinuousLinearMap)
      (chartAt D c).target := by
  intro y hy
  have hF := ((groupChartLeftFrame_contDiffOn (D := D) c) y hy).contDiffAt
    ((chartAt D c).open_target.mem_nhds hy)
  have hinv := contDiffAt_map_inverse (n := ∞) (groupChartLeftFrame (D := D) c y)
  have hc := hinv.comp y hF
  refine (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
  exact Eventually.of_forall fun z =>
    (ContinuousLinearMap.inverse_equiv (groupChartLeftFrame (D := D) c z)).symm

omit [CompleteSpace D] in
private theorem frame_eq_native_chart_pullback (c : G) {y : D}
    (hy : y ∈ (chartAt D c).target) (X : D) :
    mpullback 𝓘(ℝ,D) 𝓘(ℝ,D) (chartAt D c).symm (leftField X) y =
      groupChartLeftFrame c y X := by
  let e := chartAt D c
  let ec := extChartAt 𝓘(ℝ,D) c
  have het : y ∈ ec.target := by
    rw [show ec.target = (𝓘(ℝ,D)).symm ⁻¹' (chartAt D c).target ∩ range (𝓘(ℝ,D)) from
      extChartAt_target 𝓘(ℝ,D) c]
    exact ⟨hy,mem_range_self y⟩
  have hu : range (𝓘(ℝ,D)) = (univ : Set D) := by simp
  have hi₀ := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ,D)) (x := c) het
  rw [hu,mfderivWithin_univ] at hi₀
  have hi : (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) e.symm y).IsInvertible := hi₀
  rw [mpullback_apply,hi.inverse_apply_eq,groupChartLeftFrame_apply c hy]
  have hC := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ,D)) (x := c) het
  rw [hu,mfderivWithin_univ] at hC
  exact (congrArg (fun L : D →L[ℝ] D => L (leftField X (e.symm y))) hC).symm

/-- The genuine derivative bracket of the actual written left frame
equals its value on the actual group tangent bracket. -/
theorem groupChartLeftFrame_bracket (c : G) {y : D} (hy : y ∈ (chartAt D c).target)
    (X Y : D) :
    fderivWithin ℝ (fun z => groupChartLeftFrame c z Y) (chartAt D c).target y
      (groupChartLeftFrame c y X) -
    fderivWithin ℝ (fun z => groupChartLeftFrame c z X) (chartAt D c).target y
      (groupChartLeftFrame c y Y) =
    groupChartLeftFrame c y (tangentBracket (G := G) X Y) := by
  let e := chartAt D c
  let f : D → G := e.symm
  let L (X : D) := mpullback 𝓘(ℝ,D) 𝓘(ℝ,D) f (leftField X)
  have hh (X : D) : L X =ᶠ[𝓝 y] (fun v => groupChartLeftFrame c v X) :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hy) (fun _z hz =>
      frame_eq_native_chart_pullback c hz X)
  have hm : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  letI : IsManifold 𝓘(ℝ,D) (minSmoothness ℝ 2) G := IsManifold.of_le (n := ∞) hm
  have hD : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ f y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas c) hy
  have hBr := mpullback_mlieBracket (f := f)
    ((leftField_contMDiff (G := G) X).mdifferentiableAt (x := f y) (by simp))
    ((leftField_contMDiff (G := G) Y).mdifferentiableAt (x := f y) (by simp)) hD hm
  have hB : mlieBracket 𝓘(ℝ,D) (leftField X) (leftField Y) =
      leftField (tangentBracket (G := G) X Y) :=
    funext fun g => (leftField_tangentBracket X Y g).symm
  rw [hB] at hBr
  change L (tangentBracket (G := G) X Y) y = mlieBracket 𝓘(ℝ,D) (L X) (L Y) y at hBr
  rw [← mlieBracketWithin_univ,mlieBracketWithin_eq_lieBracketWithin,lieBracketWithin_univ] at hBr
  unfold VectorField.lieBracket at hBr
  rw [(hh _).eq_of_nhds,(hh X).fderiv_eq,(hh Y).fderiv_eq,
    (hh X).eq_of_nhds,(hh Y).eq_of_nhds] at hBr
  rw [fderivWithin_of_isOpen e.open_target hy,fderivWithin_of_isOpen e.open_target hy]
  exact hBr.symm

end CannasHarness.Smooth.Ch22NativeMaurerChart
