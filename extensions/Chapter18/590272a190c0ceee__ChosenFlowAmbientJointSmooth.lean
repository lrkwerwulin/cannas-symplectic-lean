import CannasHarness.CannasSix.Ch18.TimeParameterizedPicard
import CannasHarness.CannasSix.Ch18.CompleteFlowAndClosedSegment
import CannasHarness.CannasSix.Ch18.LieFieldGeometry
import CannasHarness.CodexAIGCChapter10ContactMoserSmoothCutoff
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! Lemma 18.11, actual local smoothness of selected time maps in
the ambient manifold. Cut off the coordinate representative of
the same vector field, build the genuine signed Picard segments
in a small chart, and identify the inverse-chart solution with
the supplied complete curve by native closed-interval uniqueness.
No ambient completeness off the starting submanifold is needed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000

noncomputable section
open Set Function Filter Bundle
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch18ChosenFlowAmbient
open Ch18TimeParameterizedPicard Ch18CompleteFlowSegment
open Ch10ContactMoserSmoothCutoff Ch10ContactMoserIntervalPathIntegral
open Ch10ContactMoserSmoothPicardOperator

private theorem globalSmoothGerm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (hU : IsOpen U) (p : E) (hp : p ∈ U)
    (X : E → E) (hX : ContDiffOn ℝ ∞ X U) :
    ∃ V : Set E, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∃ Y : E → E, ContDiff ℝ ∞ Y ∧ EqOn Y X V := by
  let X' : ℝ × E → E := fun z => X z.2
  have hX' : ContDiffOn ℝ ∞ X' (Ioo (-2 : ℝ) 3 ×ˢ U) :=
    hX.comp contDiff_snd.contDiffOn (fun _ h => h.2)
  obtain ⟨V,hV,hpV,hVU,Y',hY',hY'X⟩ :=
    exists_globalSmooth_eqOn_unitTime_tube hU hp X' hX'
  let Y : E → E := fun z => Y' (0,z)
  exact ⟨V,hV,hpV,hVU,Y,hY'.comp (contDiff_const.prodMk contDiff_id),
    fun z hz => hY'X (show ((0 : ℝ),z) ∈ UnitInterval ×ˢ V from ⟨zeroUnitTime.property,hz⟩)⟩

variable {E M F Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Q] [ChartedSpace F Q]

local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem chartInverse_pushback
    (Y : (x : M) → TangentSpace IE x) (p : M) (y : E)
    (hy : y ∈ (chartAt E p).target) :
    (show E from mfderiv IE IE (chartAt E p).symm y
      (mfderiv IE IE (chartAt E p) ((chartAt E p).symm y)
        (Y ((chartAt E p).symm y)))) = Y ((chartAt E p).symm y) := by
  let e := chartAt E p
  let z := e.symm y
  have he := mdifferentiable_chart (I := IE) p
  have h := he.symm_comp_deriv (e.map_target hy)
  have h1 : e z = y := e.right_inv hy
  have h2 : (show E →L[ℝ] E from mfderiv IE IE e.symm (e z)) =
      (show E →L[ℝ] E from mfderiv IE IE e.symm y) :=
    congrArg (fun a : E => (show E →L[ℝ] E from mfderiv IE IE e.symm a)) h1
  change (show E →L[ℝ] E from mfderiv IE IE e.symm (e z)).comp
    (show E →L[ℝ] E from mfderiv IE IE e z) = ContinuousLinearMap.id ℝ E at h
  rw [h2] at h
  exact congrArg (fun L : E →L[ℝ] E => L (Y z)) h

/-- The actual selected complete curves depend jointly smoothly on
their signed time near zero and on any smooth family of starting
points. No joint smoothness or wrong global flow outside the source
of the family is inserted as a premise. -/
theorem chosenCompleteFlow_contMDiffAt_zero
    (X : SmoothVectorField E M) (j : Q → M) (hj : ContMDiff IF IE ∞ j)
    (flow : ℝ → Q → M) (hzero : ∀ q : Q, flow 0 q = j q)
    (hflow : ∀ q : Q, IsMIntegralCurve (I := IE) (fun t => flow t q) X.atPoint)
    (q₀ : Q) :
    ContMDiffAt (ModelWithCorners.prod IR IF) IE ∞ (fun z : ℝ × Q => flow z.1 z.2) (0,q₀) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let p := j q₀
  let e := chartAt E p
  let x₀ := e p
  let Y (y : E) : E := mfderiv IE IE e (e.symm y) (X.atPoint (e.symm y))
  have he0 : p ∈ e.source := mem_chart_source E p
  have hY : ContDiffOn ℝ ∞ Y e.target := Ch18LieInclusions.smoothVectorField_coordInChart X p
  obtain ⟨U,hU,hxU,hUt,Z,hZ,hZY⟩ :=
    globalSmoothGerm e.target e.open_target x₀ (e.map_source he0) Y hY
  obtain ⟨N,hN,h0N,w,hw₀,_,hwEnd,hODE⟩ := exists_nonstationary_smoothPicardSegments Z hZ x₀ U hU hxU
  let J : ℝ × Q → ℝ × E := fun z => (z.1,e (j z.2))
  have hjAt : ContMDiffAt IF IE ∞ j q₀ := hj.contMDiffAt
  have heAt : ContMDiffAt IE IE ∞ e p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IE) p) he0
  have hJ : ContMDiffAt (ModelWithCorners.prod IR IF) (ModelWithCorners.prod IR IE) ∞ J (0,q₀) := by
    have hSnd : ContMDiffAt (ModelWithCorners.prod IR IF) IF ∞
        (Prod.snd : ℝ × Q → Q) (0,q₀) := contMDiffAt_snd
    have hMiddle : ContMDiffAt (ModelWithCorners.prod IR IF) IE ∞
        (fun z : ℝ × Q => j z.2) (0,q₀) := hjAt.comp (0,q₀) hSnd
    have hLast : ContMDiffAt (ModelWithCorners.prod IR IF) IE ∞
        (fun z : ℝ × Q => e (j z.2)) (0,q₀) := heAt.comp (0,q₀) hMiddle
    exact contMDiffAt_fst.prodMk hLast
  have hJ₀ : J (0,q₀) = (0,x₀) := rfl
  have hJnear : ∀ᶠ z in 𝓝 ((0 : ℝ),q₀), J z ∈ N :=
    hJ.continuousAt.preimage_mem_nhds (hN.mem_nhds h0N)
  have hJN : ∀ᶠ z in 𝓝 ((0 : ℝ),q₀), j z.2 ∈ e.source :=
    ((hj.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he0))
  let ZEnd : ℝ × E → E := fun z => w z oneUnitTime
  let G : ℝ × Q → M := e.symm ∘ ZEnd ∘ J
  have hW0 : ZEnd (J (0,q₀)) = x₀ := by
    change w (J (0,q₀)) oneUnitTime = x₀
    rw [hJ₀,hw₀]
    rfl
  have hwAt : ContMDiffAt (ModelWithCorners.prod IR IE) IE ∞ ZEnd (J (0,q₀)) := by
    rw [hJ₀]
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hwEnd.contDiffAt (hN.mem_nhds h0N)).contMDiffAt
  have hInv : ContMDiffAt IE IE ∞ e.symm x₀ :=
    contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := IE) p) (hUt hxU)
  have hG : ContMDiffAt (ModelWithCorners.prod IR IF) IE ∞ G (0,q₀) :=
    hInv.comp_of_eq (hwAt.comp (0,q₀) hJ) hW0
  apply hG.congr_of_eventuallyEq
  filter_upwards [hJnear,hJN] with z hzN hjs
  let u := w (J z)
  let β : ℝ → M := e.symm ∘ extendPath u
  let γ : ℝ → M := fun s => flow (z.1*s) z.2
  have hData := hODE (J z) hzN
  have hYsm : ContMDiff IE 𝓘(ℝ,E).tangent 1
      (fun x => (⟨x,z.1 • X.atPoint x⟩ : TangentBundle IE M)) :=
    (X.smooth.of_le (by simp)).const_smul_section
  have hγ : IsMIntegralCurve (I := IE) γ (fun x => z.1 • X.atPoint x) :=
    integralCurve_comp_timeMul X.atPoint (fun t => flow t z.2) (hflow z.2) z.1
  have hβ : IsMIntegralCurveOn (I := IE) β (fun x => z.1 • X.atPoint x) UnitInterval := by
    intro s hs
    have hq := hData.2.2 s hs
    let q := extendPath u s
    have hqU : q ∈ U := hq.1
    have hqT : q ∈ e.target := hUt hqU
    let A : E →L[ℝ] E := mfderiv IE IE e.symm q
    have hpre : HasDerivWithinAt (extendPath u) (z.1 • Z q) UnitInterval s := hq.2
    have hpreM : HasMFDerivWithinAt IR IE (extendPath u) UnitInterval s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (z.1 • Z q)) :=
      hpre.hasFDerivWithinAt.hasMFDerivWithinAt
    have hInvD : HasMFDerivAt IE IE (e.symm : E → M) (extendPath u s) A :=
      ((mdifferentiable_chart (I := IE) p).mdifferentiableAt_symm hqT).hasMFDerivAt
    have hd := hInvD.comp_hasMFDerivWithinAt s hpreM
    have hYq : A (Z q) = (show E from X.atPoint (β s)) := by
      rw [hZY hqU]
      exact chartInverse_pushback X.atPoint p q hqT
    have hmap : A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (z.1 • Z q)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (z.1 • (show E from X.atPoint (β s))) := by
      apply ContinuousLinearMap.ext
      intro r
      change A (r • (z.1 • Z q)) = r • (z.1 • (show E from X.atPoint (β s)))
      exact (A.map_smul r (z.1 • Z q)).trans
        ((congrArg (fun v : E => r • v) (A.map_smul z.1 (Z q))).trans
          (congrArg (fun v : E => r • (z.1 • v)) hYq))
    exact (congrArg (fun L : ℝ →L[ℝ] E =>
      HasMFDerivWithinAt IR IE β UnitInterval s L) hmap).mp hd
  have hβ0 : β 0 = j z.2 := by
    change e.symm (extendPath u 0) = _
    rw [hData.2.1]
    exact e.left_inv hjs
  have hγ0 : γ 0 = j z.2 := by
    change flow (z.1*0) z.2 = _
    rw [mul_zero,hzero]
  have hEq := closedSegment_eq_completeCurve _ hYsm β γ hβ hγ (hβ0.trans hγ0.symm)
    oneUnitTime.property
  have hβ1 : β 1 = G z := by
    change e.symm (extendPath u 1) = e.symm (u oneUnitTime)
    have hEnd : extendPath u (1 : ℝ) = u oneUnitTime := extendPath_of_mem u oneUnitTime.property
    exact congrArg (e.symm : E → M) hEnd
  have hγ1 : γ 1 = flow z.1 z.2 := by change flow (z.1*1) z.2 = _; rw [mul_one]
  exact hγ1.symm.trans (hEq.symm.trans hβ1)

end CannasHarness.Smooth.Ch18ChosenFlowAmbient
