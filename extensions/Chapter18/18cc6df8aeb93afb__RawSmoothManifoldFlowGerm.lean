import CannasHarness.CannasSix.Ch18.ActualElapsedPicardGerm
import CannasHarness.CannasSix.Ch18.LieFieldGeometry
import CannasHarness.CodexAIGCChapter10ContactMoserSmoothCutoff
import CannasHarness.CodexAIGCChapter06CompactFlowUniformization
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! Native local (not complete) flow germs on every finite-dimensional
smooth real manifold without boundary. On a true open signed rectangle
this is jointly smooth in the time and initial point, and the actual
vector field is differentiated with respect to elapsed time. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000

noncomputable section
open Set Function Filter Metric Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch18RawLocalGerm

open Ch18TimeParameterizedPicard Ch18ActualElapsedPicard
open Ch10ContactMoserSmoothCutoff Ch10ContactMoserIntervalPathIntegral
open Ch06CompactFlowUniformization

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IPE" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E))

omit [FiniteDimensional ℝ E] in
private theorem inverse_pushes_chart_field
    (X : SmoothVectorField E M) (p : M) (a : E)
    (ha : a ∈ (chartAt E p).target) :
    let e := chartAt E p
    (show E from mfderiv IE IE e.symm a
      (mfderiv IE IE e (e.symm a) (X.atPoint (e.symm a)))) =
      (show E from X.atPoint (e.symm a)) := by
  let e := chartAt E p
  let b := e.symm a
  have h := (mdifferentiable_chart (I := IE) p).symm_comp_deriv (e.map_target ha)
  have he : e b = a := e.right_inv ha
  have hd : (show E →L[ℝ] E from mfderiv IE IE e.symm (e b)) =
      (show E →L[ℝ] E from mfderiv IE IE e.symm a) :=
    congrArg (fun x : E => (show E →L[ℝ] E from mfderiv IE IE e.symm x)) he
  change (show E →L[ℝ] E from mfderiv IE IE e.symm (e b)).comp
    (show E →L[ℝ] E from mfderiv IE IE e b) = ContinuousLinearMap.id ℝ E at h
  rw [hd] at h
  exact congrArg (fun A : E →L[ℝ] E => A (X.atPoint b)) h

/-- A genuine jointly smooth local time map for every smooth autonomous
vector field, in the existing LocalFlowGerm interface. No selected
global trajectory or uniform chart radius is assumed. -/
theorem exists_localFlowGerm (X : SmoothVectorField E M) (p : M) :
    Nonempty (LocalFlowGerm X.atPoint p) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e := chartAt E p
  let a := e p
  have hp : p ∈ e.source := mem_chart_source E p
  have ha : a ∈ e.target := e.map_source hp
  let Y : E → E := fun u => mfderiv IE IE e (e.symm u) (X.atPoint (e.symm u))
  have hY : ContDiffOn ℝ ∞ Y e.target := Ch18LieInclusions.smoothVectorField_coordInChart X p
  let V : ℝ × E → E := fun z => Y z.2
  have hV : ContDiffOn ℝ ∞ V (Ioo (-2 : ℝ) 3 ×ˢ e.target) :=
    hY.comp contDiff_snd.contDiffOn (fun _ h => h.2)
  obtain ⟨U,hU,hUa,hUt,K,hK,hKV⟩ :=
    exists_globalSmooth_eqOn_unitTime_tube e.open_target ha V hV
  let Z : E → E := fun u => K (0,u)
  have hZ : ContDiff ℝ ∞ Z := hK.comp (contDiff_const.prodMk contDiff_id)
  have hZY : EqOn Z Y U := fun u hu =>
    hKV (show ((0 : ℝ),u) ∈ UnitInterval ×ˢ U from ⟨zeroUnitTime.property,hu⟩)
  obtain ⟨r,hr,w,_,hw,hPaths,hTime⟩ := exists_actualElapsedPicardGerm Z hZ a U hU hUa
  let D : Set M := e.source ∩ e ⁻¹' ball a r
  have hD : IsOpen D := e.isOpen_inter_preimage isOpen_ball
  have hDp : p ∈ D := ⟨hp,mem_ball_self hr⟩
  let T : Set (ℝ × E) := Ioo (-r) r ×ˢ ball a r
  let W : ℝ × E → E := fun z => w z oneUnitTime
  have hWU (z : ℝ × E) (hz : z ∈ T) : W z ∈ U := by
    have hh := (hPaths z hz).2 (1 : ℝ) oneUnitTime.property
    have he : extendPath (w z) (1 : ℝ) = w z oneUnitTime :=
      extendPath_of_mem (w z) oneUnitTime.property
    change w z oneUnitTime ∈ U
    rw [← he]
    exact hh
  let G : ℝ × M → M := fun z => e.symm (W (z.1,e z.2))
  refine ⟨⟨r,hr,D,hD,hDp,G,?_,?_,?_⟩⟩
  · rintro ⟨t,x⟩ htx
    have hx : x ∈ D := htx.2
    let j : ℝ × M → ℝ × E := fun z => (z.1,e z.2)
    have hJz : j (t,x) ∈ T := ⟨htx.1,hx.2⟩
    have hE : ContMDiffAt IE IE ∞ e x :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IE) p) hx.1
    have hSnd : ContMDiffAt IPE IE ∞ (Prod.snd : ℝ × M → M) (t,x) :=
      contMDiffAt_snd
    have hSecond : ContMDiffAt IPE IE ∞ (fun z : ℝ × M => e z.2) (t,x) :=
      hE.comp (t,x) hSnd
    have hJ : ContMDiffAt IPE IPE ∞ j (t,x) :=
      contMDiffAt_fst.prodMk hSecond
    have hW : ContMDiffAt IPE IE ∞ W (j (t,x)) := by
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact (hw.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hJz)).contMDiffAt
    have hI : ContMDiffAt IE IE ∞ e.symm (W (j (t,x))) :=
      contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := IE) p) (hUt (hWU (j (t,x)) hJz))
    exact (hI.comp (t,x) (hW.comp (t,x) hJ)).contMDiffWithinAt
  · intro x hx
    change e.symm (W (0,e x)) = x
    rw [show W (0,e x) = e x from (hTime (e x) hx.2).1]
    exact e.left_inv hx.1
  · intro x hx t ht
    let g : ℝ → E := fun u => W (u,e x)
    let q := g t
    have hq : q ∈ U := hWU (t,e x) ⟨ht,hx.2⟩
    let A : E →L[ℝ] E := mfderiv IE IE e.symm q
    have hA : HasMFDerivAt IE IE (e.symm : E → M) (g t) A :=
      ((mdifferentiable_chart (I := IE) p).mdifferentiableAt_symm (hUt hq)).hasMFDerivAt
    have hDer : HasDerivAt g (Z q) t := (hTime (e x) hx.2).2 t ht
    have hDerM : HasMFDerivAt IR IE g t ((1 : ℝ →L[ℝ] ℝ).smulRight (Z q)) :=
      hDer.hasFDerivAt.hasMFDerivAt
    have h := hA.comp t hDerM
    have hqX : A (Z q) = (show E from X.atPoint (e.symm q)) := by
      rw [hZY hq]
      exact inverse_pushes_chart_field X p q (hUt hq)
    have hLin : A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (Z q)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (show E from X.atPoint (e.symm q)) := by
      apply ContinuousLinearMap.ext
      intro s
      change A (s • Z q) = s • (show E from X.atPoint (e.symm q))
      exact (A.map_smul s (Z q)).trans (congrArg (fun v : E => s • v) hqX)
    have hNative := (congrArg (fun L : ℝ →L[ℝ] E =>
      HasMFDerivAt IR IE (fun u => G (u,x)) t L) hLin).mp h
    exact hNative.hasMFDerivWithinAt

end CannasHarness.Smooth.Ch18RawLocalGerm
