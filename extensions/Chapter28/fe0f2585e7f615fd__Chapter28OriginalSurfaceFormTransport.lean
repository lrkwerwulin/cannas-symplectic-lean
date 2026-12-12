import CannasHarness.Chapter28OriginalWeightedCircleChart

/-! Actual native two-form transport from the ORIGINAL smooth atlas to
an actual arbitrary smooth plane-valued parameterization. The smooth
pulled-back form is derived, not supplied as an extra geometric input.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalSurfaceFormTransport
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeSurfaceStraightening
open CannasHarness.Chapter28OrientedCircleTangent
open CannasHarness.Chapter28OriginalWeightedCircleChart
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalLocalSymplectic
local notation "MI" => 𝓘(ℝ,ℂ)

/-- In the actual real two-plane the variable tensor-pullback operation
is smooth by its true polynomial coefficient, not by a supplied jet. -/
theorem plane_variable_pullback_contDiffAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V → ℂ [⋀^Fin 2]→L[ℝ] ℝ} {l : V → ℂ →L[ℝ] ℂ} {z : V}
    (ha : ContDiffAt ℝ ∞ a z) (hl : ContDiffAt ℝ ∞ l z) :
    ContDiffAt ℝ ∞ (fun x ↦ (a x).compContinuousLinearMap (l x)) z := by
  have h1 := hl.clm_apply (contDiffAt_const (c := (1 : ℂ)))
  have hi := hl.clm_apply (contDiffAt_const (c := Complex.I))
  have hArea : ContDiffAt ℝ ∞ (fun x ↦ planeArea (l x 1) (l x Complex.I)) z :=
    (((Complex.reCLM.contDiff.contDiffAt.comp z h1).mul (Complex.imCLM.contDiff.contDiffAt.comp z hi)).sub
      ((Complex.imCLM.contDiff.contDiffAt.comp z h1).mul (Complex.reCLM.contDiff.contDiffAt.comp z hi)))
  have hc := (planeCoefficientL.contDiff.contDiffAt.comp z ha).mul hArea
  have he (x : V) : (a x).compContinuousLinearMap (l x) =
      (planeCoefficientL (a x)*planeArea (l x 1) (l x Complex.I)) • planeAlternating := by
    rw [planeTensor_eq_coefficient ((a x).compContinuousLinearMap (l x))]
    congr 1
    change ((a x).compContinuousLinearMap (l x)) ![1,Complex.I] = _
    rw [pullback_pair]
    conv_lhs => rw [planeTensor_eq_coefficient (a x)]
    rfl
  have hh := hc.smul (contDiffAt_const (c := planeAlternating))
  exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall he)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]

/-- Genuine smoothness of the native pullback by an actual smooth map
from an open subset of the ORIGINAL standard plane to the original M.
The INPUT smoothness is only the book's actual chartwise native form
smoothness, not smoothness in a preselected Bochner chart. -/
theorem native_plane_pullback_contDiffOn (η : Form ℂ M 2) (hη : η.IsSmooth)
    (f : ℂ → M) {U : Set ℂ} (hU : IsOpen U) (hf : ContMDiffOn MI MI ∞ f U) :
    ContDiffOn ℝ ∞ (fun z : ℂ ↦ (show ℂ [⋀^Fin 2]→L[ℝ] ℝ from Form.pullback (E := ℂ) f η z)) U := by
  intro z hz
  let c := chartAt ℂ (f z)
  let g : ℂ → ℂ := c ∘ f
  have hfz := (hf z hz).contMDiffAt (hU.mem_nhds hz)
  have hcz : ContMDiffAt MI MI ∞ c (f z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f z)) (mem_chart_source ℂ _)
  have hgz : ContDiffAt ℝ ∞ g z := (hcz.comp z hfz).contDiffAt
  have hct : g z ∈ c.target := c.map_source (mem_chart_source ℂ _)
  have ha := ((hη (f z)) (g z) hct).contDiffAt (c.open_target.mem_nhds hct)
  have hs := plane_variable_pullback_contDiffAt (ha.comp z hgz) (hgz.fderiv_right (by simp))
  have he : (fun z : ℂ ↦ (show ℂ [⋀^Fin 2]→L[ℝ] ℝ from Form.pullback (E := ℂ) f η z)) =ᶠ[𝓝 z]
      (fun x ↦ (Form.inChart η (f z) (g x)).compContinuousLinearMap (fderiv ℝ g x)) := by
    have hn : ∀ᶠ x in 𝓝 z, f x ∈ c.source :=
      hfz.continuousAt.eventually_mem (c.open_source.mem_nhds (mem_chart_source ℂ _))
    filter_upwards [hU.mem_nhds hz,hn] with x hx hxC
    have hfx := (hf x hx).contMDiffAt (hU.mem_nhds hx)
    have hcx : ContMDiffAt MI MI ∞ c (f x) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f z)) hxC
    have hgx := hcx.comp x hfx
    have hix : ContMDiffAt MI MI ∞ c.symm (g x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f z)) (c.map_source hxC)
    have hcomp : (c.symm ∘ g) =ᶠ[𝓝 x] f := by
      filter_upwards [hfx.continuousAt.eventually_mem (c.open_source.mem_nhds hxC)] with y hy
      exact c.left_inv hy
    have hd := mfderiv_comp x (hix.mdifferentiableAt (by simp)) (hgx.mdifferentiableAt (by simp))
    have heD : mfderiv MI MI (c.symm ∘ g) x = mfderiv MI MI f x := hcomp.mfderiv_eq
    rw [heD,mfderiv_eq_fderiv] at hd
    let ηv : M → ℂ [⋀^Fin 2]→L[ℝ] ℝ := fun q ↦ η q
    have hcoeff : ηv (c.symm (g x)) = ηv (f x) := congrArg ηv (c.left_inv hxC)
    change (ηv (f x)).compContinuousLinearMap (mfderiv MI MI f x) =
      ((ηv (c.symm (g x))).compContinuousLinearMap (mfderiv MI MI c.symm (g x))).compContinuousLinearMap (fderiv ℝ g x)
    rw [hcoeff,hd]
    rfl
  exact (hs.congr_of_eventuallyEq he).contDiffWithinAt

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
/-- Actual inverse chart pulls the original tensor back and forward
without loss. Both identities use the ACTUAL native derivatives. -/
theorem inverse_pullback_cancel (e : OpenPartialHomeomorph M ℂ)
    (hE : ContMDiffOn MI MI ∞ e e.source) (hI : ContMDiffOn MI MI ∞ e.symm e.target)
    (η : Form ℂ M 2) {q : M} (hq : q ∈ e.source) :
    Form.pullback e (Form.pullback (E := ℂ) e.symm η) q = η q := by
  unfold Form.pullback
  rw [e.left_inv hq]
  change (η q).compContinuousLinearMap ((mfderiv MI MI e.symm (e q)).comp (mfderiv MI MI e q)) = η q
  rw [chart_forward_differential e hE hI hq]
  rfl

end CannasHarness.Chapter28OriginalSurfaceFormTransport
