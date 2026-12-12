import CannasHarness.Chapter27ActualScalarFunctionalSplit
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5300000
noncomputable section
open Set Function Filter Topology Manifold ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualRegularChart

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- A genuine open local projection chart from the ORIGINAL differential.
Its second coordinate belongs to the actual kernel subtype of the native
covector at the original point. Only a topological inverse is claimed
here: enough for true local level topology, and not a supplied section
or chart normal-form witness. -/
theorem exists_actual_regular_scalar_projection_chart [CompleteSpace E]
    (f : M → ℝ) (hf : ContMDiff IE IR ∞ f) (p : M) (hp : mfderiv IE IR f p ≠ 0) :
    let D : E →L[ℝ] ℝ := mfderiv IE IR f p
    ∃ e : OpenPartialHomeomorph M (ℝ × LinearMap.ker D.toLinearMap),
      p ∈ e.source ∧ e p = 0 ∧ ∀ q ∈ e.source, f q = f p + (e q).1 := by
  let D : E →L[ℝ] ℝ := mfderiv IE IR f p
  let K := LinearMap.ker D.toLinearMap
  let c := chartAt E p
  let φ := extChartAt IE p
  let x := φ p
  let g : E → ℝ := f ∘ φ.symm
  have hpC : p ∈ φ.source := mem_extChartAt_source p
  have hx : x ∈ φ.target := φ.map_source hpC
  have hpEq : φ.symm x = p := φ.left_inv hpC
  have hO : IsOpen φ.target := isOpen_extChartAt_target p
  have hinv : ContMDiffOn IE IE ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm p
  have hgc : ContDiffOn ℝ ∞ g φ.target := (hf.comp_contMDiffOn hinv).contDiffOn
  have hSD : MDifferentiableAt IE IE φ.symm x :=
    ((hinv x hx).contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
  have hDS : mfderiv IE IE φ.symm x = ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_range_extChartAt_symm (I := IE) (x := p)
    change (mfderivWithin IE IE φ.symm (range IE) x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E at h
    rw [show range (IE) = univ from ModelWithCorners.range_eq_univ IE,mfderivWithin_univ] at h
    exact h
  have hDf : MDifferentiableAt IE IR f (φ.symm x) := hf.mdifferentiableAt (by simp)
  have hgD : fderiv ℝ g x = D := by
    rw [← mfderiv_eq_fderiv]
    let A : E →L[ℝ] ℝ := mfderiv IE IR f (φ.symm x)
    let J : E →L[ℝ] E := mfderiv IE IE φ.symm x
    have hJ : J = ContinuousLinearMap.id ℝ E := hDS
    have hmm : (mfderiv IE IR (f ∘ φ.symm) x : E →L[ℝ] ℝ) = A.comp J :=
      mfderiv_comp x hDf hSD
    rw [hmm,hJ,ContinuousLinearMap.comp_id]
    let F : M → (E →L[ℝ] ℝ) := fun z => mfderiv IE IR f z
    change F (φ.symm x) = F p
    rw [hpEq]
  obtain ⟨L,hL⟩ := exists_actual_scalar_functional_split D hp
  let B : E →L[ℝ] K := (ContinuousLinearMap.snd ℝ ℝ K).comp L.toContinuousLinearMap
  let T : E → ℝ × K := fun y => (g y-f p,B (y-x))
  have hBc : ContDiff ℝ ∞ (fun y : E => B (y-x)) := by
    simpa only [map_sub] using B.contDiff.sub (contDiff_const (c := B x))
  have hTc : ContDiffOn ℝ ∞ T φ.target :=
    (hgc.sub contDiffOn_const).prodMk hBc.contDiffOn
  have hTat : ContDiffAt ℝ ∞ T x := (hTc x hx).contDiffAt (hO.mem_nhds hx)
  have hgF : HasFDerivAt g D x := by
    rw [← hgD]
    exact (((hgc x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hB : HasFDerivAt (fun y => B (y-x)) B x := by
    simpa only [map_sub] using B.hasFDerivAt.sub_const (B x)
  have hDL : D.prod B = L.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    exact Prod.ext (hL u).symm rfl
  have hT : HasFDerivAt T L.toContinuousLinearMap x := hDL ▸ (hgF.sub_const (f p)).prodMk hB
  let a := hTat.toOpenPartialHomeomorph T hT (by simp)
  have ha : x ∈ a.source := hTat.mem_toOpenPartialHomeomorph_source hT (by simp)
  let e := c.trans a
  have he : p ∈ e.source := ⟨mem_chart_source E p,ha⟩
  have hT0 : T x = 0 := by
    change (f (φ.symm x)-f p,B (x-x)) = 0
    rw [hpEq,sub_self,sub_self,map_zero]
    rfl
  change ∃ e : OpenPartialHomeomorph M (ℝ × K), p ∈ e.source ∧ e p = 0 ∧
    ∀ q ∈ e.source, f q = f p + (e q).1
  refine ⟨e,he,hT0,?_⟩
  intro q hq
  change f q = f p + (f (φ.symm (φ q))-f p)
  have hqc : q ∈ φ.source := by
    rw [show φ.source=c.source from extChartAt_source IE p]
    exact hq.1
  rw [φ.left_inv hqc]
  ring

#print axioms exists_actual_regular_scalar_projection_chart
end CannasHarness.Smooth.Ch27ActualRegularChart
