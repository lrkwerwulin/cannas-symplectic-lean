import CannasHarness.Chapter30ActualSmoothOpenSubmersionChart
import CannasHarness.CodexAIGCChapter01Manifold

/-! The true native regular moment source is smoothly a local product,
with its literal clock as first coordinate and its actual tangent
kernel as complementary model. No prescribed level atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- An actual regular native point has a genuine C∞ open product
chart. The complementary factor is the original derivative kernel
at the original point, not a supplied level manifold. -/
theorem actual_smooth_native_moment_projection
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (p : M)
    (hP : Surjective (mfderiv IE IF f p)) :
    let D : E→L[ℝ]F := mfderiv IE IF f p
    let K := LinearMap.ker D.toLinearMap
    ∃ a : OpenPartialHomeomorph M (F×K),
      p∈a.source ∧ a p=(0,0) ∧
      ContMDiffOn IE 𝓘(ℝ,F×K) ∞ a a.source ∧
      ContMDiffOn 𝓘(ℝ,F×K) IE ∞ a.symm a.target ∧
      ∀ q∈a.source, f q=f p+(a q).1 := by
  let c := chartAt E p
  let φ := extChartAt IE p
  let x := φ p
  let g : E→F := f ∘ φ.symm
  have hpC : p∈φ.source := mem_extChartAt_source p
  have hx : x∈φ.target := φ.map_source hpC
  have hpEq : φ.symm x=p := φ.left_inv hpC
  have hO : IsOpen φ.target := isOpen_extChartAt_target p
  have hinv : ContMDiffOn IE IE ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm p
  have hgc : ContDiffOn ℝ ∞ g φ.target := (hf.comp_contMDiffOn hinv).contDiffOn
  have hSD : MDifferentiableAt IE IE φ.symm x :=
    ((hinv x hx).contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
  have hDS : mfderiv IE IE φ.symm x=ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_range_extChartAt_symm (I:=IE) (x:=p)
    change (mfderivWithin IE IE φ.symm (range IE) x:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E at h
    rw [show range IE=univ from ModelWithCorners.range_eq_univ IE,mfderivWithin_univ] at h
    exact h
  have hDf : MDifferentiableAt IE IF f (φ.symm x) := hf.mdifferentiableAt (by simp)
  let D : E→L[ℝ]F := mfderiv IE IF f p
  have hgD : fderiv ℝ g x=D := by
    rw [←mfderiv_eq_fderiv]
    let A : E→L[ℝ]F := mfderiv IE IF f (φ.symm x)
    let J : E→L[ℝ]E := mfderiv IE IE φ.symm x
    have hJ : J=ContinuousLinearMap.id ℝ E := hDS
    have hChain : (mfderiv IE IF (f∘φ.symm) x:E→L[ℝ]F)=A.comp J :=
      mfderiv_comp x hDf hSD
    rw [hChain,hJ,ContinuousLinearMap.comp_id]
    let S : M→(E→L[ℝ]F) := fun z => mfderiv IE IF f z
    change S (φ.symm x)=S p
    rw [hpEq]
  have hD : Surjective (fderiv ℝ g x) := hgD.symm ▸ hP
  have hData := actual_submersion_Cinfty_open_product_projection g φ.target hO x hx hgc hD
  dsimp only at hData
  rw [hgD] at hData
  obtain ⟨b,hb,hb0,hbU,hbs,hbsi,hShape⟩ := hData
  let a := c.trans b
  have hpA : p∈a.source := ⟨mem_chart_source E p,hb⟩
  have hps : a p=(0,0) := hb0
  have hcs : ContMDiffOn IE IE ∞ c c.source := contMDiffOn_chart
  have hcsi : ContMDiffOn IE IE ∞ c.symm c.target := contMDiffOn_chart_symm
  have has : ContMDiffOn IE 𝓘(ℝ,F×LinearMap.ker D.toLinearMap) ∞ a a.source :=
    hbs.contMDiffOn.comp (hcs.mono (fun (_ : M) (h : _∈a.source) => h.1)) (fun _ h => h.2)
  have hasi : ContMDiffOn 𝓘(ℝ,F×LinearMap.ker D.toLinearMap) IE ∞ a.symm a.target :=
    hcsi.comp (hbsi.contMDiffOn.mono (fun _ (h : _∈a.target) => h.1)) (fun _ h => h.2)
  refine ⟨a,hpA,hps,has,hasi,fun q hq => ?_⟩
  have hq' : g (c q)=f q := congrArg f (c.left_inv hq.1)
  have hp' : g x=f p := congrArg f hpEq
  exact hq'.symm.trans ((hShape (c q) hq.2).trans (congrArg (fun v => v+(a q).1) hp'))

#print axioms actual_smooth_native_moment_projection
end CannasHarness.Smooth.Ch30BookCircle
