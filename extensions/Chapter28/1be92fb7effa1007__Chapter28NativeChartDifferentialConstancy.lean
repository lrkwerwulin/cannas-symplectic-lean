import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Filter
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28NativeChartDifferentialConstancy

variable {E F M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) 1 M]
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᶠ" => 𝓘(ℝ,F)

/-- Zero native derivative really makes a native C¹ function locally
constant. Work in each true inverse chart on its open target; no
path availability or chart-ball containment is assumed. -/
theorem actualNativeLocallyConstant_of_mfderiv_zero
    (f : M→F) (hf : ContMDiff Iᴹ Iᶠ 1 f)
    (hD : ∀ x : M,(mfderiv Iᴹ Iᶠ f x : E→L[ℝ]F)=0) :
    IsLocallyConstant f := by
  intro S
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  let c := chartAt E x
  let g : E→F := f ∘ c.symm
  have hd (z : E) (hz : z∈c.target) : MDifferentiableAt Iᴹ Iᴹ c.symm z :=
    ((contMDiffOn_chart_symm (I:=Iᴹ) (n:=1) (x:=x)).contMDiffAt
      (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hfd (z : E) : MDifferentiableAt Iᴹ Iᶠ f (c.symm z) :=
    hf.mdifferentiableAt (by simp)
  have hDiff : DifferentiableOn ℝ g c.target := by
    intro z hz
    exact (mdifferentiableAt_iff_differentiableAt.mp ((hfd z).comp z (hd z hz))).differentiableWithinAt
  have hZero : c.target.EqOn (fderiv ℝ g) 0 := by
    intro z hz
    have hC := mfderiv_comp z (hfd z) (hd z hz)
    change (mfderiv Iᴹ Iᶠ g z : E→L[ℝ]F)=
      (mfderiv Iᴹ Iᶠ f (c.symm z) : E→L[ℝ]F).comp
        (mfderiv Iᴹ Iᴹ c.symm z : E→L[ℝ]E) at hC
    have hZ : (mfderiv Iᴹ Iᶠ g z : E→L[ℝ]F)=0 := hC.trans
      ((congrArg (fun A : E→L[ℝ]F↦A.comp (mfderiv Iᴹ Iᴹ c.symm z))
        (hD (c.symm z))).trans (ContinuousLinearMap.zero_comp _))
    change fderiv ℝ g z=0
    exact (mfderiv_eq_fderiv (f:=g) (x:=z)).symm.trans hZ
  let W := c.target∩g ⁻¹' S
  have hW : IsOpen W := c.open_target.isOpen_inter_preimage_of_fderiv_eq_zero hDiff hZero S
  have hCx : x∈c.source := mem_chart_source E x
  have hxW : c x∈W := ⟨c.map_source hCx,by
    change f (c.symm (c x))∈S
    rwa [c.left_inv hCx]⟩
  refine ⟨c.source∩c ⁻¹' W,?_,c.isOpen_inter_preimage hW,⟨hCx,hxW⟩⟩
  intro y hy
  change f y∈S
  have hy' : f (c.symm (c y))∈S := hy.2.2
  rwa [c.left_inv hy.1] at hy'

/-- Equal native derivatives give a genuine constant difference on
the actual connected carrier. A single common value fixes the
constant, without assuming an arbitrary open subset is connected. -/
theorem actualNative_eq_of_mfderiv_eq_at_base [PreconnectedSpace M]
    (f g : M→F) (hf : ContMDiff Iᴹ Iᶠ 1 f) (hg : ContMDiff Iᴹ Iᶠ 1 g)
    (hD : ∀ x : M,(mfderiv Iᴹ Iᶠ f x : E→L[ℝ]F)=mfderiv Iᴹ Iᶠ g x)
    (p : M) (hp : f p=g p) : f=g := by
  let d : M→F := fun x↦f x-g x
  have hDiff : ContDiff ℝ 1 (fun z : F×F↦z.1-z.2) := contDiff_fst.sub contDiff_snd
  have hSmoothSub : ContMDiff 𝓘(ℝ,F×F) Iᶠ 1 (fun z : F×F↦z.1-z.2) := hDiff.contMDiff
  have hd : ContMDiff Iᴹ Iᶠ 1 d := hSmoothSub.comp (hf.prodMk_space hg)
  have hdz (x : M) : (mfderiv Iᴹ Iᶠ d x : E→L[ℝ]F)=0 := by
    let A : E→L[ℝ]F := mfderiv Iᴹ Iᶠ f x
    let B : E→L[ℝ]F := mfderiv Iᴹ Iᶠ g x
    have hA : HasMFDerivAt Iᴹ Iᶠ f x A := (hf.mdifferentiableAt (by simp)).hasMFDerivAt
    have hB : HasMFDerivAt Iᴹ Iᶠ g x B := (hg.mdifferentiableAt (by simp)).hasMFDerivAt
    have hC : HasMFDerivAt Iᴹ Iᶠ d x (A-B) := hA.sub hB
    have hEq : A=B := hD x
    exact hC.mfderiv.trans (sub_eq_zero.mpr hEq)
  have hL := actualNativeLocallyConstant_of_mfderiv_zero d hd hdz
  funext x
  exact sub_eq_zero.mp ((hL.apply_eq_of_preconnectedSpace x p).trans (sub_eq_zero.mpr hp))

end CannasHarness.Chapter28NativeChartDifferentialConstancy
