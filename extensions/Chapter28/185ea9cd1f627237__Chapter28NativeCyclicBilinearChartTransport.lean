import CannasHarness.Chapter28NativeCyclicFixedPairing
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28NativeCyclicFixedPairing

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Both slots of the original coefficient vary by the actual
derivative, as one continuously bilinear coefficient-valued map. -/
theorem cyclicBilinearPullback_contDiffOn {U : Set X}
    {B : X → F →L[ℝ] F →L[ℝ] ℝ} {J : X → E →L[ℝ] F}
    (hB : ContDiffOn ℝ ∞ B U) (hJ : ContDiffOn ℝ ∞ J U) :
    ContDiffOn ℝ ∞ (fun x ↦ cyclicBilinearPullback (B x) (J x)) U := by
  let T : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E F ℝ).flip
  have hT₀ : ContDiff ℝ ∞ (T : (E →L[ℝ] F) → (F →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=(E →L[ℝ] F)) (F:=((F →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ)) T
  have hT : ContDiffOn ℝ ∞ (fun x ↦ T (J x)) U := hT₀.comp_contDiffOn hJ
  exact (hT.clm_comp hB).clm_comp hJ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "Bilin" => (E →L[ℝ] E →L[ℝ] ℝ)

/-- True coefficients of the given native tangent pairing in e:
its base point and both tangent arguments are pulled back by the
actual inverse chart, never by a globally identified tangent. -/
def cyclicNativeBilinearInChart (Ω : M → Bilin) (e : OpenPartialHomeomorph M E) (x : E) : Bilin :=
  cyclicBilinearPullback (Ω (e.symm x))
    (show E →L[ℝ] E from mfderiv IE IE e.symm x)

/-- Genuine all-native-chart smoothness in the curried bilinear
interface, only on each actual target. This is not the stronger
assumption that untrivialized coordinate values Ω(q) vary smoothly. -/
def CyclicNativeBilinearChartSmooth (Ω : M → Bilin) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞ (cyclicNativeBilinearInChart Ω (chartAt E p)) (chartAt E p).target

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

/-- Move actual native coefficients to a true smooth inverse chart.
The chart change and its true Fréchet derivative are related to the
original native jet only on the real open overlap. -/
theorem cyclicNativeBilinearInChart_contDiffOn (Ω : M → Bilin)
    (hΩ : CyclicNativeBilinearChartSmooth Ω) (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn IE IE ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (cyclicNativeBilinearInChart Ω e) e.target := by
  intro x hx
  let p := e.symm x
  let c := chartAt E p
  let U := e.target ∩ e.symm ⁻¹' c.source
  let g : E → E := c ∘ e.symm
  have hU : IsOpen U := e.isOpen_inter_preimage_symm c.open_source
  have hxU : x ∈ U := ⟨hx,mem_chart_source E p⟩
  have hg : ContDiffOn ℝ ∞ g U := by
    have hc : ContMDiffOn IE IE ∞ c c.source := contMDiffOn_chart (I:=IE) (n:=∞)
    exact (hc.comp (he.mono inter_subset_left) (fun _ h ↦ h.2)).contDiffOn
  have hgT : MapsTo g U c.target := fun y hy ↦ c.map_source hy.2
  have hBC : ContDiffOn ℝ ∞ (fun y ↦ cyclicNativeBilinearInChart Ω c (g y)) U :=
    (hΩ p).comp hg hgT
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by simp)
  have hComp := cyclicBilinearPullback_contDiffOn hBC hD
  have hRead (y : E) (hy : y ∈ U) :
      cyclicNativeBilinearInChart Ω e y =
        cyclicBilinearPullback (cyclicNativeBilinearInChart Ω c (g y)) (fderiv ℝ g y) := by
    let L : E →L[ℝ] E := mfderiv IE IE e.symm y
    let D : E →L[ℝ] E := mfderiv IE IE c.symm (g y)
    have hL : HasMFDerivAt IE IE e.symm y L :=
      ((he.contMDiffAt (e.open_target.mem_nhds hy.1)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hcAt : ContMDiffAt IE IE ∞ c.symm (g y) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I:=IE) p) (hgT hy)
    have hD' : HasMFDerivAt IE IE c.symm (g y) D :=
      (hcAt.mdifferentiableAt (by simp)).hasMFDerivAt
    have hG : HasMFDerivAt IE IE g y (fderiv ℝ g y) :=
      ((hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    have hEq : (e.symm : E → M) =ᶠ[𝓝 y] c.symm ∘ g := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact (c.left_inv hz.2).symm
    have hJet : L = D.comp (fderiv ℝ g y) :=
      hL.mfderiv.symm.trans ((hD'.comp y hG).congr_of_eventuallyEq hEq).mfderiv
    have hpt : e.symm y = c.symm (g y) := (c.left_inv hy.2).symm
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg₂ (fun q : M ↦ fun A : E →L[ℝ] E ↦ Ω q (A u) (A v)) hpt hJet
  exact ((hComp.congr hRead).contDiffAt (hU.mem_nhds hxU)).contDiffWithinAt

#print axioms cyclicBilinearPullback_contDiffOn
#print axioms cyclicNativeBilinearInChart_contDiffOn
end CannasHarness.Chapter28NativeCyclicBilinearChartTransport
