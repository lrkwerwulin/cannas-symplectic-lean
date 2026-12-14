import CannasHarness.Chapter28NativeFiniteInvolutionAverage
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeActualInvolutionFixedSlice
open CannasHarness.Chapter28NativeFiniteInvolutionAverage

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "I" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

structure ActualInvolutionFixedSlice (f : M → M) (p : M) where
  chart : OpenPartialHomeomorph M E
  center_mem : p ∈ chart.source
  center_value : chart p = 0
  center_inverse : chart.symm 0 = p
  average_coordinates : ∀ q ∈ chart.source, chart q = nativeFiniteInvolutionAverage f p q
  invariant_source : MapsTo f chart.source chart.source
  entwines : ∀ q ∈ chart.source, chart (f q) = nativeFiniteInvolutionJet f p (chart q)
  chart_contMDiffOn : ContMDiffOn I I ∞ chart chart.source
  inverse_contMDiffAt : ContMDiffAt I I ∞ chart.symm 0
  inverse_jet : HasMFDerivAt I I chart.symm 0 (ContinuousLinearMap.id ℝ E)

theorem actualInvolutionFixedSlice_iff (f : M → M) (p : M)
    (W : ActualInvolutionFixedSlice (E:=E) f p) {q : M} (hq : q ∈ W.chart.source) :
    f q = q ↔ nativeFiniteInvolutionJet f p (W.chart q) = W.chart q := by
  rw [← W.entwines q hq]
  exact ⟨congrArg W.chart,fun h ↦ W.chart.injOn (W.invariant_source hq) hq h⟩

theorem actualInvolutionFixedSlice_inverse_iff (f : M → M) (p : M)
    (W : ActualInvolutionFixedSlice (E:=E) f p) {w : E} (hw : w ∈ W.chart.target) :
    f (W.chart.symm w) = W.chart.symm w ↔ nativeFiniteInvolutionJet f p w = w := by
  have h := actualInvolutionFixedSlice_iff f p W (W.chart.map_target hw)
  rw [W.chart.right_inv hw] at h
  exact h

/-- The actual fixed slice has genuine original differentiable curves
realizing each +1 tangent vector exactly at the center. -/
theorem actualInvolutionFixedSlice_curve (f : M → M) (p : M)
    (W : ActualInvolutionFixedSlice (E:=E) f p) (v : E)
    (hv : nativeFiniteInvolutionJet f p v = v) :
    (∀ᶠ t : ℝ in 𝓝 0, f (W.chart.symm (t • v)) = W.chart.symm (t • v)) ∧
      HasMFDerivAt IR I (fun t : ℝ ↦ W.chart.symm (t • v)) 0
        (ContinuousLinearMap.toSpanSingleton ℝ v) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have h0 : L 0 = (0:E) := map_zero L
  have hZ : (0:E) ∈ W.chart.target := W.center_value ▸ W.chart.map_source W.center_mem
  have hl : ∀ᶠ t : ℝ in 𝓝 0, L t ∈ W.chart.target :=
    L.continuous.continuousAt (h0.symm ▸ W.chart.open_target.mem_nhds hZ)
  refine ⟨hl.mono ?_,?_⟩
  · intro t ht
    exact (actualInvolutionFixedSlice_inverse_iff f p W ht).mpr (by
      change nativeFiniteInvolutionJet f p (t • v) = t • v
      rw [map_smul,hv])
  · have hD : HasMFDerivAt I I W.chart.symm (L 0) (ContinuousLinearMap.id ℝ E) :=
      h0.symm ▸ W.inverse_jet
    exact (hD.comp (0:ℝ) (L.hasFDerivAt.hasMFDerivAt)).congr_mfderiv
      (ContinuousLinearMap.id_comp L)

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

private theorem fixedSlice_preferred_inverse_jet (p : M) :
    HasMFDerivAt I I (chartAt E p).symm (chartAt E p p) (ContinuousLinearMap.id ℝ E) := by
  let b := chartAt E p
  let y := b p
  have hy := b.map_source (mem_chart_source E p)
  have hs : ContMDiffAt I I ∞ (b.symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas («I»:=I) p) hy
  let B : E →L[ℝ] E := mfderiv I I b.symm y
  have hp : b.symm y = p := b.left_inv (mem_chart_source E p)
  have hB : HasMFDerivAt I I (b.symm : E → M) y B :=
    (hs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hb : HasMFDerivAt I I (b : M → E) (b.symm y) (ContinuousLinearMap.id ℝ E) :=
    hp.symm ▸ nativeFiniteInvolutionChart_jet p
  have he : (id : E → E) =ᶠ[𝓝 y] ((b : M → E) ∘ b.symm) := by
    filter_upwards [b.open_target.mem_nhds hy] with w hw
    exact (b.right_inv hw).symm
  have hd : HasMFDerivAt I I (id : E → E) y ((ContinuousLinearMap.id ℝ E).comp B) :=
    (hb.comp y hB).congr_of_eventuallyEq he
  have hId : HasMFDerivAt I I (id : E → E) y (ContinuousLinearMap.id ℝ E) :=
    hasMFDerivAt_id («I»:=I) y
  have hEq : B = ContinuousLinearMap.id ℝ E := calc
    B = (ContinuousLinearMap.id ℝ E).comp B := (ContinuousLinearMap.id_comp B).symm
    _ = mfderiv I I (id : E → E) y := hd.mfderiv.symm
    _ = ContinuousLinearMap.id ℝ E := hId.mfderiv
  exact hB.congr_mfderiv hEq

variable [CompleteSpace E]

/-- Actual local fixed-set coordinates for one literal involution,
with no compact group chart or ambient linearization supplied.
The IFT source is shrunk by the inverse image under this same map. -/
theorem exists_actualInvolutionFixedSlice (f : M → M) (hf : Involutive f)
    (hS : ContMDiff I I ∞ f) (p : M) (hp : f p = p) :
    Nonempty (ActualInvolutionFixedSlice (E:=E) f p) := by
  let b := chartAt E p
  let y := b p
  let A := nativeFiniteInvolutionJet (E:=E) f p
  let g := nativeFiniteInvolutionAverage (E:=E) f p
  let U := b.source ∩ f ⁻¹' b.source
  have hb : p ∈ b.source := mem_chart_source E p
  have hy : y ∈ b.target := b.map_source hb
  have hbyp : b.symm y = p := b.left_inv hb
  have hUp : p ∈ U := ⟨hb,by change f p ∈ b.source; rw [hp]; exact hb⟩
  have hU : IsOpen U := b.open_source.inter (b.open_source.preimage hS.continuous)
  have hG : ContMDiffOn I I ∞ g U := nativeFiniteInvolutionAverage_contMDiffOn f hS p
  have hg : ContMDiffAt I I ∞ g (b.symm y) := hbyp.symm ▸ (hG p hUp).contMDiffAt (hU.mem_nhds hUp)
  have hgD : HasMFDerivAt I I g (b.symm y) (ContinuousLinearMap.id ℝ E) :=
    hbyp.symm ▸ nativeFiniteInvolutionAverage_hasMFDerivAt f hf hS p hp
  have hbS : ContMDiffAt I I ∞ (b.symm : E → M) y :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas («I»:=I) p) hy
  have hbD : HasMFDerivAt I I b.symm y (ContinuousLinearMap.id ℝ E) :=
    fixedSlice_preferred_inverse_jet p
  let F : E → E := g ∘ b.symm
  have hFS : ContDiffAt ℝ ∞ F y := (hg.comp y hbS).contDiffAt
  have hFD : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) y :=
    ((hgD.comp y hbD).congr_mfderiv (ContinuousLinearMap.id_comp _)).hasFDerivAt
  have hFy : F y = 0 := by
    change g (b.symm y) = 0
    rw [hbyp]
    exact nativeFiniteInvolutionAverage_center f p hp
  let J := hFS.toOpenPartialHomeomorph F hFD (by simp)
  have hyJ : y ∈ J.source := hFS.mem_toOpenPartialHomeomorph_source hFD (by simp)
  have hJ0 : J y = 0 := hFy
  have hY : J.symm 0 = y := hJ0 ▸ J.left_inv hyJ
  let e₀ := b.trans J
  have he₀p : p ∈ e₀.source := ⟨hb,hyJ⟩
  let V := f ⁻¹' e₀.source
  have hV : IsOpen V := e₀.open_source.preimage hS.continuous
  let e := e₀.restrOpen V hV
  have hMem : p ∈ e.source := ⟨he₀p,by change f p ∈ e₀.source; rw [hp]; exact he₀p⟩
  have hIn : MapsTo f e.source e.source := by
    intro q hq
    change f q ∈ e₀.source ∩ f ⁻¹' e₀.source
    change q ∈ e₀.source ∩ f ⁻¹' e₀.source at hq
    exact ⟨hq.2,by change f (f q) ∈ e₀.source; rw [hf q]; exact hq.1⟩
  have hChart (q : M) (hq : q ∈ e.source) : e q = g q := by
    change q ∈ e₀.source ∩ f ⁻¹' e₀.source at hq
    change g (b.symm (b q)) = g q
    rw [b.left_inv hq.1.1]
  have hEq : e p = 0 := (hChart p hMem).trans (nativeFiniteInvolutionAverage_center f p hp)
  have hInvS : ContDiffAt ℝ ∞ (J.symm : E → E) (F y) := hFS.to_localInverse hFD (by simp)
  have hStrict := hFS.hasStrictFDerivAt' hFD (by simp)
  have hInvD : HasFDerivAt (J.symm : E → E) (ContinuousLinearMap.id ℝ E) (F y) :=
    hStrict.to_localInverse.hasFDerivAt
  have hCompS : ContMDiffAt I I ∞ e.symm 0 := by
    have hB : ContMDiffAt I I ∞ (b.symm : E → M) (J.symm 0) := hY.symm ▸ hbS
    exact hB.comp 0 (hFy ▸ hInvS.contMDiffAt)
  have hCompD : HasMFDerivAt I I e.symm 0 (ContinuousLinearMap.id ℝ E) := by
    have hB : HasMFDerivAt I I (b.symm : E → M) (J.symm 0) (ContinuousLinearMap.id ℝ E) :=
      hY.symm ▸ hbD
    have hI : HasMFDerivAt I I (J.symm : E → E) 0 (ContinuousLinearMap.id ℝ E) :=
      hFy ▸ hInvD.hasMFDerivAt
    exact (hB.comp (0:E) hI).congr_mfderiv (ContinuousLinearMap.id_comp _)
  refine ⟨⟨e,hMem,hEq,hEq ▸ e.left_inv hMem,hChart,hIn,?_,?_,hCompS,hCompD⟩⟩
  · intro q hq
    rw [hChart _ (hIn hq), hChart _ hq]
    exact nativeFiniteInvolutionAverage_equivariant f hf hS p hp q
  · apply (hG.mono ?_).congr hChart
    intro q hq
    change q ∈ e₀.source ∩ f ⁻¹' e₀.source at hq
    exact ⟨hq.1.1,hq.2.1⟩

#print axioms actualInvolutionFixedSlice_iff
#print axioms actualInvolutionFixedSlice_inverse_iff
#print axioms actualInvolutionFixedSlice_curve
#print axioms exists_actualInvolutionFixedSlice
end CannasHarness.Chapter28NativeActualInvolutionFixedSlice
