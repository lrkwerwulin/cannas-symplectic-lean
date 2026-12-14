import CannasHarness.Chapter28NativeCyclicInvariantFixedWindow

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28NativeCyclicSmoothConjugacy
open CannasHarness.Chapter28NativeCyclicWeightedAverage
open CannasHarness.Chapter28NativeCyclicInvariantFixedWindow
open CannasHarness.Chapter28NativeFiniteInvolutionAverage

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
local notation "I" => 𝓘(ℝ,E)

/-- The very same weighted sum is smooth at each coordinate point
where the entire genuine finite orbit stays in the preferred chart. -/
theorem nativeCyclicWeighted_preferredModel_contDiffAt (f : M → M) (hf : ContMDiff I I ∞ f)
    (m : ℕ) (p : M) (x : E) (hx : x ∈ (chartAt E p).target)
    (hOrb : (chartAt E p).symm x ∈ nativeCyclicWindowCore f m (chartAt E p).source) :
    ContDiffAt ℝ ∞ (nativeCyclicWeightedAverage (E:=E) f m p ∘ (chartAt E p).symm) x := by
  let b := chartAt E p
  let A := nativeCyclicJet (E:=E) f p
  let B := A^(m-1)
  let c := nativeFiniteInvolutionCentered (E:=E) p
  let L (j : ℕ) (v : E) : E := (B^j) (c ((f^[j]) (b.symm v)))
  have hb : ContMDiffAt I I ∞ (b.symm : E → M) x :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas («I»:=I) p) hx
  have hL (j : ℕ) (hj : j ∈ Finset.range m) : ContDiffAt ℝ ∞ (L j) x := by
    let q := (f^[j]) (b.symm x)
    have hq : q ∈ b.source := hOrb j hj
    have hs : ContDiff ℝ ∞ (fun v : E ↦ v-b p) := contDiff_id.sub contDiff_const
    have hc : ContMDiffAt I I ∞ c q :=
      hs.contMDiff.contMDiffAt.comp q
        (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas («I»:=I) p) hq)
    have hct : ContMDiffAt I I ∞ (c ∘ (f^[j]) ∘ b.symm) x :=
      hc.comp x ((hf.iterate j).contMDiffAt.comp x hb)
    exact ((B^j).contMDiff.contMDiffAt.comp x hct).contDiffAt
  exact (ContDiffAt.sum (s:=Finset.range m) hL).const_smul _

variable [CompleteSpace E]

/-- Shrink the original invariant fixed window in its unchanged
coordinates. The same actual weighted chart and its actual inverse
are now native C∞ at every point of their respective open domains.
Only the derivative of the ordinary local model map is used in the
open invertibility argument. -/
theorem actualCyclicFixedWindow_smooth_restriction (f : M → M) (hf : ContMDiff I I ∞ f)
    (m : ℕ) (hm : 0 < m) (hfm : f^[m]=id) (p : M) (hp : f p=p)
    (W : ActualCyclicFixedWindow (E:=E) f m p) :
    ∃ N : ActualCyclicFixedWindow (E:=E) f m p,
      N.chart.source ⊆ W.chart.source ∧ N.chart.target ⊆ W.chart.target ∧
      (N.chart : M → E) = W.chart ∧ (N.chart.symm : E → M) = W.chart.symm ∧
      ContMDiffOn I I ∞ N.chart N.chart.source ∧ ContMDiffOn I I ∞ N.chart.symm N.chart.target := by
  let b := chartAt E p
  let y := b p
  let G : M → E := nativeCyclicWeightedAverage f m p
  let F : E → E := G ∘ b.symm
  have hExs : (⇑(extChartAt I p).symm) = (b.symm : E → M) := by
    rw [extChartAt_coe_symm]
    rfl
  have hY : extChartAt I p p = y := rfl
  have hFM : (nativeCyclicWeightedModelMap f m p : E → E) = F := by
    unfold nativeCyclicWeightedModelMap
    rw [hExs]
  obtain ⟨hS,hD⟩ := nativeCyclicWeightedModelMap_center_data f hf m hm hfm p hp
  have hFS : ContDiffAt ℝ ∞ F y := by simpa only [hFM,hY] using hS
  have hFD : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) y := by
    simpa only [hFM,hY,ContinuousLinearEquiv.coe_refl] using hD
  let K : Set E := {v | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ F v}
  have hKin : K ∈ 𝓝 y := by
    have hOp : {L : E →L[ℝ] E | ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = L} ∈
        𝓝 (fderiv ℝ F y) := by
      rw [hFD.fderiv]
      exact (ContinuousLinearEquiv.refl ℝ E).nhds
    exact (hFS.continuousAt_fderiv (by simp)).preimage_mem_nhds hOp
  obtain ⟨V,hVK,hVo,hyV⟩ := mem_nhds_iff.mp hKin
  let U₀ := W.chart.source ∩ (b.source ∩ b ⁻¹' V)
  have hU₀ : IsOpen U₀ := W.chart.open_source.inter (b.isOpen_inter_preimage hVo)
  have hp₀ : p ∈ U₀ := ⟨W.center_mem,mem_chart_source E p,hyV⟩
  let U := nativeCyclicWindowCore f m U₀
  have hU : IsOpen U := nativeCyclicWindowCore_open f hf.continuous m U₀ hU₀
  have hpU : p ∈ U := by
    intro j _
    rw [Function.iterate_fixed hp j]
    exact hp₀
  let J := W.chart.restrOpen U hU
  have hJq (q : M) (hq : q ∈ J.source) : q ∈ U₀ :=
    nativeCyclicWindowCore_subset f m hm U₀ hq.2
  have hJS : MapsTo f J.source J.source := fun q hq ↦
    ⟨W.invariant_source hq.1,nativeCyclicWindowCore_invariant f m hm hfm U₀ hq.2⟩
  have hOrg (q : M) (hq : q ∈ J.source) : q ∈ nativeCyclicWindowCore f m b.source :=
    fun j hj ↦ (hq.2 j hj).2.1
  have hSmoothF (q : M) (hq : q ∈ J.source) : ContDiffAt ℝ ∞ F (b q) := by
    have hB := (hJq q hq).2.1
    have hOrb : b.symm (b q) ∈ nativeCyclicWindowCore f m b.source :=
      (b.left_inv hB).symm ▸ hOrg q hq
    exact nativeCyclicWeighted_preferredModel_contDiffAt f hf m p (b q) (b.map_source hB) hOrb
  let N : ActualCyclicFixedWindow (E:=E) f m p :=
    ⟨J,⟨W.center_mem,hpU⟩,W.center_zero,W.center_inverse,hJS,
      fun q hq ↦ W.weighted_coordinates q hq.1,fun q hq ↦ W.entwines q hq.1,
      W.chart_smoothAt_center,W.inverse_smoothAt_center,W.chart_jet,W.inverse_jet⟩
  refine ⟨N,fun _ hq ↦ hq.1,fun _ hv ↦ hv.1,rfl,rfl,?_,?_⟩
  · intro q hq
    have hB : q ∈ b.source := (hJq q hq).2.1
    have hb : ContMDiffAt I I ∞ (b : M → E) q :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas («I»:=I) p) hB
    have hEq : (J : M → E) =ᶠ[𝓝 q] F ∘ b := by
      filter_upwards [J.open_source.mem_nhds hq] with a ha
      change W.chart a = G (b.symm (b a))
      rw [b.left_inv (hJq a ha).2.1]
      exact W.weighted_coordinates a ha.1
    exact (((hSmoothF q hq).contMDiffAt.comp q hb).congr_of_eventuallyEq hEq).contMDiffWithinAt
  · intro v hv
    let q := J.symm v
    let P := b.symm.trans W.chart
    have hq : q ∈ J.source := J.map_target hv
    have hB : q ∈ b.source := (hJq q hq).2.1
    have hvP : v ∈ P.target := ⟨hv.1,hB⟩
    have hPx : P.symm v = b q := rfl
    have hEq : (P : E → E) =ᶠ[𝓝 (b q)] F := by
      have hxP : b q ∈ P.source := P.map_target hvP
      filter_upwards [P.open_source.mem_nhds hxP] with x hx
      exact W.weighted_coordinates (b.symm x) hx.2
    have hs := hSmoothF q hq
    obtain ⟨L,hL⟩ := hVK (hJq q hq).2.2
    have hFD' : HasFDerivAt F (L : E →L[ℝ] E) (b q) :=
      hL.symm ▸ (hs.differentiableAt (by simp)).hasFDerivAt
    have hP' : HasFDerivAt P (L : E →L[ℝ] E) (P.symm v) := by
      rw [hPx]
      exact hFD'.congr_of_eventuallyEq hEq
    have hPs : ContDiffAt ℝ ∞ (P : E → E) (P.symm v) := by
      rw [hPx]
      exact hs.congr_of_eventuallyEq hEq
    have hInv := P.contDiffAt_symm hvP hP' hPs
    have hb : ContMDiffAt I I ∞ (b.symm : E → M) (P.symm v) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas («I»:=I) p) (hPx.symm ▸ b.map_source hB)
    have hEq' : (J.symm : E → M) =ᶠ[𝓝 v] b.symm ∘ P.symm := by
      filter_upwards [P.open_target.mem_nhds hvP] with x hx
      exact (b.left_inv hx.2).symm
    exact ((hb.comp v hInv.contMDiffAt).congr_of_eventuallyEq hEq').contMDiffWithinAt

/-- A genuine arbitrary-jet finite-order native smooth conjugacy,
including the true invariant open domain and the whole inverse. -/
theorem exists_actualCyclicSmoothConjugacy (f : M → M) (hf : ContMDiff I I ∞ f)
    (m : ℕ) (hm : 0 < m) (hfm : f^[m]=id) (p : M) (hp : f p=p) :
    ∃ W : ActualCyclicFixedWindow (E:=E) f m p,
      ContMDiffOn I I ∞ W.chart W.chart.source ∧ ContMDiffOn I I ∞ W.chart.symm W.chart.target := by
  obtain ⟨W⟩ := exists_actualCyclicFixedWindow f hf m hm hfm p hp
  obtain ⟨N,_,_,_,_,hF,hG⟩ := actualCyclicFixedWindow_smooth_restriction f hf m hm hfm p hp W
  exact ⟨N,hF,hG⟩

#print axioms nativeCyclicWeighted_preferredModel_contDiffAt
#print axioms actualCyclicFixedWindow_smooth_restriction
#print axioms exists_actualCyclicSmoothConjugacy
end CannasHarness.Chapter28NativeCyclicSmoothConjugacy
