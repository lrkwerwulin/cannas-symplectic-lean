import CannasHarness.Chapter28NativeCyclicBilinearChartTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeInclusionBilinearChartPullback
open CannasHarness.Chapter28NativeCyclicFixedPairing
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport

variable {E F N C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace C] [ChartedSpace F C]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "BilinF" => (F →L[ℝ] F →L[ℝ] ℝ)

/-- Pull back in both slots by the actual native derivative, before
choosing any of the source or target coordinate charts. -/
def nativeBilinearPullbackAlong (f : N → C) (Ω : C → BilinF) (x : N) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  cyclicBilinearPullback (Ω (f x)) (show E →L[ℝ] F from mfderiv IE IF f x)

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ N]
  [IsManifold (modelWithCornersSelf ℝ F) ∞ C]

/-- On the genuine source-chart points whose physical image is in the
target chart, extract both the actual native derivative factorization
and the full change of both coefficient slots. The two model spaces
need not agree and f need not be an inverse chart or a diffeomorphism. -/
theorem nativeBilinearPullbackAlong_chartWindow
    (f : N → C) (hf : ContMDiff IE IF ∞ f) (Ω : C → BilinF) (p : N) (q : C) :
    let c := chartAt E p
    let b := chartAt F q
    let U := c.target ∩ c.symm ⁻¹' (f ⁻¹' b.source)
    let g := (b : C → F) ∘ (f ∘ c.symm)
    IsOpen U ∧ MapsTo g U b.target ∧ ContDiffOn ℝ ∞ g U ∧
      (∀ x ∈ U,
        let d : E →L[ℝ] F := mfderiv IE IF f (c.symm x)
        let a : E →L[ℝ] E := mfderiv IE IE c.symm x
        let k : F →L[ℝ] F := mfderiv IF IF b.symm (g x)
        d.comp a = k.comp (fderiv ℝ g x)) ∧
      EqOn (cyclicNativeBilinearInChart (nativeBilinearPullbackAlong (E:=E) (F:=F) f Ω) c)
        (fun x ↦ cyclicBilinearPullback (cyclicNativeBilinearInChart Ω b (g x)) (fderiv ℝ g x)) U := by
  let c := chartAt E p
  let b := chartAt F q
  let U := c.target ∩ c.symm ⁻¹' (f ⁻¹' b.source)
  let g := (b : C → F) ∘ (f ∘ c.symm)
  have hU : IsOpen U := c.isOpen_inter_preimage_symm (b.open_source.preimage hf.continuous)
  have hMap : MapsTo g U b.target := fun _ hx => b.map_source hx.2
  have hc : ContMDiffOn IE IE ∞ c.symm c.target := contMDiffOn_chart_symm (I:=IE) (n:=∞)
  have hA : ContMDiffOn IE IF ∞ (f ∘ c.symm) U := hf.comp_contMDiffOn (hc.mono inter_subset_left)
  have hb : ContMDiffOn IF IF ∞ b b.source := contMDiffOn_chart (I:=IF) (n:=∞)
  have hg : ContDiffOn ℝ ∞ g U := (hb.comp hA (fun _ hx => hx.2)).contDiffOn
  have hKit (x : E) (hx : x ∈ U) :
      let d : E →L[ℝ] F := mfderiv IE IF f (c.symm x)
      let a : E →L[ℝ] E := mfderiv IE IE c.symm x
      let k : F →L[ℝ] F := mfderiv IF IF b.symm (g x)
      let G := fderiv ℝ g x
      d.comp a = k.comp G ∧
        cyclicNativeBilinearInChart (nativeBilinearPullbackAlong (E:=E) (F:=F) f Ω) c x =
          cyclicBilinearPullback (cyclicNativeBilinearInChart Ω b (g x)) G := by
    let d : E →L[ℝ] F := mfderiv IE IF f (c.symm x)
    let a : E →L[ℝ] E := mfderiv IE IE c.symm x
    let k : F →L[ℝ] F := mfderiv IF IF b.symm (g x)
    let G := fderiv ℝ g x
    have ha : HasMFDerivAt IE IE c.symm x a :=
      ((hc.contMDiffAt (c.open_target.mem_nhds hx.1)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hd : HasMFDerivAt IE IF f (c.symm x) d := (hf.mdifferentiableAt (by simp)).hasMFDerivAt
    have hk0 : ContMDiffAt IF IF ∞ b.symm (g x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I:=IF) q) (hMap hx)
    have hk : HasMFDerivAt IF IF b.symm (g x) k := (hk0.mdifferentiableAt (by simp)).hasMFDerivAt
    have hG : HasMFDerivAt IE IF g x G :=
      ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    have hEq : f ∘ c.symm =ᶠ[𝓝 x] b.symm ∘ g := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (b.left_inv hy.2).symm
    have hJet : d.comp a = k.comp G :=
      (hd.comp x ha).mfderiv.symm.trans ((hk.comp x hG).congr_of_eventuallyEq hEq).mfderiv
    have hPt : f (c.symm x) = b.symm (g x) := (b.left_inv hx.2).symm
    refine ⟨hJet,?_⟩
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change Ω (f (c.symm x)) ((d.comp a) u) ((d.comp a) v) =
      Ω (b.symm (g x)) ((k.comp G) u) ((k.comp G) v)
    exact congrArg₂ (fun (z : C) (A : E →L[ℝ] F) => Ω z (A u) (A v)) hPt hJet
  exact ⟨hU,hMap,hg,fun x hx => (hKit x hx).1,fun x hx => (hKit x hx).2⟩

/-- Target coefficient smoothness gives true source coefficient
smoothness locally at every chart point, using the actual image
chart at that point. No assumption on the untrivialized coefficients. -/
theorem nativeBilinearPullbackAlong_nativeSmooth (f : N → C) (hf : ContMDiff IE IF ∞ f)
    (Ω : C → BilinF) (hΩ : CyclicNativeBilinearChartSmooth Ω) :
    CyclicNativeBilinearChartSmooth (nativeBilinearPullbackAlong (E:=E) (F:=F) f Ω) := by
  intro p x hx
  let c := chartAt E p
  let q := f (c.symm x)
  let b := chartAt F q
  let U := c.target ∩ c.symm ⁻¹' (f ⁻¹' b.source)
  let g := (b : C → F) ∘ (f ∘ c.symm)
  obtain ⟨hU,hMap,hg,_,hEq⟩ := nativeBilinearPullbackAlong_chartWindow f hf Ω p q
  have hxU : x ∈ U := ⟨hx,mem_chart_source F q⟩
  have hOpen : IsOpen U := hU
  have hg' : ContDiffOn ℝ ∞ g U := hg
  have hBC : ContDiffOn ℝ ∞ (fun y ↦ cyclicNativeBilinearInChart Ω b (g y)) U :=
    (hΩ q).comp hg' hMap
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg'.fderiv_of_isOpen hOpen (by simp)
  have hCoe := cyclicBilinearPullback_contDiffOn hBC hD
  exact ((hCoe.congr hEq).contDiffAt (hOpen.mem_nhds hxU)).contDiffWithinAt

#print axioms nativeBilinearPullbackAlong
#print axioms nativeBilinearPullbackAlong_chartWindow
#print axioms nativeBilinearPullbackAlong_nativeSmooth
end CannasHarness.Chapter28NativeInclusionBilinearChartPullback
