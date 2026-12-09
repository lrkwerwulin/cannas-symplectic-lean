import CannasHarness.CodexAIGCChapter23QuotientChartOverlap

/-! Cannas da Silva §23.2 PDF152:b005–006 and PDF153:b001:
the actual orbit quotient of a regular zero level with free compact action
has a smooth atlas in its existing quotient topology, and the true
quotient projection is smooth in that atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23ProperSlice
open Ch23MomentImage

section Generic
/-- Retain the actual slice and projection formulas behind each quotient
chart; H is the fixed common Euclidean parameter model. -/
structure NativeOrbitChartData (D G E X H : Type*)
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Group G] [TopologicalSpace G] [ChartedSpace D G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    [MulAction G X] [NormedAddCommGroup H] [NormedSpace ℝ H] (b : (Quotient (MulAction.orbitRel G X))) where
  K : Submodule ℝ E
  A : H ≃L[ℝ] K
  product : OpenPartialHomeomorph (G × K) X
  chart : OpenPartialHomeomorph (Quotient (MulAction.orbitRel G X)) K
  center : b ∈ chart.source
  sourceProduct : product.source = univ ×ˢ chart.target
  preimageChart : (Quotient.mk (MulAction.orbitRel G X)) ⁻¹' chart.source = product.target
  read : ∀ x ∈ product.target, chart ((Quotient.mk (MulAction.orbitRel G X)) x) = (product.symm x).2
  write : ∀ w ∈ chart.target, chart.symm w = (Quotient.mk (MulAction.orbitRel G X)) (product (1,w))
  smoothProduct : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞ product product.source
  smoothProductInv : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞ product.symm product.target

variable {D G E X H : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  [MulAction G X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "B" => Quotient (MulAction.orbitRel G X)
local notation "π" => Quotient.mk (MulAction.orbitRel G X)

/-- Charted space installed on the real quotient with its existing
topology; the atlas consists of all chosen native recoded slice charts. -/
@[implicit_reducible] def nativeOrbitQuotientChartedSpace
    (s : ∀ b : B, NativeOrbitChartData D G E X H b) : ChartedSpace H B where
  atlas := range (fun b ↦ recodeOrbitChart (s b).A (s b).chart)
  chartAt b := recodeOrbitChart (s b).A (s b).chart
  mem_chart_source b := by rw [recodeOrbitChart_source]; exact (s b).center
  chart_mem_atlas b := mem_range_self b

theorem nativeOrbitQuotientIsManifold
    (s : ∀ b : B, NativeOrbitChartData D G E X H b) :
    letI := nativeOrbitQuotientChartedSpace s
    IsManifold 𝓘(ℝ,H) ∞ B := by
  letI := nativeOrbitQuotientChartedSpace s
  apply isManifold_of_contDiffOn
  intro u v hu hv
  obtain ⟨b,rfl⟩ := hu
  obtain ⟨c,rfl⟩ := hv
  have hs := nativeOrbitQuotientTransition_contDiffOn (s b).product (s c).product
    (s b).chart (s c).chart (s b).sourceProduct (s b).write (s c).preimageChart
    (s c).read (s b).smoothProduct (s c).smoothProductInv
  have hr := recodeOrbitChart_transition_contDiffOn (s b).A (s c).A (s b).chart (s c).chart hs
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    Function.comp_id, Function.id_comp, preimage_id, inter_univ] using hr

/-- The actual native quotient projection is smooth for this very atlas,
computed by the second component of each actual saturated product. -/
theorem nativeOrbitQuotientProjection_contMDiff
    (s : ∀ b : B, NativeOrbitChartData D G E X H b) :
    letI := nativeOrbitQuotientChartedSpace s
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ (π : X → B) := by
  letI := nativeOrbitQuotientChartedSpace s
  letI := nativeOrbitQuotientIsManifold s
  intro x
  let b := π x
  let v := s b
  let c := recodeOrbitChart v.A v.chart
  have hc : b ∈ c.source := by rw [recodeOrbitChart_source]; exact v.center
  have hx : x ∈ v.product.target := by
    rw [← v.preimageChart]
    exact v.center
  have hproj : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) 𝓘(ℝ,v.K) ∞
     (Prod.snd : G × v.K → v.K) := contMDiff_snd
  have hread' : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,H) ∞
      (fun y ↦ v.A.symm (v.product.symm y).2) v.product.target :=
    v.A.symm.contDiff.contMDiff.comp_contMDiffOn
      (hproj.comp_contMDiffOn v.smoothProductInv)
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ (c ∘ π) x := by
    apply (hread' _ hx |>.contMDiffAt (v.product.open_target.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [v.product.open_target.mem_nhds hx] with y hy
    change recodeOrbitChart v.A v.chart (π y) = v.A.symm (v.product.symm y).2
    rw [recodeOrbitChart_apply,v.read y hy]
  have hct : c b ∈ c.target := c.map_source hc
  have hback := (contMDiffOn_chart_symm (I := 𝓘(ℝ,H)) (x := b) (n := ∞) _ hct).contMDiffAt
    (c.open_target.mem_nhds hct)
  have hcomp := hback.comp x he
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [v.product.open_target.mem_nhds hx] with y hy
  have hp : π y ∈ c.source := by
    rw [recodeOrbitChart_source]
    change y ∈ π ⁻¹' v.chart.source
    rwa [v.preimageChart]
  exact (c.left_inv hp).symm

/-- Formula for the actually installed chart around any orbit. -/
theorem nativeOrbitQuotientChartAt_apply
    (s : ∀ b : B, NativeOrbitChartData D G E X H b) (b : B) (x : X)
    (hx : x ∈ (s b).product.target) :
    letI := nativeOrbitQuotientChartedSpace s
    chartAt H b (π x) = (s b).A.symm ((s b).product.symm x).2 := by
  letI := nativeOrbitQuotientChartedSpace s
  change recodeOrbitChart (s b).A (s b).chart (π x) = _
  rw [recodeOrbitChart_apply, (s b).read x hx]

#print axioms nativeOrbitQuotientChartAt_apply
#print axioms nativeOrbitQuotientChartedSpace
#print axioms nativeOrbitQuotientIsManifold
#print axioms nativeOrbitQuotientProjection_contMDiff
end Generic

section Level
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
variable (μ : M → D →L[ℝ] ℝ)
local notation "Z" => {x : M // μ x = 0}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ Q - Module.finrank ℝ D))

/-- Chosen actual saturated slice data covering every quotient point. -/
private theorem nonempty_regularZeroNativeOrbitData (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI : MulAction G Z := zeroLevelAction h
    ∀ b : Quotient (MulAction.orbitRel G Z), Nonempty (NativeOrbitChartData D G Q Z H b) := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
  letI : MulAction G Z := zeroLevelAction h
  let a := regularZeroSmoothAction ψ η μ h hr
  intro b
  let p := b.out
  have hp : Quotient.mk (MulAction.orbitRel G Z) p = b := Quotient.out_eq b
  obtain ⟨K,W,d,c,hK,hW,hW0,hd,hp',he,hF,hI,hci,hcp,hct,hpre,hco,hcinv⟩ :=
    (exists_regularZeroOrbitQuotientChart ψ η μ h hr p (hf p)).2.2
  have hA : H ≃L[ℝ] K := orbitComplementModel (orbitLinear a p)
    (regularZeroSmoothAction_orbit_injective ψ η μ h hr p) K hK
  rw [hp] at hcp
  rw [← hct] at hd
  have hcinv' : ∀ w ∈ c.target, c.symm w = Quotient.mk (MulAction.orbitRel G Z) (chartSlice p K w) := by
    simpa only [hct] using hcinv
  exact ⟨{
    K := K
    A := hA
    product := d
    chart := c
    center := hcp
    sourceProduct := hd
    preimageChart := hpre
    read := hco
    write := nativeOrbitQuotientIdentitySlice_eq (chartSlice p K) d c hd he hcinv'
    smoothProduct := hF
    smoothProductInv := hI }⟩

/-- Chosen actual saturated slice data covering every quotient point. -/
def regularZeroNativeOrbitData (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI : MulAction G Z := zeroLevelAction h
    ∀ b : Quotient (MulAction.orbitRel G Z), NativeOrbitChartData D G Q Z H b := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI : MulAction G Z := zeroLevelAction h
  intro b
  exact Classical.choice (nonempty_regularZeroNativeOrbitData ψ η μ h hr hf b)

/-- The actual quotient's smooth charted structure, built on its existing quotient topology. -/
@[implicit_reducible] def regularZeroNativeQuotientChartedSpace
    (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1) :
    letI : MulAction G Z := zeroLevelAction h
    ChartedSpace H (Quotient (MulAction.orbitRel G Z)) := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  exact nativeOrbitQuotientChartedSpace (regularZeroNativeOrbitData ψ η μ h hr hf)

/-- The actual native orbit quotient is a smooth manifold in the installed atlas. -/
theorem regularZeroNativeQuotientIsManifold
    (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    IsManifold 𝓘(ℝ,H) ∞ (Quotient (MulAction.orbitRel G Z)) := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  exact nativeOrbitQuotientIsManifold (regularZeroNativeOrbitData ψ η μ h hr hf)

/-- The real quotient map is smooth, no supplied quotient atlas assumed. -/
theorem regularZeroNativeQuotientProjection_contMDiff
    (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    ContMDiff 𝓘(ℝ,Q) 𝓘(ℝ,H) ∞ (Quotient.mk (MulAction.orbitRel G Z)) := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  exact nativeOrbitQuotientProjection_contMDiff (regularZeroNativeOrbitData ψ η μ h hr hf)

omit [CompactSpace G] [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space M] in
/-- With the standard ambient second-countability hypothesis, the same
literal quotient topology is second countable; no new topology is imposed. -/
theorem regularZeroNativeQuotient_secondCountable [SecondCountableTopology M]
    (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val)) :
    letI : MulAction G Z := zeroLevelAction h
    SecondCountableTopology (Quotient (MulAction.orbitRel G Z)) := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  let a := regularZeroSmoothAction ψ η μ h hr
  haveI : ContinuousSMul G Z := ⟨a.smooth.continuous⟩
  haveI : SecondCountableTopology Z := TopologicalSpace.Subtype.secondCountableTopology {x : M | μ x = 0}
  exact ContinuousConstSMul.secondCountableTopology

#print axioms regularZeroNativeQuotient_secondCountable
#print axioms regularZeroNativeOrbitData
#print axioms regularZeroNativeQuotientChartedSpace
#print axioms regularZeroNativeQuotientIsManifold
#print axioms regularZeroNativeQuotientProjection_contMDiff
end Level

end CannasHarness.Smooth.Ch23ProperSlice
