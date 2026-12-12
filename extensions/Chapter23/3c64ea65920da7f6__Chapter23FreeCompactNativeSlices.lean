import CannasHarness.CodexAIGCChapter23NativeQuotientAtlas
import CannasHarness.CodexAIGCChapter23FreeRegular
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch23FreeCompact
open Ch23MomentImage Ch23ProperSlice
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G]
  [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ D))

/-- Actual pointwise freeness is all that is supplied. The orbit derivative,
local product, full compact-group saturation, smooth inverse and ORIGINAL
orbit quotient chart are all constructed, with no symplectic/moment input. -/
theorem exists_free_native_quotient_chart (ψ : SmoothAction D G E M) (p : M)
    (hfree : ∀ g : G, ψ.action g p = p → g = 1) :
    letI : MulAction G M := ψ.toMulAction
    let B := Quotient (MulAction.orbitRel G M)
    let π := Quotient.mk (MulAction.orbitRel G M)
    T2Space B ∧ IsOpenQuotientMap π ∧
    ∃ (K : Submodule ℝ E) (W : Set K) (d : OpenPartialHomeomorph (G × K) M)
      (c : OpenPartialHomeomorph B K),
      IsCompl (orbitLinear ψ p).range K ∧ IsOpen W ∧ 0 ∈ W ∧
      d.source = univ ×ˢ W ∧ p ∈ d.target ∧
      EqOn d (chartSliceProduct ψ p K) d.source ∧
      ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,K)) 𝓘(ℝ,E) ∞ d d.source ∧
      ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,K)) ∞ d.symm d.target ∧
      c.source = π '' d.target ∧ π p ∈ c.source ∧ c.target = W ∧
      π ⁻¹' c.source = d.target ∧
      (∀ x ∈ d.target, c (π x) = (d.symm x).2) ∧
      (∀ w ∈ W, c.symm w = π (chartSlice p K w)) := by
  letI : MulAction G M := ψ.toMulAction
  haveI : ContinuousSMul G M := ⟨ψ.smooth.continuous⟩
  haveI : ProperSMul G M := compactAction_proper
  have ho := nativeOrbitDifferential_injective_of_free ψ p hfree
  obtain ⟨K,hK,e,he₀,he,hF,hI⟩ := exists_chartSliceLocalSmoothProduct ψ p ho
  have hs : chartSlice p K 0 = p := chartSlice_zero p K
  have hfree' : ∀ g : G, ψ.action g (chartSlice p K 0) = chartSlice p K 0 → g = 1 := by
    simpa only [hs] using hfree
  obtain ⟨W,d,hW,h0,hd,hp,_hSat,he',hF',hI'⟩ :=
    exists_saturatedSmoothProduct ψ (chartSlice p K) 0 e he₀ he hF hI hfree'
  rw [hs] at hp
  obtain ⟨c,hc,hT,hpre,hco,hci⟩ :=
    exists_nativeOrbitQuotientChart (chartSlice p K) W d hd hW he'
  have hcp : Quotient.mk (MulAction.orbitRel G M) p ∈ c.source := by
    rw [hc]
    exact mem_image_of_mem _ hp
  exact ⟨inferInstance, MulAction.isOpenQuotientMap_quotientMk,
    K,W,d,c,hK,hW,h0,hd,hp,he',hF',hI',hc,hcp,hT,hpre,hco,hci⟩

private theorem exists_free_orbit_data (ψ : SmoothAction D G E M) (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    ∀ b : Quotient (MulAction.orbitRel G M),
      ∃ v : NativeOrbitChartData D G E M H b,
        ∀ (g : G) (w : v.K), w ∈ v.chart.target →
          v.product (g,w) = g • v.product (1,w) := by
  letI : MulAction G M := ψ.toMulAction
  intro b
  let p := b.out
  have hp : Quotient.mk (MulAction.orbitRel G M) p = b := Quotient.out_eq b
  have hfree : ∀ g : G, ψ.action g p = p → g = 1 := by
    intro g hg
    have hm : g ∈ ψ.stabilizer p := hg
    rw [hf p] at hm
    exact hm
  obtain ⟨K,W,d,c,hK,_hW,_h0,hd,_hp,he,hF,hI,_hci,hcp,hct,hpre,hco,hcinv⟩ :=
    (exists_free_native_quotient_chart ψ p hfree).2.2
  have hA : H ≃L[ℝ] K := orbitComplementModel (orbitLinear ψ p)
    (nativeOrbitDifferential_injective_of_free ψ p hfree) K hK
  rw [hp] at hcp
  rw [← hct] at hd
  have hcinv' : ∀ w ∈ c.target, c.symm w = Quotient.mk (MulAction.orbitRel G M) (chartSlice p K w) := by
    simpa only [hct] using hcinv
  let v : NativeOrbitChartData D G E M H b := {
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
    smoothProductInv := hI }
  refine ⟨v, ?_⟩
  intro g w hw
  change w ∈ c.target at hw
  have hgw : (g,w) ∈ d.source := hd.symm ▸ ⟨mem_univ _,hw⟩
  have h1w : ((1 : G),w) ∈ d.source := hd.symm ▸ ⟨mem_univ _,hw⟩
  change d (g,w) = ψ.action g (d (1,w))
  rw [he hgw, he h1w]
  change ψ.action g (chartSlice p K w) = ψ.action g (ψ.action 1 (chartSlice p K w))
  rw [ψ.one]

/-- Chosen real orbit data on the unchanged quotient topology, constructed
from the ORIGINAL free action, not from an atlas/trivialization witness. -/
def nativeFreeOrbitData (ψ : SmoothAction D G E M) (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    ∀ b : Quotient (MulAction.orbitRel G M), NativeOrbitChartData D G E M H b := by
  letI : MulAction G M := ψ.toMulAction
  intro b
  exact Classical.choose (exists_free_orbit_data ψ hf b)

theorem nativeFreeOrbitData_equivariant (ψ : SmoothAction D G E M) (hf : ψ.IsFree) :
    letI : MulAction G M := ψ.toMulAction
    ∀ b : Quotient (MulAction.orbitRel G M),
      let v := nativeFreeOrbitData ψ hf b
      ∀ (g : G) (w : v.K), w ∈ v.chart.target → v.product (g,w) = g • v.product (1,w) := by
  letI : MulAction G M := ψ.toMulAction
  intro b
  exact Classical.choose_spec (exists_free_orbit_data ψ hf b)

#print axioms exists_free_native_quotient_chart
#print axioms nativeFreeOrbitData
#print axioms nativeFreeOrbitData_equivariant
end CannasHarness.Smooth.Ch23FreeCompact
