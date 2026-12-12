import CannasHarness.Chapter28ActualStockWholeGroupRadialCarrier

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualStockRadialOpenTime
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookAmbientPrimitiveFromChart
open CannasHarness.Chapter28ActualStockWholeGroupRadialCarrier

variable {J Y S E M:Type} [Fintype J]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "Z" => (Y×S)
local notation "X" => (T×Z)
local notation "Iₜ" => 𝓘(ℝ,D)
local notation "Iᵧ" => 𝓘(ℝ,Z)
local notation "Iₓ" => 𝓘(ℝ,D×Z)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "I𝕥" => (𝓘(ℝ,ℝ).prod Iₘ)
local instance stockRadialTimeAngularAtlas : ChartedSpace D T := standardCircleProductChartedSpace J
local instance stockRadialTimeMixedAtlas : ChartedSpace (D×Z) X := prodChartedSpace D T Z Z

/-- The ordinary radial time domain is genuinely open in time
and the original ambient point. It contains the whole unit
strip for a convex transverse chart neighborhood. The literal
radial family is jointly native smooth on this domain. -/
theorem actualStockMarkedRadial_jointlySmooth_openTime
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (W:Set Z) (hW:IsOpen W) (hC:Convex ℝ W)
    (h0:(0:Z)∈W) (hSrc:∀t:T,∀y∈W,(t,y)∈e.source) :
    let q := actualMarkedChartTransverseReadout e
    let O := e.target ∩ q ⁻¹'W
    let A : ℝ×M→Z := fun p↦p.1 • q p.2
    let B := ((Set.univ:Set ℝ)×ˢO) ∩ A ⁻¹'W
    IsOpen B ∧ Icc (0:ℝ) 1×ˢO⊆B ∧
      ContMDiffOn I𝕥 Iₘ ∞ (fun p:ℝ×M↦actualStockMarkedRadial e p.1 p.2) B := by
  let q := actualMarkedChartTransverseReadout e
  let O := e.target ∩ q ⁻¹'W
  let A : ℝ×M→Z := fun p↦p.1 • q p.2
  let U₀ := (Set.univ:Set ℝ)×ˢO
  let B := U₀ ∩ A ⁻¹'W
  have hQ := actualMarkedChartTransverseReadout_smooth e
  have hO : IsOpen O := hQ.continuousOn.isOpen_inter_preimage e.open_target hW
  have hU : IsOpen U₀ := isOpen_univ.prod hO
  have hA : ContMDiffOn I𝕥 Iᵧ ∞ A U₀ :=
    contMDiff_fst.contMDiffOn.smul (hQ.comp contMDiff_snd.contMDiffOn (fun _ hp↦hp.2.1))
  have hB : IsOpen B := hA.continuousOn.isOpen_inter_preimage hU hW
  refine ⟨hB,fun p hp↦⟨⟨mem_univ _,hp.2⟩,hC.smul_mem_of_zero_mem h0 hp.2.2 hp.1⟩,?_⟩
  let V : ℝ×M→T := fun p↦(e.symm p.2).1
  have hFst : ContMDiff Iₓ Iₜ ∞ (@Prod.fst T Z) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  have hInv : ContMDiffOn I𝕥 Iₓ ∞ ((e.symm:M→X) ∘ Prod.snd) B :=
    e.symm.contMDiffOn_toFun.comp contMDiff_snd.contMDiffOn (fun _ hp↦hp.1.2.1)
  have hV : ContMDiffOn I𝕥 Iₜ ∞ V B := hFst.comp_contMDiffOn hInv
  have hP : ContMDiffOn I𝕥 Iₓ ∞ (fun p:ℝ×M↦(V p,A p)) B := by
    rw [modelWithCornersSelf_prod]
    exact hV.prodMk (hA.mono inter_subset_left)
  exact e.contMDiffOn_toFun.comp hP (fun p hp↦hSrc (V p) (A p) hp.2)

end CannasHarness.Chapter28ActualStockRadialOpenTime
