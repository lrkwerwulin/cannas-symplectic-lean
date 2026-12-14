import CannasHarness.Chapter29LiteralBookWPhysicalFibrePhaseReadout
import CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod
import Mathlib.Geometry.Manifold.Diffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2550000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookWPhysicalNativeFibreAtlas
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAdditiveCubeCharts
open CannasHarness.Chapter29LiteralBookAdditiveCubeTransitions
open CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas
open CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalFibreOrbitMap
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookWPhysicalFibrePhaseReadout

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "Y" => BookWPhysicalMomentFibre normal bound rows

variable (hβ : Surjective (bookWPhysicalRealNormal normal rows))
  (x : BookWPhysicalOrbitQuotient normal bound rows)
local notation "q" => (μ hβ x)
local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "Fq" => Y hβ q
local notation "ψ" => bookWPhysicalFibrePhaseHomeo normal bound rows hβ x

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, bookWPhysicalQuotientMoment normal bound rows hβ x
      (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, bookWPhysicalQuotientMoment normal bound rows hβ x
      (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

include hβ x B idx hi hr ha hc

local notation "E" => (J → ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "C" => literalBookAdditiveCubeChart normal bound rows q B idx hi hr ha hc
local notation "c" => literalBookAdditiveNativeCenter normal bound rows q
local notation "AQ" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hi hr ha hc

/-- These are genuinely charts on the inherited physical moment
fibre: take the physical ratio readout and the fixed-mark cube. -/
def bookWPhysicalFibreCubeChart (a : Qr) : OpenPartialHomeomorph Fq E :=
  (ψ).symm.toOpenPartialHomeomorph.trans (C a)

local notation "Cw" => bookWPhysicalFibreCubeChart normal bound rows hβ x B idx hi hr ha hc

theorem bookWPhysicalFibreCubeChart_source (a : Qr) :
    (Cw a).source = (ψ).symm ⁻¹' (C a).source := by
  change Set.univ ∩ (ψ).symm ⁻¹' (C a).source = _
  exact Set.univ_inter _

theorem bookWPhysicalFibreCubeChart_target (a : Qr) : (Cw a).target = (C a).target := by
  change (C a).target ∩ (C a).symm ⁻¹' Set.univ = _
  simp

theorem bookWPhysicalFibreCubeChart_value (a : Qr) (y : Fq) :
    Cw a y = C a ((ψ).symm y) := rfl

theorem bookWPhysicalFibreCubeChart_inverse (a : Qr) (v : E) :
    (Cw a).symm v = (ψ) ((C a).symm v) := rfl

theorem bookWPhysicalFibreCubeChart_change (a b : Qr) :
    (Cw a).symm.trans (Cw b) = (C a).symm.trans (C b) := by
  apply OpenPartialHomeomorph.ext
  · intro v
    change C b ((ψ).symm ((ψ) ((C a).symm v))) = C b ((C a).symm v)
    rw [(ψ).symm_apply_apply]
  · intro v
    change C a ((ψ).symm ((ψ) ((C b).symm v))) = C a ((C b).symm v)
    rw [(ψ).symm_apply_apply]
  · rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source,OpenPartialHomeomorph.symm_source,
      bookWPhysicalFibreCubeChart_target,bookWPhysicalFibreCubeChart_source]
    ext v
    simp only [Set.mem_inter_iff,Set.mem_preimage,bookWPhysicalFibreCubeChart_inverse,
      (ψ).symm_apply_apply]

@[implicit_reducible]
def bookWPhysicalFibreChartedSpace : ChartedSpace E Fq where
  atlas := range Cw
  chartAt y := Cw (c ((ψ).symm y))
  mem_chart_source y := by
    rw [bookWPhysicalFibreCubeChart_source]
    exact literalBookAdditiveNativeCenter_mem normal bound rows q B idx hi hr ha hc ((ψ).symm y)
  chart_mem_atlas y := ⟨c ((ψ).symm y),rfl⟩

local notation "AW" => bookWPhysicalFibreChartedSpace normal bound rows hβ x B idx hi hr ha hc

theorem bookWPhysicalFibre_isManifold :
    letI := AW
    IsManifold IE ∞ Fq := by
  letI := AW
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ range Cw at he
  change e' ∈ range Cw at he'
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := he'
  rw [bookWPhysicalFibreCubeChart_change]
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,Function.comp_id,
    Set.range_id,Set.inter_univ,Set.preimage_id_eq,id_eq,literalBookAdditiveCubeChange] using
    literalBookAdditiveCubeChange_contDiffOn normal bound rows q B idx hi hr ha hc a b

theorem bookWPhysicalFibreCubeChart_contMDiffOn (a : Qr) :
    letI := AW
    ContMDiffOn IE IE ∞ (Cw a) (Cw a).source := by
  letI := AW
  letI := bookWPhysicalFibre_isManifold normal bound rows hβ x B idx hi hr ha hc
  exact contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨a,rfl⟩)

theorem bookWPhysicalFibreCubeChart_inverse_contMDiffOn (a : Qr) :
    letI := AW
    ContMDiffOn IE IE ∞ (Cw a).symm (Cw a).target := by
  letI := AW
  letI := bookWPhysicalFibre_isManifold normal bound rows hβ x B idx hi hr ha hc
  exact contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨a,rfl⟩)

theorem bookWPhysicalFibrePhaseHomeo_contMDiff :
    letI := AQ
    letI := AW
    ContMDiff IE IE ∞ (ψ : Qt → Fq) := by
  letI := AQ
  letI := AW
  intro s
  let a := c s
  have hs : s ∈ (C a).source := literalBookAdditiveNativeCenter_mem normal bound rows q B idx hi hr ha hc s
  have hC := literalBookAdditiveCubeChart_contMDiffOn normal bound rows q B idx hi hr ha hc a
  have hW := bookWPhysicalFibreCubeChart_inverse_contMDiffOn normal bound rows hβ x B idx hi hr ha hc a
  have hMaps : MapsTo (C a) (C a).source (Cw a).target := by
    rw [bookWPhysicalFibreCubeChart_target]
    exact (C a).mapsTo
  have h : ContMDiffOn IE IE ∞ (ψ : Qt → Fq) (C a).source := by
    apply (hW.comp hC hMaps).congr
    intro u hu
    change (ψ) u = (Cw a).symm (C a u)
    rw [bookWPhysicalFibreCubeChart_inverse,(C a).left_inv hu]
  exact (h s hs).contMDiffAt ((C a).open_source.mem_nhds hs)

theorem bookWPhysicalFibrePhaseHomeo_inverse_contMDiff :
    letI := AQ
    letI := AW
    ContMDiff IE IE ∞ ((ψ).symm : Fq → Qt) := by
  letI := AQ
  letI := AW
  intro s
  let a := c ((ψ).symm s)
  have hs : s ∈ (Cw a).source := by
    rw [bookWPhysicalFibreCubeChart_source]
    exact literalBookAdditiveNativeCenter_mem normal bound rows q B idx hi hr ha hc ((ψ).symm s)
  have hC := literalBookAdditiveCubeChart_symm_contMDiffOn normal bound rows q B idx hi hr ha hc a
  have hW := bookWPhysicalFibreCubeChart_contMDiffOn normal bound rows hβ x B idx hi hr ha hc a
  have hMaps : MapsTo (Cw a) (Cw a).source (C a).target := by
    rw [← bookWPhysicalFibreCubeChart_target normal bound rows hβ x B idx hi hr ha hc a]
    exact (Cw a).mapsTo
  have h : ContMDiffOn IE IE ∞ ((ψ).symm : Fq → Qt) (Cw a).source := by
    apply (hC.comp hW hMaps).congr
    intro u hu
    change (ψ).symm u = (C a).symm (Cw a u)
    rw [bookWPhysicalFibreCubeChart_value]
    have hk : (ψ).symm u ∈ (C a).source := by
      rwa [bookWPhysicalFibreCubeChart_source] at hu
    rw [(C a).left_inv hk]
  exact (h s hs).contMDiffAt ((Cw a).open_source.mem_nhds hs)

/-- Native equivariant orbit identification for these actual charts
on the inherited fibre and the previously verified phase atlas. -/
def bookWPhysicalFibrePhaseDiffeomorph :
    letI := AQ
    letI := AW
    Qt ≃ₘ⟮IE,IE⟯ Fq := by
  letI := AQ
  letI := AW
  exact {
    toEquiv := (ψ).toEquiv
    contMDiff_toFun := bookWPhysicalFibrePhaseHomeo_contMDiff normal bound rows hβ x B idx hi hr ha hc
    contMDiff_invFun := bookWPhysicalFibrePhaseHomeo_inverse_contMDiff normal bound rows hβ x B idx hi hr ha hc }

theorem bookWPhysicalFibrePhaseDiffeomorph_value (u : Qt) :
    bookWPhysicalFibrePhaseDiffeomorph normal bound rows hβ x B idx hi hr ha hc u = (ψ) u := rfl

#print axioms bookWPhysicalFibreCubeChart_source
#print axioms bookWPhysicalFibreCubeChart_target
#print axioms bookWPhysicalFibreCubeChart_value
#print axioms bookWPhysicalFibreCubeChart_inverse
#print axioms bookWPhysicalFibreCubeChart_change
#print axioms bookWPhysicalFibre_isManifold
#print axioms bookWPhysicalFibreCubeChart_contMDiffOn
#print axioms bookWPhysicalFibreCubeChart_inverse_contMDiffOn
#print axioms bookWPhysicalFibrePhaseHomeo_contMDiff
#print axioms bookWPhysicalFibrePhaseHomeo_inverse_contMDiff
#print axioms bookWPhysicalFibrePhaseDiffeomorph_value
end CannasHarness.Chapter29LiteralBookWPhysicalNativeFibreAtlas
