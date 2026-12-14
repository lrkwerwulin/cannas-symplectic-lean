import CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod
import Mathlib.Geometry.Manifold.Algebra.LieGroup

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookNativeAdditiveOperations

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAdditiveCubeCharts
open CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas
open CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "c" => literalBookAdditiveNativeCenter normal bound rows q

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "E" => (J → ℝ)
local notation "IE" => modelWithCornersSelf ℝ E
local notation "π" => literalBookNativeCoordinatePeriod normal bound rows q B idx hIdx hRow hActive hCover
local notation "Chart" => literalBookAdditiveCubeChart normal bound rows q B idx hIdx hRow hActive hCover
local notation "Atlas" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookNativeCoordinatePeriod_chart_rep (a : Qr) {x : Qt} (hx : x ∈ (Chart a).source) :
    π (Chart a x) = x := by
  rw [literalBookNativeCoordinatePeriod_eq_chart_symm normal bound rows q B idx hIdx hRow hActive hCover a
    ((Chart a).map_source hx)]
  exact (Chart a).left_inv hx

/-- Formula for the actual quotient addition on a genuine product
of centered windows. No group-smoothness assumption on Qt is made. -/
theorem literalBookNativeQuotient_add_local (a b : Qr) {x y : Qt}
    (hx : x ∈ (Chart a).source) (hy : y ∈ (Chart b).source) :
    x + y = π (Chart a x + Chart b y) := by
  rw [map_add,literalBookNativeCoordinatePeriod_chart_rep normal bound rows q B idx hIdx hRow hActive hCover a hx,
    literalBookNativeCoordinatePeriod_chart_rep normal bound rows q B idx hIdx hRow hActive hCover b hy]

theorem literalBookNativeQuotient_neg_local (a : Qr) {x : Qt}
    (hx : x ∈ (Chart a).source) :
    -x = π (-Chart a x) := by
  rw [map_neg,literalBookNativeCoordinatePeriod_chart_rep normal bound rows q B idx hIdx hRow hActive hCover a hx]

theorem literalBookNativeQuotient_add_contMDiff :
    letI := Atlas
    ContMDiff ((IE).prod IE) IE ∞ (fun z : Qt × Qt => z.1 + z.2) := by
  letI := Atlas
  letI := literalBookAdditiveNative_isManifold normal bound rows q B idx hIdx hRow hActive hCover
  intro z
  let a := c z.1
  let b := c z.2
  let U := (Chart a).source ×ˢ (Chart b).source
  have ho : IsOpen U := (Chart a).open_source.prod (Chart b).open_source
  have hz : z ∈ U := ⟨literalBookAdditiveNativeCenter_mem normal bound rows q B idx hIdx hRow hActive hCover z.1,
    literalBookAdditiveNativeCenter_mem normal bound rows q B idx hIdx hRow hActive hCover z.2⟩
  have hfst : ContMDiff ((IE).prod IE) IE ∞ (@Prod.fst Qt Qt) := contMDiff_fst
  have hsnd : ContMDiff ((IE).prod IE) IE ∞ (@Prod.snd Qt Qt) := contMDiff_snd
  have h₁ : ContMDiffOn ((IE).prod IE) IE ∞ (fun z : Qt × Qt => Chart a z.1) U :=
    (literalBookAdditiveCubeChart_contMDiffOn normal bound rows q B idx hIdx hRow hActive hCover a).comp
      hfst.contMDiffOn (fun _ hz => hz.1)
  have h₂ : ContMDiffOn ((IE).prod IE) IE ∞ (fun z : Qt × Qt => Chart b z.2) U :=
    (literalBookAdditiveCubeChart_contMDiffOn normal bound rows q B idx hIdx hRow hActive hCover b).comp
      hsnd.contMDiffOn (fun _ hz => hz.2)
  have hs : ContMDiffOn ((IE).prod IE) IE ∞ (fun z : Qt × Qt => Chart a z.1 + Chart b z.2) U := h₁.add h₂
  have hπ : ContMDiff IE IE ∞ π :=
    literalBookNativeCoordinatePeriod_contMDiff normal bound rows q B idx hIdx hRow hActive hCover
  have hn : ContMDiffOn ((IE).prod IE) IE ∞ (fun z : Qt × Qt => z.1 + z.2) U :=
    (hπ.comp_contMDiffOn hs).congr (fun _ hw =>
        literalBookNativeQuotient_add_local normal bound rows q B idx hIdx hRow hActive hCover a b hw.1 hw.2)
  exact (hn z hz).contMDiffAt (ho.mem_nhds hz)

theorem literalBookNativeQuotient_neg_contMDiff :
    letI := Atlas
    ContMDiff IE IE ∞ (fun x : Qt => -x) := by
  letI := Atlas
  letI := literalBookAdditiveNative_isManifold normal bound rows q B idx hIdx hRow hActive hCover
  intro x
  let a := c x
  have hx : x ∈ (Chart a).source :=
    literalBookAdditiveNativeCenter_mem normal bound rows q B idx hIdx hRow hActive hCover x
  have h : ContMDiffOn IE IE ∞ (fun y : Qt => -Chart a y) (Chart a).source :=
    (literalBookAdditiveCubeChart_contMDiffOn normal bound rows q B idx hIdx hRow hActive hCover a).neg
  have hπ : ContMDiff IE IE ∞ π :=
    literalBookNativeCoordinatePeriod_contMDiff normal bound rows q B idx hIdx hRow hActive hCover
  have hn : ContMDiffOn IE IE ∞ (fun y : Qt => -y) (Chart a).source :=
    (hπ.comp_contMDiffOn h).congr (fun _ hy =>
        literalBookNativeQuotient_neg_local normal bound rows q B idx hIdx hRow hActive hCover a hy)
  exact (hn x hx).contMDiffAt ((Chart a).open_source.mem_nhds hx)

/-- Native additive Lie operations on the original additive group
with the previously verified actual fixed-mark atlas. -/
theorem literalBookNativeQuotient_lieAddGroup :
    letI := Atlas
    LieAddGroup IE ∞ Qt := by
  letI := Atlas
  letI : IsManifold IE ∞ Qt :=
    literalBookAdditiveNative_isManifold normal bound rows q B idx hIdx hRow hActive hCover
  letI : ContMDiffAdd IE ∞ Qt :=
    ⟨literalBookNativeQuotient_add_contMDiff normal bound rows q B idx hIdx hRow hActive hCover⟩
  exact ⟨literalBookNativeQuotient_neg_contMDiff normal bound rows q B idx hIdx hRow hActive hCover⟩

#print axioms literalBookNativeCoordinatePeriod_chart_rep
#print axioms literalBookNativeQuotient_add_local
#print axioms literalBookNativeQuotient_neg_local
#print axioms literalBookNativeQuotient_add_contMDiff
#print axioms literalBookNativeQuotient_neg_contMDiff
#print axioms literalBookNativeQuotient_lieAddGroup
end CannasHarness.Chapter29LiteralBookNativeAdditiveOperations
