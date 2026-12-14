import CannasHarness.Chapter29LiteralBookNativeAdditiveOperations

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function Module Topology
open scoped ContDiff Manifold
namespace RawChapter29LiteralBookNativeAdditiveOperations

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAdditiveCubeCharts
open CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas
open CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod
open CannasHarness.Chapter29LiteralBookNativeAdditiveOperations

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F) (q : (K → ℝ) →L[ℝ] ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "H" => literalBookActivePhaseSubgroup normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => ((K → AddCircle (1 : ℝ)) ⧸ H)
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "E" => (J → ℝ)
local notation "IE" => modelWithCornersSelf ℝ E
local notation "Chart" => literalBookAdditiveCubeChart normal bound rows q B idx hi hr ha hc
local notation "π" => literalBookNativeCoordinatePeriod normal bound rows q B idx hi hr ha hc
local notation "Atlas" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hi hr ha hc

theorem raw_actual_chart_sum_rep_matches_original_sum_class (a b : Qr) :
    π (Chart a (ρ a) + Chart b (ρ b)) = ρ (a + b) := by
  rw [map_add ρ]
  exact (literalBookNativeQuotient_add_local normal bound rows q B idx hi hr ha hc a b
    (literalBookAdditiveCubeChart_center_mem normal bound rows q B idx hi hr ha hc a)
    (literalBookAdditiveCubeChart_center_mem normal bound rows q B idx hi hr ha hc b)).symm

theorem raw_actual_chart_neg_rep_matches_original_neg_class (a : Qr) :
    π (-Chart a (ρ a)) = ρ (-a) := by
  rw [map_neg ρ]
  exact (literalBookNativeQuotient_neg_local normal bound rows q B idx hi hr ha hc a
    (literalBookAdditiveCubeChart_center_mem normal bound rows q B idx hi hr ha hc a)).symm

theorem raw_actual_quotient_operations_joint_native_smooth :
    letI := Atlas
    ContMDiff ((IE).prod IE) IE ∞ (fun z : Qt × Qt => z.1 + z.2) ∧
      ContMDiff IE IE ∞ (fun x : Qt => -x) :=
  ⟨literalBookNativeQuotient_add_contMDiff normal bound rows q B idx hi hr ha hc,
    literalBookNativeQuotient_neg_contMDiff normal bound rows q B idx hi hr ha hc⟩

theorem raw_actual_quotient_original_atlas_additive_lie :
    letI := Atlas
    LieAddGroup IE ∞ Qt :=
  literalBookNativeQuotient_lieAddGroup normal bound rows q B idx hi hr ha hc

#print axioms raw_actual_chart_sum_rep_matches_original_sum_class
#print axioms raw_actual_chart_neg_rep_matches_original_neg_class
#print axioms raw_actual_quotient_operations_joint_native_smooth
#print axioms raw_actual_quotient_original_atlas_additive_lie
end RawChapter29LiteralBookNativeAdditiveOperations
