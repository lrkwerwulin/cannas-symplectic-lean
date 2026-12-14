import CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function Module Topology
open scoped ContDiff Manifold
namespace RawChapter29LiteralBookAdditiveNativeAtlas

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookPeriodSmallCube
open CannasHarness.Chapter29LiteralBookAdditiveCubeCharts
open CannasHarness.Chapter29LiteralBookAdditiveCubeTransitions
open CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas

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
local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hi hr ha hc
local notation "C" => literalBookPeriodSmallCube normal bound rows q B idx hi hr ha hc
local notation "Chart" => literalBookAdditiveCubeChart normal bound rows q B idx hi hr ha hc
local notation "Atlas" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hi hr ha hc

theorem raw_native_cube_chart_exact_original_image_and_complement_box (a : Qr) :
    (Chart a).source = (ρ : Qr → Qt) '' C a (1 / 8) ∧
      (Chart a).target = {x : E | ∀ j : J, EH a j - 1/8 < x j ∧ x j < EH a j + 1/8} := by
  refine ⟨literalBookAdditiveCubeChart_source normal bound rows q B idx hi hr ha hc a,?_⟩
  rw [literalBookAdditiveCubeChart_target]
  ext z
  exact literalBookNativeCubeBox_literal normal bound rows q B idx hi hr ha hc a z

theorem raw_native_chart_reads_actual_ambient_additive_phase (a : Qr) (x : K → ℝ)
    (hx : (W).mkQ x ∈ C a (1 / 8)) :
    Chart a (QuotientAddGroup.mk' H (fun k => (x k : AddCircle (1 : ℝ)))) = EH ((W).mkQ x) := by
  have h := literalBookAdditiveCubeChart_on_original_sheet normal bound rows q B idx hi hr ha hc a
    ⟨(W).mkQ x,hx⟩
  change Chart a (ρ ((W).mkQ x)) = EH ((W).mkQ x) at h
  rw [literalBookRealFacePeriodization_mkQ] at h
  exact h

theorem raw_native_inverse_is_exact_original_periodization (a : Qr) (v : E)
    (hv : ∀ j : J, EH a j - 1/8 < v j ∧ v j < EH a j + 1/8) :
    (Chart a).symm v = ρ ((EH).symm v) :=
  literalBookAdditiveCubeChart_symm_apply normal bound rows q B idx hi hr ha hc a
    ⟨v,(literalBookNativeCubeBox_literal normal bound rows q B idx hi hr ha hc a v).mpr hv⟩

theorem raw_original_two_charts_have_true_smooth_transition_and_identity_jet (a b : Qr) :
    let e := (Chart a).symm.trans (Chart b)
    ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ z ∈ e.source, HasFDerivAt e (ContinuousLinearMap.id ℝ E) z :=
  ⟨literalBookAdditiveCubeChange_contDiffOn normal bound rows q B idx hi hr ha hc a b,
    literalBookAdditiveCubeChange_symm_contDiffOn normal bound rows q B idx hi hr ha hc a b,
    fun _ hz => literalBookAdditiveCubeChange_hasFDerivAt normal bound rows q B idx hi hr ha hc a b hz⟩

theorem raw_actual_quotient_native_manifold_atlas_and_chart_smoothness (a : Qr) :
    letI := Atlas
    IsManifold IE ∞ Qt ∧ Chart a ∈ atlas E Qt ∧
      ContMDiffOn IE IE ∞ (Chart a) (Chart a).source ∧
      ContMDiffOn IE IE ∞ (Chart a).symm (Chart a).target :=
  ⟨literalBookAdditiveNative_isManifold normal bound rows q B idx hi hr ha hc,
    literalBookAdditiveCubeChart_mem_atlas normal bound rows q B idx hi hr ha hc a,
    literalBookAdditiveCubeChart_contMDiffOn normal bound rows q B idx hi hr ha hc a,
    literalBookAdditiveCubeChart_symm_contMDiffOn normal bound rows q B idx hi hr ha hc a⟩

include B hi hr ha hc in
theorem raw_same_native_quotient_topology_is_hausdorff_secondCountable :
    T2Space Qt ∧ SecondCountableTopology Qt :=
  ⟨literalBookAdditiveNativeT2 normal bound rows q B idx hi hr ha hc,
    literalBookAdditiveNativeSecondCountable normal bound rows q B idx hi hr ha hc⟩

#print axioms raw_native_cube_chart_exact_original_image_and_complement_box
#print axioms raw_native_chart_reads_actual_ambient_additive_phase
#print axioms raw_native_inverse_is_exact_original_periodization
#print axioms raw_original_two_charts_have_true_smooth_transition_and_identity_jet
#print axioms raw_actual_quotient_native_manifold_atlas_and_chart_smoothness
#print axioms raw_same_native_quotient_topology_is_hausdorff_secondCountable
end RawChapter29LiteralBookAdditiveNativeAtlas
