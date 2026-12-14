import CannasHarness.Chapter29LiteralBookNativeRealPeriod

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1350000
noncomputable section

open Set Function Module Topology
open scoped ContDiff Manifold
namespace RawChapter29LiteralBookNativeRealPeriod

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookRealQuotientComplement
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas
open CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod
open CannasHarness.Chapter29LiteralBookNativeRealPeriod

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F) (q : (K → ℝ) →L[ℝ] ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "H" => literalBookActivePhaseSubgroup normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => ((K → AddCircle (1 : ℝ)) ⧸ H)
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "hW" => literalBookActiveRealSpace_closed normal bound rows q
local notation "IQ" => modelWithCornersSelf ℝ Qr

theorem raw_stock_native_real_model_uses_original_quotient_topology :
    letI := hW
    QuotientModule.Quotient.topologicalSpace (W) =
      (Submodule.Quotient.normedAddCommGroup (W)).toSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace := by
  letI := hW
  simpa only [literalBookRealFaceQuotient_normed_uses_stock_seminorm normal bound rows q] using
    literalBookRealFaceQuotient_normTopology normal bound rows q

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
local notation "P" => literalBookRealComplementReadout normal bound rows q B idx hi hr ha hc
local notation "π" => literalBookNativeCoordinatePeriod normal bound rows q B idx hi hr ha hc
local notation "Atlas" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hi hr ha hc

theorem raw_coordinate_periodization_calibrates_ambient_addCircle_classes (x : K → ℝ) :
    π (EH ((W).mkQ x)) = QuotientAddGroup.mk' H (fun k => (x k : AddCircle (1 : ℝ))) := by
  change π (EH ((W).mkQ x)) = literalBookAmbientToFacePhase normal bound rows q x
  rw [literalBookNativeCoordinatePeriod_on_original,literalBookRealFacePeriodization_mkQ]

theorem raw_coordinate_native_period_smooth_and_identity_jet (v : E) :
    letI := Atlas
    ContMDiff IE IE ∞ (π : E → Qt) ∧
      mfderiv IE IE (π : E → Qt) v = ContinuousLinearMap.id ℝ E :=
  ⟨literalBookNativeCoordinatePeriod_contMDiff normal bound rows q B idx hi hr ha hc,
    literalBookNativeCoordinatePeriod_mfderiv normal bound rows q B idx hi hr ha hc v⟩

theorem raw_original_native_map_smooth_with_exact_old_quotient_readout (x : Qr) :
    letI := hW
    letI := Atlas
    ContMDiff IQ IE ∞ (ρ : Qr → Qt) ∧
      HasMFDerivAt IQ IE (ρ : Qr → Qt) x (EH).toContinuousLinearMap :=
  ⟨literalBookRealFacePeriodization_native_contMDiff normal bound rows q B idx hi hr ha hc,
    literalBookRealFacePeriodization_native_hasMFDerivAt normal bound rows q B idx hi hr ha hc x⟩

theorem raw_same_native_ρ_jet_reads_original_ambient_tangent_representative (x u : K → ℝ) :
    letI := hW
    letI := Atlas
    mfderiv IQ IE (ρ : Qr → Qt) ((W).mkQ x) ((W).mkQ u) = P u := by
  letI := hW
  letI := Atlas
  rw [literalBookRealFacePeriodization_native_mfderiv normal bound rows q B idx hi hr ha hc ((W).mkQ x)]
  exact literalBookRealQuotientComplementContinuousEquiv_mkQ normal bound rows q B idx hi hr ha hc u

theorem raw_actual_native_period_jet_bijective (x : Qr) :
    letI := hW
    letI := Atlas
    Bijective (mfderiv IQ IE (ρ : Qr → Qt) x : Qr → E) := by
  letI := hW
  letI := Atlas
  rw [literalBookRealFacePeriodization_native_mfderiv normal bound rows q B idx hi hr ha hc x]
  exact (EH).bijective

#print axioms raw_stock_native_real_model_uses_original_quotient_topology
#print axioms raw_coordinate_periodization_calibrates_ambient_addCircle_classes
#print axioms raw_coordinate_native_period_smooth_and_identity_jet
#print axioms raw_original_native_map_smooth_with_exact_old_quotient_readout
#print axioms raw_same_native_ρ_jet_reads_original_ambient_tangent_representative
#print axioms raw_actual_native_period_jet_bijective
end RawChapter29LiteralBookNativeRealPeriod
