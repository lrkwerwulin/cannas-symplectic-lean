import CannasHarness.Chapter29LiteralBookWPhysicalNativeGeometricOrbit

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.RawChapter29LiteralBookWPhysicalOrbitPhase
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookGeometricActiveStabilizer
open CannasHarness.Chapter29LiteralBookGeometricStabilizerQuotient
open CannasHarness.Chapter29LiteralBookGeometricPhaseProductAtlas
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookWPhysicalFibreOrbitMap
open CannasHarness.Chapter29LiteralBookWPhysicalFibrePhaseReadout
open CannasHarness.Chapter29LiteralBookWPhysicalNativeFibreAtlas
open CannasHarness.Chapter29LiteralBookWPhysicalNativeGeometricOrbit

variable {K F : Type} (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "res" => bookWPhysicalResidualRotation normal bound rows
local notation "Y" => BookWPhysicalMomentFibre normal bound rows
local notation "Zq" => BookWPhysicalLevelOver normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "πq" => bookWPhysicalFibreProject normal bound rows
local notation "Q̂" => literalBookAdditiveFaceQuotient normal bound rows
local notation "H" => literalBookActivePhaseSubgroup normal bound rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "ψ" => bookWPhysicalFibrePhaseHomeo normal bound rows
local notation "R" => bookWPhysicalFibrePhaseRatio normal bound rows

theorem raw_actual_original_projection_open : IsOpenQuotientMap πw :=
  bookWPhysicalProject_isOpenQuotientMap normal bound rows

variable [Fintype K]

theorem raw_actual_original_projection_on_fibre (hβ : Surjective β) (x : Q) :
    IsOpenQuotientMap (πq hβ (μ hβ x)) :=
  bookWPhysicalFibreProject_isOpenQuotientMap normal bound rows hβ (μ hβ x)

theorem raw_actual_native_phase_quotient_kind (hβ : Surjective β) (x : Q) :
    Nonempty (Q̂ (μ hβ x) ≃ₜ Y hβ (μ hβ x)) :=
  ⟨ψ hβ x⟩

theorem raw_exact_physical_inverse_readout (hβ : Surjective β) (w : Z)
    (z : Zq hβ (μ hβ (πw w))) :
    (ψ hβ (πw w)).symm (πq hβ (μ hβ (πw w)) z) =
      QuotientAddGroup.mk' (H (μ hβ (πw w))) (b (R hβ w z)) :=
  bookWPhysicalFibrePhaseHomeo_inverse_project normal bound rows hβ w z

theorem raw_active_slot_never_divided (hβ : Surjective β) (w : Z)
    (z : Zq hβ (μ hβ (πw w))) (i : ↥rows)
    (hi : μ hβ (πw w) (fun k => (normal i.val k : ℝ)) = bound i.val) :
    R hβ w z i = 0 :=
  bookWPhysicalFibrePhaseRatio_active normal bound rows hβ w z i hi

theorem raw_actual_geometric_class_action (hβ : Surjective β) (x : Q) (u : K → BookUnitPhase) :
    (bookWPhysicalFibreGeometricOrbitHomeo normal bound rows hβ x
      (literalBookGeometricOrbitClass normal bound rows (μ hβ x) u)).val =
      res hβ ((bookGeometricUnitProductHomeo K).symm u) x :=
  bookWPhysicalFibreGeometricOrbitHomeo_on_phase normal bound rows hβ x u

variable (hβ : Surjective (bookWPhysicalRealNormal normal rows))
  (x : BookWPhysicalOrbitQuotient normal bound rows)
local notation "q" => (μ hβ x)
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

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "E" => (J → ℝ)
local notation "G" => (J → BookUnitPhase)
local notation "AW" => bookWPhysicalFibreChartedSpace normal bound rows hβ x B idx hi hr ha hc
local notation "AG" => bookGeometricProductChartedSpace (J := J)
local notation "e" => bookWPhysicalFibreGeometricDiffeomorph normal bound rows hβ x B idx hi hr ha hc
local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hi hr ha hc

theorem raw_original_marked_fibre_native :
    letI := AW
    IsManifold 𝓘(ℝ,E) ∞ (Y hβ q) :=
  bookWPhysicalFibre_isManifold normal bound rows hβ x B idx hi hr ha hc

theorem raw_original_marked_fibre_diffeo :
    letI := AW
    letI := AG
    ∃ d : Y hβ q ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ G, ∀ u : K → ℝ,
      (d.symm (bookGeometricProductClock (EH ((W).mkQ u)))).val =
        res hβ (literalBookStockPeriod K u) x :=
  ⟨e,bookWPhysicalFibreGeometricDiffeomorph_inverse_on_physical_clock normal bound rows hβ x B idx hi hr ha hc⟩

#print axioms raw_actual_original_projection_open
#print axioms raw_actual_original_projection_on_fibre
#print axioms raw_actual_native_phase_quotient_kind
#print axioms raw_exact_physical_inverse_readout
#print axioms raw_active_slot_never_divided
#print axioms raw_actual_geometric_class_action
#print axioms raw_original_marked_fibre_native
#print axioms raw_original_marked_fibre_diffeo
end CannasHarness.RawChapter29LiteralBookWPhysicalOrbitPhase
