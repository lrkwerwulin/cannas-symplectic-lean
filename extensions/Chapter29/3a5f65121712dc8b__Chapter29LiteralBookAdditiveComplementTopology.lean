import CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient
import CannasHarness.Chapter29LiteralBookDiscretePeriodKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookAdditiveComplementTopology

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookRealQuotientComplement
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "Eρ" => literalBookRealPeriodQuotientTopologyEquiv normal bound rows q

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "P" => literalBookRealComplementReadout normal bound rows q B idx hIdx hRow hActive hCover

/-- Periodize the very same continuous linear complement coordinates
of the original real quotient, in true stock additive circles. -/
def literalBookComplementCoordinatePhase : Qr →+ (J → BookAddCircle) :=
  (literalBookStockPeriod J).comp ((EH).toLinearEquiv.toLinearMap.toAddMonoidHom)

local notation "σ" => literalBookComplementCoordinatePhase normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookComplementCoordinatePhase_isOpenQuotientMap :
    IsOpenQuotientMap σ :=
  (literalBookStockPeriod_isOpenQuotientMap J).comp
    (show IsOpenQuotientMap (EH : Qr → (J → ℝ)) from
      ⟨(EH).surjective,(EH).continuous,(EH).toHomeomorph.isOpenMap⟩)

theorem literalBookComplementCoordinatePhase_same_kernel : (ρ).ker = (σ).ker := by
  ext x
  change x ∈ (ρ).ker ↔ literalBookStockPeriod J (EH x) = 0
  rw [literalBookStockPeriod_zero_iff]
  have he := literalBookAdditivePeriodKernel_actual_coordinate_image normal bound rows q B idx hIdx hRow hActive hCover
  constructor
  · intro hx
    have hm : EH x ∈ (EH : Qr → (J → ℝ)) '' ((ρ).ker : Set Qr) := ⟨x,hx,rfl⟩
    rw [he] at hm
    obtain ⟨z,hz⟩ := hm
    exact ⟨z,hz.symm⟩
  · rintro ⟨z,hz⟩
    have hm : EH x ∈ range (literalBookPeriodCast J : (J → ℤ) → (J → ℝ)) := ⟨z,hz.symm⟩
    rw [← he] at hm
    obtain ⟨y,hy,e⟩ := hm
    exact ((EH).injective e) ▸ hy

/-- The actual face phase quotient is identified, as a topological
additive group, with the stock product in the original complement
slots. No claim of a smooth atlas or covering is used. -/
def literalBookFaceComplementPhaseTopologyEquiv : Qt ≃ₜ+ (J → BookAddCircle) :=
  (Eρ).symm.trans
    (literalBookSameRealKernelContinuousEquiv normal bound rows q σ
      (literalBookComplementCoordinatePhase_isOpenQuotientMap normal bound rows q B idx hIdx hRow hActive hCover)
      (literalBookComplementCoordinatePhase_same_kernel normal bound rows q B idx hIdx hRow hActive hCover))

local notation "T" => literalBookFaceComplementPhaseTopologyEquiv normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookFaceComplementPhaseTopologyEquiv_period (x : Qr) :
    T (ρ x) = σ x := by
  rw [← literalBookRealPeriodQuotientTopologyEquiv_mk normal bound rows q x]
  change literalBookSameRealKernelContinuousEquiv normal bound rows q σ
    (literalBookComplementCoordinatePhase_isOpenQuotientMap normal bound rows q B idx hIdx hRow hActive hCover)
    (literalBookComplementCoordinatePhase_same_kernel normal bound rows q B idx hIdx hRow hActive hCover)
    ((Eρ).symm (Eρ (QuotientAddGroup.mk' (ρ).ker x))) = σ x
  rw [(Eρ).symm_apply_apply,literalBookSameRealKernelContinuousEquiv_mk]

theorem literalBookFaceComplementPhaseTopologyEquiv_original (x : K → ℝ) :
    T (literalBookAmbientToFacePhase normal bound rows q x) =
      literalBookStockPeriod J (P x) := by
  rw [← literalBookRealFacePeriodization_mkQ normal bound rows q x,
    literalBookFaceComplementPhaseTopologyEquiv_period]
  change literalBookStockPeriod J (EH ((W).mkQ x)) = _
  rw [literalBookRealQuotientComplementContinuousEquiv_mkQ]

theorem literalBookFaceComplementPhaseTopologyEquiv_inverse_real (v : J → ℝ) :
    (T).symm (literalBookStockPeriod J v) = ρ ((EH).symm v) := by
  apply (T).injective
  rw [(T).apply_symm_apply,literalBookFaceComplementPhaseTopologyEquiv_period]
  change literalBookStockPeriod J v = literalBookStockPeriod J (EH ((EH).symm v))
  rw [(EH).apply_symm_apply]

#print axioms literalBookComplementCoordinatePhase_isOpenQuotientMap
#print axioms literalBookComplementCoordinatePhase_same_kernel
#print axioms literalBookFaceComplementPhaseTopologyEquiv_period
#print axioms literalBookFaceComplementPhaseTopologyEquiv_original
#print axioms literalBookFaceComplementPhaseTopologyEquiv_inverse_real
end CannasHarness.Chapter29LiteralBookAdditiveComplementTopology
