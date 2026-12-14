import CannasHarness.Chapter29LiteralBookNativeMarkChange

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open Set Function Filter Topology Module
open scoped ContDiff Manifold

namespace RawChapter29LiteralBookNativeMarkChange

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookQuotientLattice
open CannasHarness.Chapter29LiteralBookRealQuotientComplement
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookPeriodMarkAffineOverlap
open CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas
open CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod
open CannasHarness.Chapter29LiteralBookNativeMarkChange

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F) (q : (K → ℝ) →L[ℝ] ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "H" => literalBookActivePhaseSubgroup normal bound rows q
local notation "Qt" => ((K → AddCircle (1 : ℝ)) ⧸ H)
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

variable {U' J' : Type} [Fintype U'] [Fintype J']
variable (D : Module.Basis (U' ⊕ J') ℤ (K → ℤ))
  (idx' : U' → F)
  (hi' : ∀ i, idx' i ∈ rows)
  (hr' : ∀ i, D (Sum.inl i) = normal (idx' i))
  (ha' : ∀ i, q (fun k : K ↦ (normal (idx' i) k : ℝ)) = bound (idx' i))
  (hc' : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx')

local notation "E₁" => (J → ℝ)
local notation "E₂" => (J' → ℝ)
local notation "I₁" => modelWithCornersSelf ℝ E₁
local notation "I₂" => modelWithCornersSelf ℝ E₂
local notation "EH₁" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hi hr ha hc
local notation "EH₂" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q D idx' hi' hr' ha' hc'
local notation "Atlas₁" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hi hr ha hc
local notation "Atlas₂" => literalBookAdditiveNativeChartedSpace normal bound rows q D idx' hi' hr' ha' hc'
local notation "π₂" => literalBookNativeCoordinatePeriod normal bound rows q D idx' hi' hr' ha' hc'
local notation "A" => literalBookRealMarkTransition normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc'
local notation "TZ" => literalBookMarkQuotientTransition normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc'

theorem raw_actual_period_change_on_original_real_class (x : Qr) :
    π₂ (A (EH₁ x)) = ρ x :=
  (literalBookNativePeriod_changeMark normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc' (EH₁ x)).trans
    (literalBookNativeCoordinatePeriod_on_original normal bound rows q B idx hi hr ha hc x)

theorem raw_actual_native_identity_germ (x : Qt) :
    letI := Atlas₁
    letI := Atlas₂
    writtenInExtChartAt I₁ I₂ x (id : Qt → Qt) =ᶠ[𝓝 (extChartAt I₁ x x)]
      (fun v : E₁ => EH₂ ((EH₁).symm v)) :=
  literalBookNativeIdentity_changeMark_germ normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc' x

theorem raw_actual_both_diffeomorph_arrows_are_identity :
    letI := Atlas₁
    letI := Atlas₂
    ∃ e : Diffeomorph I₁ I₂ Qt Qt ∞, ∀ x : Qt, e x = x ∧ e.symm x = x := by
  letI := Atlas₁
  letI := Atlas₂
  exact ⟨literalBookNativeMarkDiffeomorph normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc',
    fun _ => ⟨rfl,rfl⟩⟩

theorem raw_actual_identity_derivative_of_real_class (p : Qt) (x : Qr) :
    letI := Atlas₁
    letI := Atlas₂
    mfderiv I₁ I₂ (id : Qt → Qt) p (EH₁ x) = EH₂ x := by
  letI := Atlas₁
  letI := Atlas₂
  rw [literalBookNativeIdentity_changeMark_mfderiv]
  exact literalBookRealMarkTransition_on_original normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc' x

theorem raw_actual_identity_derivative_transports_original_integer_period (p : Qt) (z : J → ℤ) :
    letI := Atlas₁
    letI := Atlas₂
    mfderiv I₁ I₂ (id : Qt → Qt) p (literalBookPeriodCast J z) = literalBookPeriodCast J' (TZ z) := by
  letI := Atlas₁
  letI := Atlas₂
  rw [literalBookNativeIdentity_changeMark_mfderiv]
  exact literalBookRealMarkTransition_cast normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc' z

#print axioms raw_actual_period_change_on_original_real_class
#print axioms raw_actual_native_identity_germ
#print axioms raw_actual_both_diffeomorph_arrows_are_identity
#print axioms raw_actual_identity_derivative_of_real_class
#print axioms raw_actual_identity_derivative_transports_original_integer_period
end RawChapter29LiteralBookNativeMarkChange
