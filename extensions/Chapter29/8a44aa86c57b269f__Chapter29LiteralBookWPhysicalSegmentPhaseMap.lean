import CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2650000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalSegmentPhaseMap
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalMomentFibres
open CannasHarness.Chapter29LiteralBookWPhysicalFibreOrbitMap
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalJointPhase
open CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportPhase
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "τ" => BookWCrossSupportClock
local notation "res" => bookWPhysicalResidualRotation normal bound rows
local notation "σ" => bookWPhysicalPositiveLevel normal bound rows
local notation "ell" => bookWPhysicalCrossPositiveTarget normal bound rows
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "B" => bookWPhysicalSegmentMiddleActive normal bound rows
local notation "H" => bookWPhysicalRegionPhaseGroup normal rows
local notation "Hact" => literalBookActivePhaseSubgroup normal bound rows
local notation "V" => (fun C : Set D => T ⧸ H C)
local notation "m" => (fun C : Set D => QuotientAddGroup.mk' (H C))
local notation "c" => bookWPhysicalPhaseCollapse normal rows

/-- A real segment preimage with its actual subspace topology from
the author-w orbit quotient; no model topology is imposed here. -/
abbrev BookWPhysicalSegmentPreimage (hβ : Surjective β) (q₀ q₁ : P) :=
  {x : Q // μ hβ x ∈ range (fun t : τ => (ell q₀ q₁ t).val)}

local notation "Y" => BookWPhysicalSegmentPreimage normal bound rows

/-- At each actual label, rotate the literal positive representative
by the genuine residual phase. -/
def bookWPhysicalSegmentFullPhase (hβ : Surjective β) (q₀ q₁ : P) (t : τ) (a : T) :
    Y hβ q₀ q₁ :=
  ⟨res hβ a (πw (σ (ell q₀ q₁ t))), ⟨t,by
    rw [bookWPhysicalResidual_moment,bookWPhysicalPositiveLevel_moment]⟩⟩

local notation "Fq" => bookWPhysicalSegmentFullPhase normal bound rows

theorem bookWPhysicalSegmentFullPhase_moment (hβ : Surjective β) (q₀ q₁ : P) (t : τ) (a : T) :
    μ hβ (Fq hβ q₀ q₁ t a).val = (ell q₀ q₁ t).val := by
  change μ hβ (res hβ a (πw (σ (ell q₀ q₁ t)))) = _
  rw [bookWPhysicalResidual_moment,bookWPhysicalPositiveLevel_moment]

theorem bookWPhysicalSegmentFullPhase_eq_iff (hβ : Surjective β) (q₀ q₁ : P) (t : τ) (a u : T) :
    Fq hβ q₀ q₁ t a = Fq hβ q₀ q₁ t u ↔
      m (A (ell q₀ q₁ t)) a = m (A (ell q₀ q₁ t)) u := by
  let x := πw (σ (ell q₀ q₁ t))
  have hx : μ hβ x = (ell q₀ q₁ t).val :=
    bookWPhysicalPositiveLevel_moment normal bound rows hβ (ell q₀ q₁ t)
  have hA : H (A (ell q₀ q₁ t)) = Hact (μ hβ x) := by
    rw [hx]
    exact bookWPhysicalRegionPhaseGroup_eq_actual normal bound rows _ _
      (bookWPhysicalExactActiveSet_pattern normal bound rows (ell q₀ q₁ t))
  have he := bookWPhysicalFibreOrbit_eq_iff normal bound rows hβ x a u
  rw [← hA] at he
  constructor
  · intro h
    exact he.mp (Subtype.ext (congrArg (fun y : Y hβ q₀ q₁ => y.val) h))
  · intro h
    exact Subtype.ext (congrArg
      (fun y : BookWPhysicalMomentFibre normal bound rows hβ (μ hβ x) => y.val) (he.mpr h))

theorem bookWPhysicalSegmentFullPhase_continuous (hβ : Surjective β) (q₀ q₁ : P) :
    Continuous (fun z : τ × T => Fq hβ q₀ q₁ z.1 z.2) := by
  have h : Continuous (ell q₀ q₁) :=
    ((bookWPhysicalCrossMoment_continuous normal bound rows q₀).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : τ => q₁.val)))).subtype_mk _
  have hσ : Continuous (fun t : τ => πw (σ (ell q₀ q₁ t))) :=
    (bookWPhysicalProject_continuous normal bound rows).comp
      ((bookWPhysicalPositiveLevel_continuous normal bound rows).comp h)
  apply Continuous.subtype_mk
  exact (bookWPhysicalResidual_joint_continuous normal bound rows hβ).comp
    (continuous_snd.prodMk (hσ.comp continuous_fst))

/-- One fixed starting phase quotient, by the actual rows active in
the whole open segment, works at every label including both ends. -/
def bookWPhysicalSegmentPhaseMap (hβ : Surjective β) (q₀ q₁ : P) (z : τ × V (B q₀ q₁)) :
    Y hβ q₀ q₁ :=
  (Quotient.lift (Fq hβ q₀ q₁ z.1) (fun a u h => by
    have hb : m (B q₀ q₁) a = m (B q₀ q₁) u := Quotient.sound h
    have hs := congrArg (c (bookWPhysicalSegmentMiddleActive_subset normal bound rows q₀ q₁ z.1)) hb
    apply (bookWPhysicalSegmentFullPhase_eq_iff normal bound rows hβ q₀ q₁ z.1 a u).mpr
    exact hs)) z.2

local notation "G" => bookWPhysicalSegmentPhaseMap normal bound rows

theorem bookWPhysicalSegmentPhaseMap_mk (hβ : Surjective β) (q₀ q₁ : P) (t : τ) (a : T) :
    G hβ q₀ q₁ (t,m (B q₀ q₁) a) = Fq hβ q₀ q₁ t a := rfl

theorem bookWPhysicalSegmentPhaseMap_moment (hβ : Surjective β) (q₀ q₁ : P) (z : τ × V (B q₀ q₁)) :
    μ hβ (G hβ q₀ q₁ z).val = (ell q₀ q₁ z.1).val := by
  obtain ⟨t,u⟩ := z
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (H (B q₀ q₁)) u
  exact bookWPhysicalSegmentFullPhase_moment normal bound rows hβ q₀ q₁ t a

theorem bookWPhysicalSegmentPhaseMap_continuous (hβ : Surjective β) (q₀ q₁ : P) :
    Continuous (G hβ q₀ q₁) := by
  have hid : IsOpenQuotientMap (@id τ) := ⟨surjective_id,continuous_id,IsOpenMap.id⟩
  have hp := hid.prodMap (QuotientAddGroup.isOpenQuotientMap_mk (N := H (B q₀ q₁)))
  exact hp.isQuotientMap.continuous_iff.mpr (bookWPhysicalSegmentFullPhase_continuous normal bound rows hβ q₀ q₁)

theorem bookWPhysicalSegmentPhaseMap_surjective (hβ : Surjective β) (q₀ q₁ : P) :
    Surjective (G hβ q₀ q₁) := by
  intro y
  obtain ⟨t,ht⟩ := y.property
  let x := πw (σ (ell q₀ q₁ t))
  have hx : μ hβ x = (ell q₀ q₁ t).val :=
    bookWPhysicalPositiveLevel_moment normal bound rows hβ (ell q₀ q₁ t)
  have hy : y.val ∈ (μ hβ) ⁻¹' {μ hβ x} := ht.symm.trans hx.symm
  rw [bookWPhysicalMoment_fiber_residual_orbit normal bound rows hβ x] at hy
  obtain ⟨a,ha⟩ := hy
  exact ⟨(t,m (B q₀ q₁) a),Subtype.ext ha⟩

/-- For one time parameter the only identifications are the
quotient by the real active row set at that very actual label. -/
theorem bookWPhysicalSegmentPhaseMap_same_time (hβ : Surjective β) (q₀ q₁ : P) (t : τ)
    (z u : V (B q₀ q₁)) :
    G hβ q₀ q₁ (t,z) = G hβ q₀ q₁ (t,u) ↔
      c (bookWPhysicalSegmentMiddleActive_subset normal bound rows q₀ q₁ t) z =
        c (bookWPhysicalSegmentMiddleActive_subset normal bound rows q₀ q₁ t) u := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (H (B q₀ q₁)) z
  obtain ⟨d,rfl⟩ := QuotientAddGroup.mk'_surjective (H (B q₀ q₁)) u
  exact bookWPhysicalSegmentFullPhase_eq_iff normal bound rows hβ q₀ q₁ t a d

#print axioms bookWPhysicalSegmentFullPhase_moment
#print axioms bookWPhysicalSegmentFullPhase_eq_iff
#print axioms bookWPhysicalSegmentFullPhase_continuous
#print axioms bookWPhysicalSegmentPhaseMap_mk
#print axioms bookWPhysicalSegmentPhaseMap_moment
#print axioms bookWPhysicalSegmentPhaseMap_continuous
#print axioms bookWPhysicalSegmentPhaseMap_surjective
#print axioms bookWPhysicalSegmentPhaseMap_same_time
end CannasHarness.Chapter29LiteralBookWPhysicalSegmentPhaseMap
