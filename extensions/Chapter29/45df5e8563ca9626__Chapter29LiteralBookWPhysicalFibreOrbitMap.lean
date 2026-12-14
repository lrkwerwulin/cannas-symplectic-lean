import CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection
import CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1950000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalFibreOrbitMap
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalMomentFibres
open CannasHarness.Chapter29LiteralBookWPhysicalOpenProjection

variable {K I : Type} [Fintype K] (normal : I → K → ℤ) (bound : I → ℝ) (rows : Finset I)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "T" => (K → BookAddCircle)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "b" => bookWPhysicalPhaseNormal normal rows
local notation "R" => bookWPhysicalLevelRotation normal bound rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "res" => bookWPhysicalResidualRotation normal bound rows
local notation "Y" => BookWPhysicalMomentFibre normal bound rows
local notation "H" => literalBookActivePhaseSubgroup normal bound rows
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows

theorem bookWPhysicalResidual_moment (hβ : Surjective β) (x : Q) (t : T) :
    μ hβ (res hβ t x) = μ hβ x := by
  have h : res hβ t x ∈ range (fun t : T => res hβ t x) := ⟨t,rfl⟩
  rwa [← bookWPhysicalMoment_fiber_residual_orbit normal bound rows hβ x] at h

/-- The physical residual orbit map lands in the actual original
moment fibre, with no phase space used as its definition. -/
def bookWPhysicalFibreOrbit (hβ : Surjective β) (x : Q) (t : T) : Y hβ (μ hβ x) :=
  ⟨res hβ t x,bookWPhysicalResidual_moment normal bound rows hβ x t⟩

local notation "orb" => bookWPhysicalFibreOrbit normal bound rows

theorem bookWPhysicalFibreOrbit_continuous (hβ : Surjective β) (x : Q) :
    Continuous (orb hβ x) := by
  obtain ⟨w,rfl⟩ := bookWPhysicalProject_surjective normal bound rows x
  apply (literalBookStockPeriod_isOpenQuotientMap K).isQuotientMap.continuous_iff.mpr
  apply Continuous.subtype_mk
  let s := bookWPhysicalNormalRightInverse normal rows hβ
  have he (v : K → ℝ) : b (literalBookStockPeriod D (s v)) = literalBookStockPeriod K v := by
    rw [bookWPhysicalPhaseNormal_period,bookWPhysicalNormalRightInverse_apply]
  have he' : (fun v : K → ℝ => res hβ (literalBookStockPeriod K v) (πw w)) =
      fun v => πw (R (literalBookStockPeriod D (s v)) w) := by
    funext v
    rw [← he v,bookWPhysicalResidualRotation_project]
  change Continuous (fun v : K → ℝ => res hβ (literalBookStockPeriod K v) (πw w))
  rw [he']
  exact (bookWPhysicalProject_continuous normal bound rows).comp
    ((bookWPhysicalLevelRotation_continuous normal bound rows w).comp
      ((literalBookStockPeriod_isOpenQuotientMap D).continuous.comp s.toContinuousLinearMap.continuous))

theorem bookWPhysicalFibreOrbit_surjective (hβ : Surjective β) (x : Q) :
    Surjective (orb hβ x) := by
  intro y
  have h : y.val ∈ (μ hβ) ⁻¹' {μ hβ x} := y.property
  rw [bookWPhysicalMoment_fiber_residual_orbit normal bound rows hβ x] at h
  obtain ⟨t,ht⟩ := h
  exact ⟨t,Subtype.ext ht⟩

theorem bookWPhysicalFibreOrbit_eq_iff (hβ : Surjective β) (x : Q) (s t : T) :
    orb hβ x s = orb hβ x t ↔
      QuotientAddGroup.mk' (H (μ hβ x)) s = QuotientAddGroup.mk' (H (μ hβ x)) t := by
  have hd : res hβ s x = res hβ t x ↔ res hβ (s-t) x = x := by
    constructor
    · intro h
      rw [sub_eq_add_neg,add_comm s (-t),bookWPhysicalResidualRotation_add,h,
        ← bookWPhysicalResidualRotation_add,neg_add_cancel,bookWPhysicalResidualRotation_zero]
    · intro h
      calc
        res hβ s x = res hβ (t+(s-t)) x := by rw [add_comm t (s-t),sub_add_cancel]
        _ = res hβ t (res hβ (s-t) x) := bookWPhysicalResidualRotation_add normal bound rows hβ t _ x
        _ = res hβ t x := congrArg (res hβ t) h
  constructor
  · intro h
    have hc := hd.mp (congrArg Subtype.val h)
    rw [← sub_eq_zero,← map_sub]
    change ((s-t : T) : Qt (μ hβ x)) = 0
    rw [QuotientAddGroup.eq_zero_iff,← bookWPhysicalResidualStabilizer_eq_active normal bound rows hβ x]
    exact (bookWPhysicalResidualStabilizer_mem normal bound rows hβ x (s-t)).mpr hc
  · intro h
    apply Subtype.ext
    apply hd.mpr
    rw [← sub_eq_zero,← map_sub] at h
    change ((s-t : T) : Qt (μ hβ x)) = 0 at h
    rw [QuotientAddGroup.eq_zero_iff,← bookWPhysicalResidualStabilizer_eq_active normal bound rows hβ x] at h
    exact (bookWPhysicalResidualStabilizer_mem normal bound rows hβ x (s-t)).mp h

/-- The orbit map on the literal phase quotient by exactly the
active rows at the actual physical moment label. -/
def bookWPhysicalFibrePhaseMap (hβ : Surjective β) (x : Q) : Qt (μ hβ x) → Y hβ (μ hβ x) :=
  Quotient.lift (orb hβ x) (fun s t h =>
    (bookWPhysicalFibreOrbit_eq_iff normal bound rows hβ x s t).mpr (Quotient.sound h))

local notation "Φ" => bookWPhysicalFibrePhaseMap normal bound rows

theorem bookWPhysicalFibrePhaseMap_mk (hβ : Surjective β) (x : Q) (s : T) :
    Φ hβ x (QuotientAddGroup.mk' (H (μ hβ x)) s) = orb hβ x s := rfl

theorem bookWPhysicalFibrePhaseMap_bijective (hβ : Surjective β) (x : Q) :
    Bijective (Φ hβ x) := by
  let m := QuotientAddGroup.mk' (H (μ hβ x))
  have hm : Surjective m := QuotientAddGroup.mk'_surjective _
  constructor
  · intro z t h
    obtain ⟨u,rfl⟩ := hm z
    obtain ⟨v,rfl⟩ := hm t
    exact (bookWPhysicalFibreOrbit_eq_iff normal bound rows hβ x u v).mp h
  · intro y
    obtain ⟨t,ht⟩ := bookWPhysicalFibreOrbit_surjective normal bound rows hβ x y
    exact ⟨m t,ht⟩

theorem bookWPhysicalFibrePhaseMap_continuous (hβ : Surjective β) (x : Q) :
    Continuous (Φ hβ x) := by
  apply (QuotientAddGroup.isOpenQuotientMap_mk (N := H (μ hβ x))).isQuotientMap.continuous_iff.mpr
  exact bookWPhysicalFibreOrbit_continuous normal bound rows hβ x

theorem bookWPhysicalFibrePhaseMap_translate (hβ : Surjective β) (x : Q) (t : T)
    (s : Qt (μ hβ x)) :
    (Φ hβ x (QuotientAddGroup.mk' (H (μ hβ x)) t + s)).val =
      res hβ t (Φ hβ x s).val := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (H (μ hβ x)) s
  rw [← map_add]
  exact bookWPhysicalResidualRotation_add normal bound rows hβ t a x

#print axioms bookWPhysicalResidual_moment
#print axioms bookWPhysicalFibreOrbit_continuous
#print axioms bookWPhysicalFibreOrbit_surjective
#print axioms bookWPhysicalFibreOrbit_eq_iff
#print axioms bookWPhysicalFibrePhaseMap_mk
#print axioms bookWPhysicalFibrePhaseMap_bijective
#print axioms bookWPhysicalFibrePhaseMap_continuous
#print axioms bookWPhysicalFibrePhaseMap_translate
end CannasHarness.Chapter29LiteralBookWPhysicalFibreOrbitMap
