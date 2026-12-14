import CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
import Mathlib.Topology.Algebra.Group.Quotient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function Topology IsManifold
open scoped Manifold
namespace CannasHarness.Chapter28ActualBookCircleImageQuotientTopology
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion

variable {n : ℕ}

/-- The subgroup is the actual image of the original integer circle
cocharacter, with no choice of complement or change of mark. -/
abbrev actualBookCircleImage (z : Fin n → ℤ) : Subgroup (ActualBookUnitTorus n) :=
  (actualBookUnitCircleAlong z).range

/-- The stock group quotient by the literal original circle image. -/
abbrev ActualBookResidualPhaseGroup (z : Fin n → ℤ) :=
  ActualBookUnitTorus n ⧸ actualBookCircleImage z

def actualBookResidualPhaseProjection (z : Fin n → ℤ) :
    ActualBookUnitTorus n →* ActualBookResidualPhaseGroup z :=
  QuotientGroup.mk' (actualBookCircleImage z)

theorem actualBookUnitCircleClock_surjective : Surjective actualBookUnitCircleClock := by
  intro a
  exact ⟨Quotient.out (Multiplicative.toAdd a), QuotientAddGroup.out_eq' _⟩

/-- Equality in the genuine group quotient has exactly the original
period-one clock criterion, not merely equality of the actions. -/
theorem actualBookResidualPhaseProjection_eq_iff_clock (z : Fin n → ℤ)
    (g k : ActualBookUnitTorus n) :
    actualBookResidualPhaseProjection z g = actualBookResidualPhaseProjection z k ↔
      ∃ t : ℝ, g * actualBookUnitCircleAlong z (actualBookUnitCircleClock t) = k := by
  change QuotientGroup.mk' (actualBookCircleImage z) g = QuotientGroup.mk' (actualBookCircleImage z) k ↔ _
  rw [QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨a, ha, hk⟩
    change ∃ c : ActualBookUnitCircle, actualBookUnitCircleAlong z c = a at ha
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨t, rfl⟩ := actualBookUnitCircleClock_surjective c
    exact ⟨t, hk⟩
  · rintro ⟨t, hk⟩
    exact ⟨_, ⟨actualBookUnitCircleClock t, rfl⟩, hk⟩

theorem actualBookCircleImage_isCompact (z : Fin n → ℤ) :
    IsCompact (actualBookCircleImage z : Set (ActualBookUnitTorus n)) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  letI : CompactSpace ActualBookUnitCircle := (inferInstance : CompactSpace (AddCircle (1 : ℝ)))
  letI : ChartedSpace ℝ ActualBookUnitCircle := actualBookUnitCircleChartedSpace
  letI : ChartedSpace (Fin n → ℝ) (ActualBookUnitTorus n) := actualBookUnitTorusChartedSpace n
  exact isCompact_range (actualBookUnitCircleAlong_contMDiff z).continuous

private theorem unitAddCircle_t2 : T2Space (AddCircle (1 : ℝ)) := by
  apply IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr
  let f : ℝ → AddCircle (1 : ℝ) := fun x ↦ (x : AddCircle (1 : ℝ))
  have hq : IsQuotientMap f := isQuotientMap_quotient_mk'
  apply hq.isCoinducing.isClosed_preimage.mp
  have hk : f ⁻¹' ({0} : Set (AddCircle (1 : ℝ))) = range (fun k : ℤ ↦ (k : ℝ)) := by
    ext x
    change (x : AddCircle (1 : ℝ)) = 0 ↔ ∃ k : ℤ, (k : ℝ) = x
    simpa only [Int.smul_one_eq_cast] using
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := x))
  rw [hk]
  exact Int.isClosedEmbedding_coe_real.isClosed_range

theorem actualBookCircleImage_isClosed (z : Fin n → ℤ) :
    IsClosed (actualBookCircleImage z : Set (ActualBookUnitTorus n)) := by
  haveI : T2Space (AddCircle (1 : ℝ)) := unitAddCircle_t2
  letI : T2Space (ActualBookUnitTorus n) := (inferInstance : T2Space (Fin n → AddCircle (1 : ℝ)))
  exact (actualBookCircleImage_isCompact z).isClosed

theorem actualBookResidualPhaseProjection_openQuotient (z : Fin n → ℤ) :
    IsOpenQuotientMap (actualBookResidualPhaseProjection z : ActualBookUnitTorus n → ActualBookResidualPhaseGroup z) := by
  exact QuotientGroup.isOpenQuotientMap_mk

/-- The same quotient topology makes this actual group compact and
Hausdorff, with continuous group operations. -/
theorem actualBookResidualPhaseGroup_compactHausdorffTopological (z : Fin n → ℤ) :
    CompactSpace (ActualBookResidualPhaseGroup z) ∧
      T2Space (ActualBookResidualPhaseGroup z) ∧
        IsTopologicalGroup (ActualBookResidualPhaseGroup z) := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  letI : CompactSpace (ActualBookUnitTorus n) := (inferInstance : CompactSpace (Fin n → AddCircle (1 : ℝ)))
  letI : IsClosed (actualBookCircleImage z : Set (ActualBookUnitTorus n)) := actualBookCircleImage_isClosed z
  exact ⟨inferInstance, inferInstance, inferInstance⟩

#print axioms actualBookResidualPhaseProjection
#print axioms actualBookUnitCircleClock_surjective
#print axioms actualBookResidualPhaseProjection_eq_iff_clock
#print axioms actualBookCircleImage_isCompact
#print axioms actualBookCircleImage_isClosed
#print axioms actualBookResidualPhaseProjection_openQuotient
#print axioms actualBookResidualPhaseGroup_compactHausdorffTopological
end CannasHarness.Chapter28ActualBookCircleImageQuotientTopology
