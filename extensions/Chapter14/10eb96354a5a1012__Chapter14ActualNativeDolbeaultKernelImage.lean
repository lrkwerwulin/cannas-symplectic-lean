import CannasHarness.Chapter14ActualNativeDolbeaultIdentities

/-!
# Literal native Dolbeault kernel and image

The smooth bidegree spaces are precisely the prior native spaces, now
indexed by two natural numbers. The outgoing map is the same verified
bar-partial. At degree zero the incoming image is zero; at successor
degree it is the actual linear image, not a span of a named relation.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1060000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

def cxActualNativeBidegreePositive (p q : ℕ) : Fin (p+q+1) :=
  ⟨p, by omega⟩

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

abbrev cxActualNativeSmoothBidegree (p q : ℕ) : Submodule ℂ (cxNativeAltField E M (p+q)) :=
  cxNativeCoeffTypeSections E M ∞ (p+q) (cxActualNativeBidegreePositive p q)

def cxActualNativeDolbeaultDifferential (p q : ℕ) :
    cxActualNativeSmoothBidegree E M p q →ₗ[ℂ] cxActualNativeSmoothBidegree E M p (q+1) :=
  cxActualNativeBarPartialLinear E M (cxActualNativeBidegreePositive p q)

theorem cx_actual_native_dolbeault_differential_square_zero (p q : ℕ) :
    (cxActualNativeDolbeaultDifferential E M p (q+1)).comp
      (cxActualNativeDolbeaultDifferential E M p q) = 0 :=
  (cx_actual_native_dolbeault_operator_identities E M (cxActualNativeBidegreePositive p q)).1

def cxActualNativeDolbeaultCycles (p q : ℕ) :
    Submodule ℂ (cxActualNativeSmoothBidegree E M p q) :=
  (cxActualNativeDolbeaultDifferential E M p q).ker

def cxActualNativeDolbeaultBoundaries (p : ℕ) :
    (q : ℕ) → Submodule ℂ (cxActualNativeSmoothBidegree E M p q)
  | 0 => ⊥
  | q+1 => (cxActualNativeDolbeaultDifferential E M p q).range

theorem cx_actual_native_dolbeault_boundaries_le_cycles (p q : ℕ) :
    cxActualNativeDolbeaultBoundaries E M p q ≤ cxActualNativeDolbeaultCycles E M p q := by
  cases q with
  | zero => exact bot_le
  | succ q =>
    intro u hu
    change ∃ v : cxActualNativeSmoothBidegree E M p q,
      cxActualNativeDolbeaultDifferential E M p q v = u at hu
    obtain ⟨v,rfl⟩ := hu
    exact DFunLike.congr_fun (cx_actual_native_dolbeault_differential_square_zero E M p q) v

def cxActualNativeDolbeaultBoundariesInCycles (p q : ℕ) :
    Submodule ℂ (cxActualNativeDolbeaultCycles E M p q) :=
  (cxActualNativeDolbeaultBoundaries E M p q).comap (cxActualNativeDolbeaultCycles E M p q).subtype

theorem cx_actual_native_dolbeault_denominator_maps_to_exact_boundaries (p q : ℕ) :
    (cxActualNativeDolbeaultBoundariesInCycles E M p q).map
      (cxActualNativeDolbeaultCycles E M p q).subtype =
      cxActualNativeDolbeaultBoundaries E M p q := by
  ext u
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact hv
  · intro hu
    exact ⟨⟨u,cx_actual_native_dolbeault_boundaries_le_cycles E M p q hu⟩, hu, rfl⟩

end

#print axioms cxActualNativeDolbeaultDifferential
#print axioms cx_actual_native_dolbeault_differential_square_zero
#print axioms cxActualNativeDolbeaultCycles
#print axioms cxActualNativeDolbeaultBoundaries
#print axioms cx_actual_native_dolbeault_boundaries_le_cycles
#print axioms cxActualNativeDolbeaultBoundariesInCycles
#print axioms cx_actual_native_dolbeault_denominator_maps_to_exact_boundaries

end CannasHarness.Chapter14ActualComplexification
