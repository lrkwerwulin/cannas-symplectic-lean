import CannasHarness.Chapter28ClockSaturatedOrbitQuotient
import CannasHarness.Chapter30ActualFixedOrbitTensorDescent

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology TopologicalSpace IsManifold Matrix
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ClockOrbitExactDescentBridge
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open Cannas.ActualBookNearbyFree

section SameCarrier
variable {G X : Type*} [AddGroup G] [AddAction G X]

/-- The standard multiplicative type-tag does not change an orbit
relation: both relations have exactly the same phase representatives. -/
theorem clockOrbitBook_same_setoid :
    MulAction.orbitRel (Multiplicative G) X = AddAction.orbitRel G X := rfl

/-- Even the class map is definitionally the same, not merely related
by a second choice of a quotient manifold. -/
theorem clockOrbitBook_same_projection (x : X) :
    (bookBandOrbitClass (Multiplicative G) x : ClockOrbitQuotient G X) =
      clockOrbitProjection G x := rfl

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace X]
  [ChartedSpace E X] [ChartedSpace P (ClockOrbitQuotient G X)]
local notation "Q" => ClockOrbitQuotient G X
local notation "π" => (clockOrbitProjection G : X → Q)
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,P)

/-- This is the very same supplied native atlas. Only the
typeclass head used by the multiplicative supplier is made visible. -/
@[reducible] def clockOrbitBookTaggedChartedSpace :
    ChartedSpace P (BookBandOrbitQuotient (Multiplicative G) X) := by
  change ChartedSpace P (ClockOrbitQuotient G X)
  infer_instance

/-- Package just the actual given projection and its genuine chartwise
section, on the exact inherited quotient and installed atlas, for the
previously verified fixed-orbit descent proof. -/
def clockOrbitBookProjection (hP : ContMDiff IE IP ∞ π)
    (hS : ∀ x : X, let U := (chartAt P (π x)).source
      ∃ s : Q → X, ContMDiffOn IP IE ∞ s U ∧ EqOn (π ∘ s) id U) :
    letI := clockOrbitBookTaggedChartedSpace (G:=G) (X:=X) (P:=P)
    BookFixedOrbitProjection (E:=E) (F:=P) (Multiplicative G) (X:=X) := by
  letI := clockOrbitBookTaggedChartedSpace (G:=G) (X:=X) (P:=P)
  refine ⟨hP,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := book_band_orbit_class_surjective (Multiplicative G) (Y:=X) y
  obtain ⟨s,hs,hπs⟩ := hS x
  let c := chartAt P (π x)
  let U : Opens Q := ⟨c.source,c.open_source⟩
  refine ⟨U,mem_chart_source P (π x),fun b => s b.val,?_,?_⟩
  · intro b
    exact contMDiffAt_subtype_iff.mpr (hs.contMDiffAt (c.open_source.mem_nhds b.property))
  · exact fun b => hπs b.property

end SameCarrier

section TwoSlots
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Read the already signed continuous bilinear pairing as an actual
two-slot alternating map. The inputs retain their order; there is no
antisymmetrization factor and no regularity assertion about a field. -/
def clockPairingAlternatingTwo (β : E →L[ℝ] E →L[ℝ] ℝ) (hAlt : ∀ u, β u u = 0) :
    E [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := β (v 0) (v 1)
  map_update_add' := by
    intro _ v i a b
    fin_cases i <;> simp [Function.update,map_add]
  map_update_smul' := by
    intro _ v i a b
    fin_cases i <;> simp [Function.update,map_smul]
  map_eq_zero_of_eq' := by
    intro v i j h he
    have h' : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact (he rfl).elim
      · exact h
      · exact h.symm
      · exact (he rfl).elim
    rw [h',hAlt]
  cont := (β.continuous.comp (continuous_apply 0)).clm_apply (continuous_apply 1)

theorem clockPairingAlternatingTwo_pair (β : E →L[ℝ] E →L[ℝ] ℝ)
    (hAlt : ∀ u, β u u = 0) (u v : E) :
    clockPairingAlternatingTwo β hAlt ![u,v] = β u v := rfl

end TwoSlots

#print axioms clockOrbitBook_same_setoid
#print axioms clockOrbitBook_same_projection
#print axioms clockOrbitBookTaggedChartedSpace
#print axioms clockOrbitBookProjection
#print axioms clockPairingAlternatingTwo_pair
end CannasHarness.Chapter28ClockOrbitExactDescentBridge
