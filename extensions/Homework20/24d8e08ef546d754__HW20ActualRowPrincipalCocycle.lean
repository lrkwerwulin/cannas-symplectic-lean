import CannasHarness.HW20ActualRowPrincipalProduct

/-! Genuine unitary coordinates of the same full-group HW20(1)
trivializations on their actual overlaps. The original total action is
on the left, so changes of chosen section act on the fiber on the right. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000

noncomputable section
open Function Set Topology Bundle
open scoped Matrix Matrix.Norms.Elementwise

namespace CannasHarness.Smooth.HW20ActualRowPrincipalCocycle

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet
open CannasHarness.Smooth.HW20ActualRowOrbitWindow
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowPrincipalProduct

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "Cspec" => ActualRowOrbitChartSpec ι κ
local notation "π₀" => (actualRowOrbitProject : Z → Q)

abbrev actualRowPrincipalBaseOf (a : Cspec) : Set Q := actualRowPrincipalBase a.2.2.2

abbrev actualRowPrincipalCommonBase (a b : Cspec) : Set Q :=
  actualRowPrincipalBaseOf a ∩ actualRowPrincipalBaseOf b

/-- The actual group coordinate of a's actual section in b's chart.
Only the literal true common base will be used. -/
def actualRowPrincipalSwitch (a b : Cspec) (q : Q) : G :=
  actualRowPrincipalPhase b.2.2.2 (actualRowQuotientLocalSection a.2.2.2 q)

private theorem actualRowPrincipalSwitch_section_mem (a b : Cspec) (q : Q)
    (ha : q ∈ actualRowPrincipalBaseOf a) (hb : q ∈ actualRowPrincipalBaseOf b) :
    actualRowQuotientLocalSection a.2.2.2 q ∈ actualRowPrincipalSource b.2.2.2 := by
  change π₀ (actualRowQuotientLocalSection a.2.2.2 q) ∈ actualRowPrincipalBaseOf b
  rwa [actualRowQuotientLocalSection_rightInv a.2.2.2 ha]

theorem actualRowPrincipalSwitch_val (a b : Cspec) (q : Q)
    (ha : q ∈ actualRowPrincipalBaseOf a) (hb : q ∈ actualRowPrincipalBaseOf b) :
    (actualRowPrincipalSwitch a b q).val =
      (actualRowQuotientLocalSection a.2.2.2 q).val *
        (actualRowQuotientLocalSection b.2.2.2 q).valᴴ := by
  rw [actualRowPrincipalSwitch,
    actualRowPrincipalPhase_val b.2.2.2 _ (actualRowPrincipalSwitch_section_mem a b q ha hb),
    actualRowQuotientLocalSection_rightInv a.2.2.2 ha]

/-- The literal original frame in section a is obtained by acting by
the actual a→b switch on section b. -/
theorem actualRowPrincipalSwitch_action (a b : Cspec) (q : Q)
    (ha : q ∈ actualRowPrincipalBaseOf a) (hb : q ∈ actualRowPrincipalBaseOf b) :
    actualUnitaryRowMultiply (actualRowPrincipalSwitch a b q)
      (actualRowQuotientLocalSection b.2.2.2 q) =
        actualRowQuotientLocalSection a.2.2.2 q := by
  have h := actualRowPrincipalPhase_recovers b.2.2.2 _
    (actualRowPrincipalSwitch_section_mem a b q ha hb)
  rwa [actualRowQuotientLocalSection_rightInv a.2.2.2 ha] at h

theorem actualRowPrincipalSwitch_self (a : Cspec) (q : Q)
    (ha : q ∈ actualRowPrincipalBaseOf a) :
    actualRowPrincipalSwitch a a q = 1 :=
  Subtype.ext ((actualRowPrincipalSwitch_val a a q ha ha).trans
    (actualRowQuotientLocalSection a.2.2.2 q).property)

/-- The genuine triple-overlap cocycle in the actual stock U(k),
with no quotient by any stabilizer and no reversed factors. -/
theorem actualRowPrincipalSwitch_cocycle (a b c : Cspec) (q : Q)
    (ha : q ∈ actualRowPrincipalBaseOf a) (hb : q ∈ actualRowPrincipalBaseOf b)
    (hc : q ∈ actualRowPrincipalBaseOf c) :
    actualRowPrincipalSwitch a b q * actualRowPrincipalSwitch b c q =
      actualRowPrincipalSwitch a c q := by
  symm
  apply actualRowPrincipalPhase_eq_of_action c.2.2.2 _
    (actualRowPrincipalSwitch_section_mem a c q ha hc)
  rw [actualRowQuotientLocalSection_rightInv a.2.2.2 ha,actualRowMultiply_mul,
    actualRowPrincipalSwitch_action b c q hb hc,actualRowPrincipalSwitch_action a b q ha hb]

theorem actualRowPrincipalSwitch_reverse (a b : Cspec) (q : Q)
    (ha : q ∈ actualRowPrincipalBaseOf a) (hb : q ∈ actualRowPrincipalBaseOf b) :
    actualRowPrincipalSwitch b a q = (actualRowPrincipalSwitch a b q)⁻¹ := by
  have h := (actualRowPrincipalSwitch_cocycle a b a q ha hb ha).trans
    (actualRowPrincipalSwitch_self a q ha)
  calc
    _ = (actualRowPrincipalSwitch a b q)⁻¹ *
        (actualRowPrincipalSwitch a b q * actualRowPrincipalSwitch b a q) := by
      rw [← mul_assoc,inv_mul_cancel,one_mul]
    _ = _ := by rw [h,mul_one]

/-- Exact whole-group coordinate change of the already installed
stock charts on the literal intersection. Every g is allowed. -/
theorem actualRowPrincipalSwitch_chart (a b : Cspec) (q : Q) (g : G)
    (ha : q ∈ actualRowPrincipalBaseOf a) (hb : q ∈ actualRowPrincipalBaseOf b) :
    actualRowPrincipalTrivialization b.2.2.2
      ((actualRowPrincipalTrivialization a.2.2.2).toOpenPartialHomeomorph.symm (q,g)) =
        (q,g * actualRowPrincipalSwitch a b q) := by
  let B := actualRowQuotientLocalSection a.2.2.2 q
  have h := actualRowPrincipalTrivialization_equivariant b.2.2.2 B
    (actualRowPrincipalSwitch_section_mem a b q ha hb) g
  have hq : π₀ B = q := actualRowQuotientLocalSection_rightInv a.2.2.2 ha
  exact h.trans (congrArg (fun v : Q ↦ (v,g * actualRowPrincipalSwitch a b q)) hq)

theorem actualRowPrincipalSwitch_coordChange (a b : Cspec) (q : Q) (g : G)
    (ha : q ∈ actualRowPrincipalBaseOf a) (hb : q ∈ actualRowPrincipalBaseOf b) :
    (actualRowPrincipalTrivialization a.2.2.2).coordChange
      (actualRowPrincipalTrivialization b.2.2.2) q g =
        g * actualRowPrincipalSwitch a b q :=
  congrArg Prod.snd (actualRowPrincipalSwitch_chart a b q g ha hb)

#print axioms actualRowPrincipalSwitch_val
#print axioms actualRowPrincipalSwitch_action
#print axioms actualRowPrincipalSwitch_self
#print axioms actualRowPrincipalSwitch_cocycle
#print axioms actualRowPrincipalSwitch_reverse
#print axioms actualRowPrincipalSwitch_chart
#print axioms actualRowPrincipalSwitch_coordChange
end CannasHarness.Smooth.HW20ActualRowPrincipalCocycle
