import CannasHarness.Chapter28ActualCornerPeriodDifference

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace CannasHarness.Chapter28ActualPhysicalPeriodAngleDifference
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter28ActualCornerPeriodDifference

variable {N:Type}
local notation "Rᵖ" => (N→ℝ)
local notation "G" => (N→Circle)
local notation "ep" => (actualStockPeriodExp (K:=N))

/-- Exact period lattice of equal original G phases, by the
empty-active case of the certified period-one pair formula. -/
theorem actualOriginalStockPeriodExp_eq_integerDifference
    (a b:Rᵖ) (he:ep a=ep b) (i:N) : (a-b) i∈range (Int.cast:ℤ→ℝ) := by
  let lift (v:Rᵖ) : (Empty⊕N)→ℝ := Sum.elim Empty.elim v
  have h : actualStockCornerPairPeriodExp (lift a)=actualStockCornerPairPeriodExp (lift b) :=
    Prod.ext he (funext (fun z↦nomatch z))
  exact actualStockCornerPairPeriodExp_eq_integerDifference (lift a) (lift b) h (Sum.inr i)

variable {Z:Type} [TopologicalSpace Z]

/-- Physically marked period-one angles of the same original
phase, but potentially different anchor phases, differ by an
actual constant real vector on the exact preconnected domain. -/
theorem actualOriginalPhysicalPeriodAngleDifference_constant
    (D:Set Z) (hD:IsPreconnected D) (q:Z) (hq:q∈D)
    (a b:Z→Rᵖ) (ha:ContinuousOn a D) (hb:ContinuousOn b D) (C₀ C₁:G)
    (hPhase:∀u∈D,C₀*ep (a u)=C₁*ep (b u)) :
    let κ := a q-b q
    ep κ=C₁/C₀ ∧ EqOn (fun u↦a u-b u) (fun _↦κ) D := by
  let d := fun u↦a u-b u
  have he (u:Z) (hu:u∈D) : ep (d u)=C₁/C₀ := by
    apply mul_right_cancel (b:=ep (b u))
    have hE : ep (d u)*ep (b u)=ep (a u) := by
      rw [←actualStockPeriodExp_add]
      change ep (a u-b u+b u)=ep (a u)
      rw [sub_add_cancel]
    rw [hE]
    apply mul_left_cancel (a:=C₀)
    calc
      C₀*ep (a u)=C₁*ep (b u) := hPhase u hu
      _=C₀*((C₁/C₀)*ep (b u)) := by rw [←mul_assoc,mul_comm C₀ (C₁/C₀),div_mul_cancel]
  refine ⟨he q hq,?_⟩
  intro u hu
  funext i
  have hI : IsDiscrete (range (Int.cast:ℤ→ℝ)) :=
    _root_.IsInducing.isDiscrete_range Real.isometry_intCast.isEmbedding.isInducing
  have hc : ContinuousOn (fun x↦(d x-d q) i) D :=
    (continuous_apply i).comp_continuousOn ((ha.sub hb).sub continuousOn_const)
  have hMap : MapsTo (fun x↦(d x-d q) i) D (range (Int.cast:ℤ→ℝ)) := fun v hv↦
    actualOriginalStockPeriodExp_eq_integerDifference (d v) (d q) ((he v hv).trans (he q hq).symm) i
  have h := hD.constant_of_mapsTo hI hc hMap hu hq
  change d u i=d q i
  exact sub_eq_zero.mp (by simpa only [sub_self,Pi.zero_apply,Pi.sub_apply] using h)

#print axioms actualOriginalStockPeriodExp_eq_integerDifference
#print axioms actualOriginalPhysicalPeriodAngleDifference_constant
end CannasHarness.Chapter28ActualPhysicalPeriodAngleDifference
