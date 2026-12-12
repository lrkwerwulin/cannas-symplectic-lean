import CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
import Mathlib.Topology.DiscreteSubset

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace CannasHarness.Chapter28ActualCornerPeriodDifference
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift

variable {I J:Type}
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "e" => (actualStockCornerPairPeriodExp (I:=I) (J:=J))

/-- Add genuine period-one angles of the existing pair of stock tori. -/
theorem actualStockCornerPairPeriodExp_add (a b:Uᵃ) : e (a+b)=e a*e b := by
  apply Prod.ext
  · exact actualStockPeriodExp_add (a∘Sum.inr) (b∘Sum.inr)
  · exact actualStockPeriodExp_add (a∘Sum.inl) (b∘Sum.inl)

/-- Equality of the actual pair exponential puts every difference
in the period-one integral lattice, in the original slot labels. -/
theorem actualStockCornerPairPeriodExp_eq_integerDifference
    (a b:Uᵃ) (h:e a=e b) (i:I⊕J) : (a-b) i∈range (Int.cast:ℤ→ℝ) := by
  have h0 : Circle.exp (2*Real.pi*a i)=Circle.exp (2*Real.pi*b i) := by
    cases i with
    | inl i => exact congrArg (fun z:((J→Circle)×(I→Circle))↦z.2 i) h
    | inr j => exact congrArg (fun z:((J→Circle)×(I→Circle))↦z.1 j) h
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp h0
  refine ⟨n,?_⟩
  change (n:ℝ)=a i-b i
  apply mul_left_cancel₀ (show 2*Real.pi≠0 by positivity)
  calc
    (2*Real.pi)*(n:ℝ) = 2*Real.pi*a i-2*Real.pi*b i := by linarith only [hn]
    _ = _ := by ring

variable {Z:Type} [TopologicalSpace Z]

/-- Two lifts of exactly the same actual phase differ by a
constant integral vector on any preconnected *within* domain.
This needs no extension or smoothness across a corner. -/
theorem actualStockCornerPeriodDifference_constant
    (D:Set Z) (hD:IsPreconnected D) (a b:Z→Uᵃ)
    (ha:ContinuousOn a D) (hb:ContinuousOn b D)
    (he:∀u∈D,e (a u)=e (b u)) (p:Z) (hp:p∈D) :
    ∀u∈D,a u-b u=a p-b p := by
  intro u hu
  funext i
  have hMap : MapsTo (fun q↦(a q-b q) i) D (range (Int.cast:ℤ→ℝ)) :=
    fun q hq↦actualStockCornerPairPeriodExp_eq_integerDifference (a q) (b q) (he q hq) i
  have hDisc : IsDiscrete (range (Int.cast:ℤ→ℝ)) :=
    _root_.IsInducing.isDiscrete_range Real.isometry_intCast.isEmbedding.isInducing
  exact hD.constant_of_mapsTo hDisc
    ((continuous_apply i).comp_continuousOn (ha.sub hb)) hMap hu hp

/-- Centering the three lifts at the same value kills their
entire additive integer ambiguity, not just modulo periods. -/
theorem actualStockCornerPeriodOne_add_of_sameAnchor
    (D:Set Z) (hD:IsPreconnected D) (p:Z) (hp:p∈D)
    (a b w:Z→Uᵃ) (ha:ContinuousOn a D) (hb:ContinuousOn b D) (hw:ContinuousOn w D)
    (ha₀:a p=0) (hb₀:b p=0) (hw₀:w p=0)
    (he:∀u∈D,e (w u)=e (b u)*e (a u)) :
    EqOn w (fun u↦b u+a u) D := by
  have h := actualStockCornerPeriodDifference_constant D hD w (fun u↦b u+a u) hw (hb.add ha)
    (fun u hu↦(he u hu).trans (actualStockCornerPairPeriodExp_add (b u) (a u)).symm) p hp
  intro u hu
  exact sub_eq_zero.mp (by simpa only [ha₀,hb₀,hw₀,add_zero,sub_self] using h u hu)

#print axioms actualStockCornerPairPeriodExp_add
#print axioms actualStockCornerPairPeriodExp_eq_integerDifference
#print axioms actualStockCornerPeriodDifference_constant
#print axioms actualStockCornerPeriodOne_add_of_sameAnchor
end CannasHarness.Chapter28ActualCornerPeriodDifference
