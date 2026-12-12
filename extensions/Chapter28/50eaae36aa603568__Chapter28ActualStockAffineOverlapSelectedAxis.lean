import CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
import CannasHarness.Chapter28ActualSignedChartAffineEntry

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold

namespace CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "G" => (N→Circle)
local notation "L" => (J→Circle)
local notation "C" => (I→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

def actualStockSinglePhase (i:I) (a:Circle) : C := Function.update 1 i a

def actualStockSingleRotate (i:I) (a:Circle) (x:X) : X :=
  (x.1,x.2.1,fun j↦(actualStockSinglePhase i a j:Complex)*x.2.2 j)

omit [Fintype I] [Fintype J] in
theorem actualStockSingleRotate_read (i:I) (a:Circle) (x:X) :
    (actualStockSingleRotate i a x).2.2 i=(a:Complex)*x.2.2 i := by
  simp [actualStockSingleRotate,actualStockSinglePhase]

omit [Fintype I] [Fintype J] in
theorem actualStockSingleRotate_other {i j:I} (h:j≠i) (a:Circle) (x:X) :
    (actualStockSingleRotate i a x).2.2 j=x.2.2 j := by
  simp [actualStockSingleRotate,actualStockSinglePhase,Function.update_of_ne h]

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₘ" => 𝓘(ℝ,E)

/-- The selected original action is the literal marked monomial.
In these exact already-constructed affine charts the same physical
circle rotates this complex coordinate only. -/
theorem actualStockAffineChart_selectedCircle
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (i:I) (a:Circle) (x:X) (hx:x∈A.nativeChart.source) :
    actualStockSingleRotate i a x∈A.nativeChart.source ∧
      A.nativeChart (actualStockSingleRotate i a x)=
        ψ.action (integerTorusHom (fun n i↦B (Sum.inl i) n) (actualStockSinglePhase i a)) (A.nativeChart x) := by
  let t := actualStockSinglePhase i a
  let h := χ.symm t
  have hP : (actualFullStockCharacterRepresentation I H χ.toMonoidHom h) x.2.2=
      (fun j↦(t j:Complex)*x.2.2 j) := by
    funext j
    rw [actualFullStockCharacterRepresentation_apply]
    change (χ (χ.symm t) j:Complex)*x.2.2 j=(t j:Complex)*x.2.2 j
    rw [χ.apply_symm_apply]
  have hR : ((1:L)*x.1,x.2.1,(actualFullStockCharacterRepresentation I H χ.toMonoidHom h) x.2.2)=
      actualStockSingleRotate i a x := Prod.ext (one_mul _) (Prod.ext rfl hP)
  have hs := A.stable 1 h x hx
  have he := A.equivariant 1 h x hx
  rw [hR] at hs he
  change A.nativeChart (actualStockSingleRotate i a x)=
    ψ.action (actualBookStockFreeMonomial B 1*(χ.symm t).val) (A.nativeChart x) at he
  rw [map_one,one_mul,hMark t] at he
  exact ⟨hs,he⟩

omit [DecidableEq I] in
/-- The ACTUAL original moment on the selected primitive period
direction is its center value minus the original coordinate's
squared radius. This is extracted from the accepted affine chart
fields; the varying free tail is not presumed to vanish. -/
theorem actualStockAffineChart_selectedMoment
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (i:I) (x:X) (hx:x∈A.nativeChart.source) :
    let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
    μ (A.nativeChart x) ξ=μ (A.nativeChart (1,0)) ξ-‖x.2.2 i‖^2 := by
  let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
  change μ (A.nativeChart x) ξ=_
  rw [A.affine x hx]
  change μ (A.nativeChart (1,0)) ξ+A.lin x.2.1 ξ+A.tail x.2.2 ξ=_
  rw [A.linear_active x.2.1 i,A.tail_active x.2.2 i]
  simp only [add_zero,one_mul,ContinuousLinearEquiv.refl_apply,Equiv.refl_apply,
    Complex.normSq_eq_norm_sq,sub_eq_add_neg,ξ]

variable {E' M':Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace M'] [ChartedSpace E' M']
local notation "Iₘ'" => 𝓘(ℝ,E')

/-- Use two original signed affine charts and the genuine native
original comparison to derive BOTH overlap laws at one original
marked active slot. Only the selected signed center component,
rather than equality of the whole chart-center moment vector, is
needed for radius preservation. -/
theorem actualStockAffineOverlap_selectedAxis_laws
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (ψ':SmoothAction Dɢ G E' M') (μ':M'→Dɢ→L[ℝ]ℝ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (A':ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ' μ')
    (b:PartialDiffeomorph Iₘ Iₘ' M M' ∞)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ'.action g (b q))
    (hbμ:∀q∈b.source,μ' (b q)=μ q)
    (i:I) (hCenter:let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ (A.nativeChart (1,0)) ξ=μ' (A'.nativeChart (1,0)) ξ) :
    let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
    ∀x∈δ.source,
      (∀a:Circle,actualStockSingleRotate i a x∈δ.source ∧
        δ (actualStockSingleRotate i a x)=actualStockSingleRotate i a (δ x)) ∧
      ‖(δ x).2.2 i‖=‖x.2.2 i‖ := by
  let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
  let γ (a:Circle) : G := integerTorusHom (fun n i↦B (Sum.inl i) n) (actualStockSinglePhase i a)
  let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
  let c := μ (A.nativeChart (1,0)) ξ
  change ∀x∈δ.source,
    (∀a:Circle,actualStockSingleRotate i a x∈δ.source ∧
      δ (actualStockSingleRotate i a x)=actualStockSingleRotate i a (δ x)) ∧
    ‖(δ x).2.2 i‖=‖x.2.2 i‖
  intro x hx
  constructor
  · intro a
    exact actualNativeMarkedTransition_intertwines A.nativeChart b A'.nativeChart
      (actualStockSingleRotate i) (actualStockSingleRotate i)
      (fun g↦ψ.action (γ g)) (fun g↦ψ'.action (γ g))
      (actualStockAffineChart_selectedCircle ψ μ B R H χ hMark A i)
      (actualStockAffineChart_selectedCircle ψ' μ' B R H χ hMark A' i)
      (fun g↦hb (γ g)) a x hx
  · apply actualNativeMarkedTransition_radius A.nativeChart b A'.nativeChart
      (fun u:X↦u.2.2 i) (fun u:X↦u.2.2 i) (fun q↦μ q ξ) (fun q↦μ' q ξ) c 1 one_ne_zero _ _ _ x hx
    · intro u hu
      simpa only [one_mul] using actualStockAffineChart_selectedMoment ψ μ B R H χ A i u hu
    · intro u hu
      rw [show c=μ' (A'.nativeChart (1,0)) ξ from hCenter]
      simpa only [one_mul] using actualStockAffineChart_selectedMoment ψ' μ' B R H χ A' i u hu
    · intro q hq
      exact congrArg (fun v:Dɢ→L[ℝ]ℝ↦v ξ) (hbμ q hq)

#print axioms actualStockAffineChart_selectedCircle
#print axioms actualStockAffineChart_selectedMoment
#print axioms actualStockAffineOverlap_selectedAxis_laws
end CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
