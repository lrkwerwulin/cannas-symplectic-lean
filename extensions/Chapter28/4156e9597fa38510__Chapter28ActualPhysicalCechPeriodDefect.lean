import CannasHarness.Chapter28ActualCrossMarkPhysicalAffineRemainder

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace CannasHarness.Chapter28ActualPhysicalCechPeriodDefect
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualPhysicalPeriodAngleDifference
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualCrossMarkPhysicalAffineRemainder

variable {N:Type} [Fintype N]
local notation "V" => (CircleProductModel N→L[ℝ]ℝ)
local notation "Rᵖ" => (N→ℝ)
local notation "G" => (N→Circle)

/-- An exact multiplicative equation of actual original phases,
with their *three retained constants*, has a genuine physical
affine defect for the direct generation potential minus the sum
of the two successive ones. Anchors need not be identified. -/
theorem actualPhysicalCechPeriodDefect_of_phaseCocycle
    (Q:Set V) (hQ:Convex ℝ Q) (hi:(interior Q).Nonempty) (q:V) (hq:q∈Q)
    (a₀ a₁ a₂:V→Rᵖ) (f₀ f₁ f₂:V→ℝ) (C₀ C₁ C₂:G)
    (ha₀:ContinuousOn a₀ Q) (ha₁:ContinuousOn a₁ Q) (ha₂:ContinuousOn a₂ Q)
    (hf₀:∀x∈Q,HasFDerivWithinAt f₀ (actualOriginalPhysicalAngleCovector (a₀ x)) Q x)
    (hf₁:∀x∈Q,HasFDerivWithinAt f₁ (actualOriginalPhysicalAngleCovector (a₁ x)) Q x)
    (hf₂:∀x∈Q,HasFDerivWithinAt f₂ (actualOriginalPhysicalAngleCovector (a₂ x)) Q x)
    (hG:∀x∈Q,C₂*actualStockPeriodExp (a₂ x)=
      (C₁*actualStockPeriodExp (a₁ x))*(C₀*actualStockPeriodExp (a₀ x))) :
    ActualCrossMarkPhysicalAffineDefect a₂ (fun x↦a₁ x+a₀ x) f₂ (fun x↦f₁ x+f₀ x) C₂ (C₁*C₀) Q q := by
  let a := fun x↦a₁ x+a₀ x
  let f := fun x↦f₁ x+f₀ x
  let κ := a₂ q-a q
  let L := actualOriginalPhysicalAngleCovector κ
  have hPhase (x:V) (hx:x∈Q) : C₂*actualStockPeriodExp (a₂ x)=(C₁*C₀)*actualStockPeriodExp (a x) := by
    exact (hG x hx).trans (by simp only [a,actualStockPeriodExp_add,mul_left_comm,mul_comm])
  obtain ⟨hRatio,hAngle⟩ := actualOriginalPhysicalPeriodAngleDifference_constant
    Q hQ.isPreconnected q hq a₂ a ha₂ (ha₁.add ha₀) C₂ (C₁*C₀) hPhase
  have hUn := uniqueDiffOn_convex hQ hi
  have hF (x:V) (hx:x∈Q) : HasFDerivWithinAt f (actualOriginalPhysicalAngleCovector (a x)) Q x := by
    have h := (hf₁ x hx).add (hf₀ x hx)
    exact (show HasFDerivWithinAt f (actualOriginalPhysicalAngleCovector (a x)) Q x from by
      rw [show a x=a₁ x+a₀ x from rfl,_root_.map_add]
      exact h)
  obtain ⟨hDer,hDer',hAff⟩ := actualOriginalPhysicalGeneratingPotential_affine_transport Q hQ hUn q hq
    f₂ f a₂ a κ hAngle hf₂ hF
  have hDiff : EqOn (fun x↦fderivWithin ℝ f₂ Q x-fderivWithin ℝ f Q x) (fun _↦L) Q := by
    intro x hx
    change fderivWithin ℝ f₂ Q x-fderivWithin ℝ f Q x=L
    rw [(hf₂ x hx).fderivWithin (hUn x hx),(hF x hx).fderivWithin (hUn x hx)]
    exact (_root_.map_sub (actualOriginalPhysicalAngleCovector (N:=N)) (a₂ x) (a x)).symm.trans
      (congrArg actualOriginalPhysicalAngleCovector (hAngle hx))
  exact ⟨hRatio,hAngle,hDer,hDer',hDiff,hAff⟩

/-- When genuine normalizations use the *same physical anchor*,
the constants themselves obey the multiplication law and the
real angle, scalar and actual within derivatives add. The phases
are not set to one by hand. -/
theorem actualPhysicalCechPeriodDefect_normalized
    (Q:Set V) (q:V) (a₀ a₁ a₂:V→Rᵖ) (f₀ f₁ f₂:V→ℝ) (C₀ C₁ C₂:G)
    (h:ActualCrossMarkPhysicalAffineDefect a₂ (fun x↦a₁ x+a₀ x) f₂ (fun x↦f₁ x+f₀ x) C₂ (C₁*C₀) Q q)
    (ha₀:a₀ q=0) (ha₁:a₁ q=0) (ha₂:a₂ q=0)
    (hf₀:f₀ q=0) (hf₁:f₁ q=0) (hf₂:f₂ q=0) :
    C₂=C₁*C₀ ∧ EqOn a₂ (fun x↦a₁ x+a₀ x) Q ∧ EqOn f₂ (fun x↦f₁ x+f₀ x) Q ∧
      EqOn (fderivWithin ℝ f₂ Q) (fderivWithin ℝ (fun x↦f₁ x+f₀ x) Q) Q := by
  obtain ⟨hR,hA,_,_,hD,hF⟩ := h
  have hκ : a₂ q-(a₁ q+a₀ q)=0 := by rw [ha₀,ha₁,ha₂,add_zero,sub_zero]
  have hPhase : actualStockPeriodExp (a₂ q-(a₁ q+a₀ q))=(C₁*C₀)/C₂ := hR
  rw [hκ,actualStockPeriodExp_zero] at hPhase
  refine ⟨(div_eq_one.mp hPhase.symm).symm,?_,?_,?_⟩
  · intro x hx
    exact sub_eq_zero.mp ((hA hx).trans hκ)
  · intro x hx
    apply sub_eq_zero.mp
    have hEx := hF hx
    change f₂ x-(f₁ x+f₀ x)=
      (f₂ q-(f₁ q+f₀ q))+(x-q) (actualStockPeriodExponentialJet (a₂ q-(a₁ q+a₀ q))) at hEx
    simpa only [hf₀,hf₁,hf₂,hκ,add_zero,sub_zero,map_zero,zero_add] using hEx
  · intro x hx
    apply sub_eq_zero.mp
    have hEx := hD hx
    change fderivWithin ℝ f₂ Q x-fderivWithin ℝ (fun y↦f₁ y+f₀ y) Q x=
      actualOriginalPhysicalAngleCovector (a₂ q-(a₁ q+a₀ q)) at hEx
    simpa only [hκ,map_zero] using hEx

#print axioms actualPhysicalCechPeriodDefect_of_phaseCocycle
#print axioms actualPhysicalCechPeriodDefect_normalized
end CannasHarness.Chapter28ActualPhysicalCechPeriodDefect
