import CannasHarness.Chapter28ActualGeneratingPotentialCommonCorner

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric Module
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualClosedCornerAffineGeneratingDefect
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualClosedConvexRadialPotential
open CannasHarness.Chapter28ActualGaugeCornerExteriorClosure
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "Vᵃ" => (N→ℝ)
local notation "Y" => ActualMixedMomentCoordinates J
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Cov" => (actualStockGaugeAngleOneFormOperator)
local notation "pot" => actualStockCornerGeneratingPotential

/-- The alternating expression in the certified potential
derivative is precisely the earlier signed physical covector. -/
theorem actualRadialOneFormCovector_stockAngle
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (ℓ:Y S→Uᵃ) (u:Y S) :
    actualRadialOneFormCovector (actualStockGaugeAngleForm S R ℓ u)=Cov S R (ℓ u) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [actualRadialOneFormCovector_apply,actualStockGaugeAngleForm,
    Function.comp_apply,actualStockGaugeAngleFormOperator_apply,
    actualStockGaugeAngleOneFormOperator_apply,Matrix.cons_val_zero]

/-- Rebase a literal potential by subtracting its true value and
its true within differential at the common reference point. -/
def actualStockRecenteredGeneratingPotential
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (p q:Y S) (D:Set (Y S)) (ℓ:Y S→Uᵃ) (u:Y S) : ℝ :=
  pot S R p ℓ u-pot S R p ℓ q-fderivWithin ℝ (pot S R p ℓ) D q (u-q)

/-- The three genuine radial scalars may have different centers.
Their actual defect has the constant physical differential of
the constant angle defect, with its true affine value. Subtracting
the value and this differential at one shared reference recovers
an exact additive law for the rebased original scalars. -/
theorem actualStockCornerGeneratingPotential_affineDefect
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (p₀₁ p₁₂ p₀₂ q:Y S)
    (D:Set (Y S)) (hD:Convex ℝ D) (hUn:UniqueDiffOn ℝ D) (hq:q∈D)
    (a b w:Y S→Uᵃ) (κ:Uᵃ)
    (hConst:EqOn (fun u↦w u-(b u+a u)) (fun _↦κ) D)
    (h₀₁:∀u∈D,HasFDerivWithinAt (pot S R p₀₁ a)
      (actualRadialOneFormCovector (actualStockGaugeAngleForm S R a u)) D u)
    (h₁₂:∀u∈D,HasFDerivWithinAt (pot S R p₁₂ b)
      (actualRadialOneFormCovector (actualStockGaugeAngleForm S R b u)) D u)
    (h₀₂:∀u∈D,HasFDerivWithinAt (pot S R p₀₂ w)
      (actualRadialOneFormCovector (actualStockGaugeAngleForm S R w u)) D u) :
    let F := fun u↦pot S R p₀₂ w u-(pot S R p₁₂ b u+pot S R p₀₁ a u)
    let L := Cov S R κ
    (∀u∈D,HasFDerivWithinAt F L D u) ∧
    EqOn (fderivWithin ℝ F D) (fun _↦L) D ∧
    EqOn F (fun u↦F q+L (u-q)) D ∧
    EqOn (actualStockRecenteredGeneratingPotential S R p₀₂ q D w)
      (fun u↦actualStockRecenteredGeneratingPotential S R p₁₂ q D b u+
        actualStockRecenteredGeneratingPotential S R p₀₁ q D a u) D := by
  intro F L
  have hF (u:Y S) (hu:u∈D) : HasFDerivWithinAt F L D u := by
    have h := (h₀₂ u hu).sub ((h₁₂ u hu).add (h₀₁ u hu))
    rw [actualRadialOneFormCovector_stockAngle,actualRadialOneFormCovector_stockAngle,
      actualRadialOneFormCovector_stockAngle,←_root_.map_add,←_root_.map_sub,
      show w u-(b u+a u)=κ from hConst hu] at h
    exact h
  have hd (u:Y S) (hu:u∈D) : fderivWithin ℝ F D u=L :=
    (hF u hu).fderivWithin (hUn u hu)
  let Aff := fun u:Y S↦F q+L (u-q)
  have hAff (u:Y S) : HasFDerivAt Aff L u := by
    have h := (L.hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const q)).const_add (F q)
    change HasFDerivAt (fun x:Y S↦F q+L (x-q)) L u
    simpa only [ContinuousLinearMap.comp_id,Function.comp_apply,id_eq] using h
  have hEq : EqOn F Aff D := hD.eqOn_of_fderivWithin_eq
    (fun u hu↦(hF u hu).differentiableWithinAt)
    (fun u _↦(hAff u).differentiableAt.differentiableWithinAt) hUn
    (fun u hu↦(hd u hu).trans (((hAff u).hasFDerivWithinAt).fderivWithin (hUn u hu)).symm) hq
    (by simp [Aff])
  refine ⟨hF,fun _ hu↦hd _ hu,hEq,?_⟩
  intro u hu
  have hEq' : F u=F q+L (u-q) := hEq hu
  have hFq := ((h₀₂ q hq).sub ((h₁₂ q hq).add (h₀₁ q hq))).fderivWithin (hUn q hq)
  have hDq :
      fderivWithin ℝ (pot S R p₀₂ w) D q-
        (fderivWithin ℝ (pot S R p₁₂ b) D q+fderivWithin ℝ (pot S R p₀₁ a) D q)=L := by
    rw [(h₀₂ q hq).fderivWithin (hUn q hq),(h₁₂ q hq).fderivWithin (hUn q hq),
      (h₀₁ q hq).fderivWithin (hUn q hq),←hFq]
    exact hd q hq
  have he := congrArg (fun T:Y S→L[ℝ]ℝ↦T (u-q)) hDq
  simp only [_root_.add_apply,_root_.sub_apply] at he
  unfold actualStockRecenteredGeneratingPotential
  change pot S R p₀₂ w u-pot S R p₀₂ w q-fderivWithin ℝ (pot S R p₀₂ w) D q (u-q)=
    pot S R p₁₂ b u-pot S R p₁₂ b q-fderivWithin ℝ (pot S R p₁₂ b) D q (u-q)+
      (pot S R p₀₁ a u-pot S R p₀₁ a q-fderivWithin ℝ (pot S R p₀₁ a) D q (u-q))
  dsimp [F] at hEq'
  linarith only [hEq',he]

#print axioms actualRadialOneFormCovector_stockAngle
#print axioms actualStockCornerGeneratingPotential_affineDefect
end CannasHarness.Chapter28ActualClosedCornerAffineGeneratingDefect
