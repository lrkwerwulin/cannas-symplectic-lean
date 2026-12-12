import CannasHarness.Chapter28ActualClosedCornerAffineGeneratingDefect

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualClosedConvexRadialPotential
open CannasHarness.Chapter28ActualGaugeCornerExteriorClosure
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
open CannasHarness.Chapter28ActualClosedCornerAffineGeneratingDefect

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "Dɢ" => CircleProductModel N
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "Rᵖ" => (N→ℝ)
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Y" => ActualMixedMomentCoordinates J

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- A native period-one vector in the original torus determines
the physical covector on the ordinary moment-value space. -/
def actualOriginalPhysicalAngleCovector : Rᵖ→L[ℝ](V→L[ℝ]ℝ) :=
  (ContinuousLinearMap.apply ℝ ℝ).comp (actualStockPeriodExponentialJet (K:=N))

/-- Literal original generating potential viewed in the physical
moment value, not in either individual marked coordinate domain. -/
def actualOriginalPhysicalGeneratingPotential
    (S:Finset I) (R:Basis (I⊕J) ℝ Rᵖ) (c ν:V) (ℓ:Y S→Uᵃ) : V→ℝ :=
  actualStockCornerGeneratingPotential S R (actualStockMixedMomentEncode S R c ν) ℓ∘
    actualStockMixedMomentEncode S R c

/-- The native originally checked within derivative transports
through the actual signed affine encoder to the calibrated
physical moment covector, even on a collapsed face. -/
theorem actualOriginalPhysicalGeneratingPotential_hasFDerivWithinAt
    (S:Finset I) (R:Basis (I⊕J) ℝ Rᵖ) (c ν:V) (ℓ:Y S→Uᵃ) (K:Set (Y S)) (D:Set V)
    (hMap:MapsTo (actualStockMixedMomentEncode S R c) D K)
    (hDer:∀u∈K,HasFDerivWithinAt
      (actualStockCornerGeneratingPotential S R (actualStockMixedMomentEncode S R c ν) ℓ)
      (actualRadialOneFormCovector (actualStockGaugeAngleForm S R ℓ u)) K u)
    (v:V) (hv:v∈D) :
    HasFDerivWithinAt (actualOriginalPhysicalGeneratingPotential S R c ν ℓ)
      (actualOriginalPhysicalAngleCovector (actualStockMarkedAngleVector R (ℓ (actualStockMixedMomentEncode S R c v)))) D v := by
  let enc := actualStockMixedMomentEncode S R c
  have h := (hDer (enc v) (hMap hv)).comp v (actualStockMixedMomentEncode_hasFDerivAt S R c v).hasFDerivWithinAt hMap
  have he :
      (actualRadialOneFormCovector (actualStockGaugeAngleForm S R ℓ (enc v))).comp
        (actualStockMixedMomentEncodeLinear S R)=
      actualOriginalPhysicalAngleCovector (actualStockMarkedAngleVector R (ℓ (enc v))) := by
    rw [actualRadialOneFormCovector_stockAngle]
    apply ContinuousLinearMap.ext
    intro δ
    rw [ContinuousLinearMap.comp_apply,actualStockGaugeAngleOneFormOperator_apply,
      actualStockMixedMomentReadLinear_leftInverse]
    rfl
  rw [he] at h
  exact h

omit [Fintype I] [Fintype J] [DecidableEq I] in
/-- The genuine scalar difference has physical affine derivative
when the marked angles differ by a fixed original period vector.
Both derivatives are true within derivatives on the same domain. -/
theorem actualOriginalPhysicalGeneratingPotential_affine_transport
    (D:Set V) (hD:Convex ℝ D) (hUn:UniqueDiffOn ℝ D) (q:V) (hq:q∈D)
    (f f':V→ℝ) (a a':V→Rᵖ) (κ:Rᵖ)
    (hA:EqOn (fun x↦a x-a' x) (fun _↦κ) D)
    (hF:∀x∈D,HasFDerivWithinAt f (actualOriginalPhysicalAngleCovector (a x)) D x)
    (hF':∀x∈D,HasFDerivWithinAt f' (actualOriginalPhysicalAngleCovector (a' x)) D x) :
    let d := fun x↦f x-f' x
    let L := actualOriginalPhysicalAngleCovector κ
    (∀x∈D,HasFDerivWithinAt d L D x) ∧ EqOn (fderivWithin ℝ d D) (fun _↦L) D ∧
      EqOn d (fun x↦d q+(x-q) (actualStockPeriodExponentialJet κ)) D := by
  intro d L
  have hDer (x:V) (hx:x∈D) : HasFDerivWithinAt d L D x := by
    have h := (hF x hx).sub (hF' x hx)
    rw [← _root_.map_sub,show a x-a' x=κ from hA hx] at h
    exact h
  have hE (x:V) (hx:x∈D) : fderivWithin ℝ d D x=L := (hDer x hx).fderivWithin (hUn x hx)
  let B := fun x:V↦d q+L (x-q)
  have hB (x:V) : HasFDerivAt B L x := by
    have h := (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const q)).const_add (d q)
    change HasFDerivAt (fun u:V↦d q+L (u-q)) L x
    simpa only [ContinuousLinearMap.comp_id,Function.comp_apply,id_eq] using h
  have hEq : EqOn d B D := hD.eqOn_of_fderivWithin_eq
    (fun x hx↦(hDer x hx).differentiableWithinAt)
    (fun x _↦(hB x).differentiableAt.differentiableWithinAt) hUn
    (fun x hx↦(hE x hx).trans ((hB x).hasFDerivWithinAt.fderivWithin (hUn x hx)).symm)
    hq (by simp [B])
  exact ⟨hDer,fun _ h↦hE _ h,hEq⟩

#print axioms actualOriginalPhysicalGeneratingPotential_hasFDerivWithinAt
#print axioms actualOriginalPhysicalGeneratingPotential_affine_transport
end CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
