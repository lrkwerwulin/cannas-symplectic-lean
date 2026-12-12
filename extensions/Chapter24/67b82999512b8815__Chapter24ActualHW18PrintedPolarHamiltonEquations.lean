import CannasHarness.Chapter24ActualHW18PolarPhaseJacobian

/-! The actual polar chart is canonical and carries the genuine
Hamiltonian vector field. In this file the ordering is
(theta,(phi,eta)),xi, but the signed cotangent expression is the printed
one: dphi wedge deta + dtheta wedge dxi. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle ContinuousLinearMap
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
namespace CannasHarness.Smooth.Ch24HW18

local instance actualPolarEquationsFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

theorem actualPrintedPolarPhase_canonical (p : PendulumPrintedPhaseCoordinates)
    (v w : PendulumVaryingModel) :
    Form.eval₂ nativeSphericalPendulumCanonical (actualPrintedPolarPhase p)
      (mfderiv JF IP actualPrintedPolarPhase p v) (mfderiv JF IP actualPrintedPolarPhase p w) =
      v.1.1*w.2-w.1.1*v.2 + (v.1.2.1*w.1.2.2-w.1.2.1*v.1.2.2) := by
  let r := printedPhaseToVarying p
  let x := includePrintedPhaseCoordinates p
  let D := printedPolarHeightJacobian x
  have h := varyingMomentumAngle_pullback_canonical 1 r (D v) (D w)
  rw [actualPrintedPolarPhase_mfderiv]
  change Form.eval₂ nativeSphericalPendulumCanonical (varyingMomentumAngle 1 r)
    (mfderiv JF IP (varyingMomentumAngle 1) r (D v)) (mfderiv JF IP (varyingMomentumAngle 1) r (D w)) = _
  rw [h]
  unfold D
  rw [printedPolarHeightJacobian_eval,printedPolarHeightJacobian_eval]
  dsimp only [x,includePrintedPhaseCoordinates]
  field_simp [(pendulumInclination_sin_pos p.1.2.1).ne']
  ring

def printedPolarHamiltonianVector (p : PendulumPrintedPhaseCoordinates) : PendulumVaryingModel :=
  let s := Real.sin p.1.2.1.val
  let z := Real.cos p.1.2.1.val
  ((p.2/s^2,(p.1.2.2,s+p.2^2*z/s^3)),0)

theorem printedPolarJacobian_transports_HamiltonianVector (p : PendulumPrintedPhaseCoordinates) :
    printedPolarHeightJacobian (includePrintedPhaseCoordinates p) (printedPolarHamiltonianVector p) =
      sphericalVaryingHamiltonianVector (includeVaryingCoordinates (printedPhaseToVarying p)) := by
  let s := Real.sin p.1.2.1.val
  let z := Real.cos p.1.2.1.val
  let η := p.1.2.2
  let ξ := p.2
  have hs : s ≠ 0 := (pendulumInclination_sin_pos p.1.2.1).ne'
  have hr : 1-z^2 = s^2 := pendulumInclination_radicand p.1.2.1
  rw [printedPolarHeightJacobian_eval]
  change ((ξ/s^2,(-s*η,η*z/s^2*η-(s+ξ^2*z/s^3)/s)),(0 : ℝ)) =
    ((ξ/(1-z^2),((1-z^2)*(-η/s),z*(-η/s)^2-(1+ξ^2*z/(1-z^2)^2))),0)
  rw [hr]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · field_simp [hs]
      · field_simp [hs]
  · rfl

theorem actualPrintedPolarPhase_HamiltonianVector (p : PendulumPrintedPhaseCoordinates) (w : PendulumVaryingModel) :
    IsActualSphericalPendulumHamiltonianVector (actualPrintedPolarPhase p)
      (mfderiv JF IP actualPrintedPolarPhase p w) ↔ w = printedPolarHamiltonianVector p := by
  let r := printedPhaseToVarying p
  let L := mfderiv JF IP (varyingMomentumAngle 1) r
  let D := printedPolarHeightJacobian (includePrintedPhaseCoordinates p)
  let V := printedPolarHamiltonianVector p
  have ht : D V = sphericalVaryingHamiltonianVector (includeVaryingCoordinates r) :=
    printedPolarJacobian_transports_HamiltonianVector p
  have hV : IsActualSphericalPendulumHamiltonianVector (actualPrintedPolarPhase p)
      (mfderiv JF IP actualPrintedPolarPhase p V) := by
    rw [actualPrintedPolarPhase_mfderiv]
    change IsActualSphericalPendulumHamiltonianVector (varyingMomentumAngle 1 r) (L (D V))
    rw [ht]
    exact varyingMomentumAngle_hamiltonianVector 1 r
  constructor
  · intro h
    apply (actualPrintedPolarPhase_mfderiv_bijective p).1
    rw [actualPrintedPolarPhase_mfderiv]
    change L (D w) = L (D V)
    rw [ht]
    rw [actualPrintedPolarPhase_mfderiv] at h
    exact varyingMomentumAngle_hamiltonianVector_unique 1 r (L (D w)) h
  · rintro rfl
    exact hV

theorem actualPrintedPolarPhase_energy_and_Legendre (p : PendulumPrintedPhaseCoordinates) :
    let φ := p.1.2.1
    let g := Circle.exp p.1.1
    let η := p.1.2.2
    let ξ := p.2
    let v : ℝ × ℝ := (η,ξ/(Real.sin φ.val)^2)
    actualSphericalPendulumEnergy (actualPrintedPolarPhase p) = sphericalPrintedHamiltonian φ.val η ξ ∧
      actualPolarMechanicalLegendre φ g v = actualPrintedPolarPhase p ∧
      actualSphericalPendulumEnergy (actualPrintedPolarPhase p) =
        (actualPrintedPolarPhase p).snd (actualPolarVelocity φ g v)-actualPolarMechanicalLagrangian φ g v := by
  dsimp only
  rw [actualPrintedPolarPhase_is_actual]
  exact ⟨actualPolarPhase_printed_energy _ _ _ _,actualPolarMechanicalLegendre_energy_identity _ _ _ _⟩

#print axioms actualPrintedPolarPhase_canonical
#print axioms printedPolarJacobian_transports_HamiltonianVector
#print axioms actualPrintedPolarPhase_HamiltonianVector
#print axioms actualPrintedPolarPhase_energy_and_Legendre
end CannasHarness.Smooth.Ch24HW18
