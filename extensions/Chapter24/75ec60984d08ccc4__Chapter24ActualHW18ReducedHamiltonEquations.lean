import CannasHarness.Chapter24ActualHW18NativeReducedSymplectic
import CannasHarness.Chapter24ActualHW18HeightEnergyCurves
import CannasHarness.Chapter24ActualHW18ReducedRoundHamiltonian

/-! The literal nonzero reduced pendulum Hamilton equations in actual
canonical height-momentum coordinates (Cannas uses i_X ω = dH). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance ch24ReducedHamiltonianFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JZ" => 𝓘(ℝ,PendulumReducedModel)

def actualPendulumReducedHamiltonian {j : ℝ} (hj : j ≠ 0) (p : ActualPendulumOrbit j) : ℝ :=
  sphericalReducedHeightEnergy j (actualPendulumReducedChart hj p).1 (actualPendulumReducedChart hj p).2

theorem actualPendulumReducedHamiltonian_is_original {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) :
    actualPendulumReducedHamiltonian hj (pendulumOrbitProjection p) =
      actualSphericalPendulumEnergy p.val :=
  (actualSphericalPendulumEnergy_descends_height_momentum hj p).symm

def pendulumReducedHorizontal (q : PendulumReducedModel) : ℝ :=
  (1-q.1^2)*q.2

def pendulumReducedVertical (j : ℝ) (q : PendulumReducedModel) : ℝ :=
  q.1*q.2^2-sphericalHeightPotentialSlope j q.1

def pendulumReducedDifferential (j : ℝ) (q : PendulumReducedModel) : PendulumReducedModel →L[ℝ] ℝ :=
  (-pendulumReducedVertical j q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    pendulumReducedHorizontal q • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem reducedHamiltonianAmbient_hasFDerivAt (j : ℝ) (q : pendulumReducedOpen) :
    HasFDerivAt (fun x : PendulumReducedModel => sphericalReducedHeightEnergy j x.1 x.2)
      (pendulumReducedDifferential j q.val) q.val := by
  let x := q.val
  let z : AxialHeightDomain := ⟨x.1,q.property⟩
  have hZ : HasFDerivAt (Prod.fst : PendulumReducedModel → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have hK : HasFDerivAt (Prod.snd : PendulumReducedModel → ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  have hA := (hasFDerivAt_const (1 : ℝ) x).sub (hZ.pow 2)
  have hKin := (hA.mul (hK.pow 2)).const_mul (1/2 : ℝ)
  have hV := (sphericalEffectiveHeightPotential_derivative j z).hasFDerivAt.comp x hZ
  have h := hV.add hKin
  have he : (fun y : PendulumReducedModel =>
      sphericalEffectiveHeightPotential j y.1 + (1/2:ℝ)*((1-y.1^2)*y.2^2)) =
      (fun y : PendulumReducedModel => sphericalReducedHeightEnergy j y.1 y.2) := by
    funext y
    rw [sphericalReducedHeightEnergy_split]
    ring
  change HasFDerivAt (fun y : PendulumReducedModel =>
    sphericalEffectiveHeightPotential j y.1 + (1/2:ℝ)*((1-y.1^2)*y.2^2)) _ x at h
  rw [he] at h
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [pendulumReducedDifferential,pendulumReducedVertical,pendulumReducedHorizontal,z,x,
    smul_eq_mul,nsmul_eq_mul]
  ring

theorem actualPendulumReducedHamiltonian_mfderiv {j : ℝ} (hj : j ≠ 0) (p : ActualPendulumOrbit j) :
    letI := actualPendulumOrbitCharts hj
    mfderiv JZ JR (actualPendulumReducedHamiltonian hj) p =
      pendulumReducedDifferential j (actualPendulumReducedChart hj p) := by
  letI := actualPendulumOrbitCharts hj
  letI := actualPendulumOrbitIsManifold hj
  let q := actualPendulumReducedOpen hj p
  have hA := (reducedHamiltonianAmbient_hasFDerivAt j q).hasMFDerivAt
  have hC : MDifferentiableAt JZ JZ (actualPendulumReducedChart hj) p :=
    (actualPendulumReducedChart_smooth hj).contMDiffAt.mdifferentiableAt (by simp)
  let A : PendulumReducedModel → ℝ := fun x => sphericalReducedHeightEnergy j x.1 x.2
  let C := actualPendulumReducedChart hj
  let D : PendulumReducedModel →L[ℝ] ℝ := mfderiv JZ JR A (C p)
  let E : PendulumReducedModel →L[ℝ] PendulumReducedModel := mfderiv JZ JZ C p
  have hD : D = pendulumReducedDifferential j (C p) := hA.mfderiv
  have hE : E = ContinuousLinearMap.id ℝ PendulumReducedModel := actualPendulumReducedChart_mfderiv hj p
  calc
    _ = D.comp E := mfderiv_comp p hA.mdifferentiableAt hC
    _ = _ := by rw [hD,hE,ContinuousLinearMap.comp_id]

def actualPendulumReducedHamiltonianVector {j : ℝ} (hj : j ≠ 0) (p : ActualPendulumOrbit j) :
    PendulumReducedModel :=
  (pendulumReducedHorizontal (actualPendulumReducedChart hj p),
    pendulumReducedVertical j (actualPendulumReducedChart hj p))

theorem actualPendulumReducedHamiltonianVector_components {j : ℝ} (hj : j ≠ 0) (p : ActualPendulumOrbit j) :
    let z := (actualPendulumReducedChart hj p).1
    let k := (actualPendulumReducedChart hj p).2
    actualPendulumReducedHamiltonianVector hj p = ((1-z^2)*k,z*k^2-1-j^2*z/(1-z^2)^2) := by
  dsimp only [actualPendulumReducedHamiltonianVector,pendulumReducedHorizontal,
    pendulumReducedVertical,sphericalHeightPotentialSlope]
  congr 1
  ring

theorem actualPendulumReducedHamiltonianVector_unique {j : ℝ} (hj : j ≠ 0) (p : ActualPendulumOrbit j) :
    letI := actualPendulumOrbitCharts hj
    ∃! X : TangentSpace JZ p, ∀ v : TangentSpace JZ p,
      Form.eval₂ (actualPendulumReducedForm hj) p X v =
        mfderiv JZ JR (actualPendulumReducedHamiltonian hj) p v := by
  letI := actualPendulumOrbitCharts hj
  let X := actualPendulumReducedHamiltonianVector hj p
  let q := actualPendulumReducedChart hj p
  refine ⟨X,?_,?_⟩
  · intro v
    let w : PendulumReducedModel := v
    let DH : PendulumReducedModel →L[ℝ] ℝ := mfderiv JZ JR (actualPendulumReducedHamiltonian hj) p
    have hD : DH = pendulumReducedDifferential j q := actualPendulumReducedHamiltonian_mfderiv hj p
    change pendulumReducedArea ![X,w] = DH w
    rw [pendulumReducedArea_eval,hD]
    change X.1*w.2 - w.1*X.2 = (-X.2)*w.1 + X.1*w.2
    ring
  · intro Y h
    have hz := h ((0,1) : PendulumReducedModel)
    have hk := h ((1,0) : PendulumReducedModel)
    have h0 := actualPendulumReducedHamiltonian_mfderiv hj p
    change pendulumReducedArea ![Y,(0,1)] =
      mfderiv JZ JR (actualPendulumReducedHamiltonian hj) p (0,1) at hz
    change pendulumReducedArea ![Y,(1,0)] =
      mfderiv JZ JR (actualPendulumReducedHamiltonian hj) p (1,0) at hk
    rw [pendulumReducedArea_eval,h0] at hz hk
    change Y.1*1-0*Y.2 = (-X.2)*0 + X.1*1 at hz
    change Y.1*0-1*Y.2 = (-X.2)*1 + X.1*0 at hk
    exact Prod.ext (by linarith) (by linarith)

#print axioms actualPendulumReducedHamiltonian_is_original
#print axioms reducedHamiltonianAmbient_hasFDerivAt
#print axioms actualPendulumReducedHamiltonianVector_components
#print axioms actualPendulumReducedHamiltonianVector_unique
end CannasHarness.Smooth.Ch24HW18
