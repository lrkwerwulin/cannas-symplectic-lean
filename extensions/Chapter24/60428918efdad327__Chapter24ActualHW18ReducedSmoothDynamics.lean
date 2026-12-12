import CannasHarness.Chapter24ActualHW18ReducedHamiltonEquations

/-! The Hamiltonian and actual signed reduced Hamiltonian coefficient
map are smooth on the genuine quotient; denominators never vanish
because its chart is the open height strip. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance ch24SmoothReducedDynamicsFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JZ" => 𝓘(ℝ,PendulumReducedModel)

local instance ch24SmoothReducedRealMul : ContMDiffMul JR ∞ ℝ := by
  constructor
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  exact ((contDiff_fst.mul contDiff_snd) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => q.1*q.2)).contMDiff

private theorem actualReducedHeight_smooth {j : ℝ} (hj : j ≠ 0) :
    letI := actualPendulumOrbitCharts hj
    ContMDiff JZ JR ∞ (fun p => (actualPendulumReducedChart hj p).1) := by
  letI := actualPendulumOrbitCharts hj
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.comp (actualPendulumReducedChart_smooth hj)

private theorem actualReducedMomentum_smooth {j : ℝ} (hj : j ≠ 0) :
    letI := actualPendulumOrbitCharts hj
    ContMDiff JZ JR ∞ (fun p => (actualPendulumReducedChart hj p).2) := by
  letI := actualPendulumOrbitCharts hj
  exact (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff.comp (actualPendulumReducedChart_smooth hj)

private theorem actualReducedHeight_radicand_ne_zero {j : ℝ} (hj : j ≠ 0) (p : ActualPendulumOrbit j) :
    1-(actualPendulumReducedChart hj p).1^2 ≠ 0 :=
  (axialRadicand_positive (actualPendulumReducedHeightMomentum hj p).1).ne'

theorem actualPendulumReducedHamiltonian_smooth {j : ℝ} (hj : j ≠ 0) :
    letI := actualPendulumOrbitCharts hj
    ContMDiff JZ JR ∞ (actualPendulumReducedHamiltonian hj) := by
  letI := actualPendulumOrbitCharts hj
  let z : ActualPendulumOrbit j → ℝ := fun p => (actualPendulumReducedChart hj p).1
  let k : ActualPendulumOrbit j → ℝ := fun p => (actualPendulumReducedChart hj p).2
  let r : ActualPendulumOrbit j → ℝ := fun p => 1-z p^2
  have hz : ContMDiff JZ JR ∞ z := actualReducedHeight_smooth hj
  have hk : ContMDiff JZ JR ∞ k := actualReducedMomentum_smooth hj
  have h1 : ContMDiff JZ JR ∞ (fun _ : ActualPendulumOrbit j => (1 : ℝ)) := contMDiff_const
  have hj2 : ContMDiff JZ JR ∞ (fun _ : ActualPendulumOrbit j => j^2) := contMDiff_const
  have h2 : ContMDiff JZ JR ∞ (fun _ : ActualPendulumOrbit j => (2 : ℝ)) := contMDiff_const
  have hr : ContMDiff JZ JR ∞ r := h1.sub (hz.pow 2)
  have hE := (((hr.mul (hk.pow 2)).add (hj2.div₀ hr (actualReducedHeight_radicand_ne_zero hj))).div₀
    h2 (fun _ => two_ne_zero)).add hz
  exact hE

theorem actualPendulumReducedHamiltonianVector_coefficient_smooth {j : ℝ} (hj : j ≠ 0) :
    letI := actualPendulumOrbitCharts hj
    ContMDiff JZ JZ ∞ (actualPendulumReducedHamiltonianVector hj) := by
  letI := actualPendulumOrbitCharts hj
  let z : ActualPendulumOrbit j → ℝ := fun p => (actualPendulumReducedChart hj p).1
  let k : ActualPendulumOrbit j → ℝ := fun p => (actualPendulumReducedChart hj p).2
  let r : ActualPendulumOrbit j → ℝ := fun p => 1-z p^2
  have hz : ContMDiff JZ JR ∞ z := actualReducedHeight_smooth hj
  have hk : ContMDiff JZ JR ∞ k := actualReducedMomentum_smooth hj
  have h1 : ContMDiff JZ JR ∞ (fun _ : ActualPendulumOrbit j => (1 : ℝ)) := contMDiff_const
  have hj2 : ContMDiff JZ JR ∞ (fun _ : ActualPendulumOrbit j => j^2) := contMDiff_const
  have hr : ContMDiff JZ JR ∞ r := h1.sub (hz.pow 2)
  have hV := (hz.mul (hk.pow 2)).sub (h1.add ((hj2.mul hz).div₀ (hr.pow 2)
    (fun p => pow_ne_zero _ (actualReducedHeight_radicand_ne_zero hj p))))
  have hs := (hr.mul hk).prodMk hV
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hs
  exact hs

#print axioms actualPendulumReducedHamiltonian_smooth
#print axioms actualPendulumReducedHamiltonianVector_coefficient_smooth
end CannasHarness.Smooth.Ch24HW18
