import CannasHarness.HW20ActualUnitaryOrbitJet

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function
open scoped Matrix Matrix.Norms.Elementwise Manifold

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Both derivatives are literal stock mfderiv on the original carriers.
The actual orbital direction is injective and exactly vertical for AᴴA. -/
theorem raw_HW20_actual_orbit_jet_projector_kernel
    (A : {B : Matrix ι κ ℂ // B * Bᴴ = (1 : Matrix ι ι ℂ)}) :
    letI := actualUnitaryGramChartedSpace ι
    letI := actualRowLevelChartedSpace ι κ
    let L := mfderiv 𝓘(ℝ,ActualRowFixedModel ι ι) 𝓘(ℝ,ActualRowFixedModel ι κ)
      (fun u : Matrix.unitaryGroup ι ℂ ↦ actualUnitaryRowMultiply u A)
      (1 : Matrix.unitaryGroup ι ℂ)
    Injective L ∧
      (mfderiv 𝓘(ℝ,ActualRowFixedModel ι κ) 𝓘(ℝ,Matrix κ κ ℂ)
        (fun B : {C : Matrix ι κ ℂ // C * Cᴴ = (1 : Matrix ι ι ℂ)} ↦ B.valᴴ * B.val) A).ker =
        L.range := by
  exact ⟨actualUnitaryOrbitDerivative_injective A,actualRowProjectorDifferential_ker A⟩

#print axioms raw_HW20_actual_orbit_jet_projector_kernel
