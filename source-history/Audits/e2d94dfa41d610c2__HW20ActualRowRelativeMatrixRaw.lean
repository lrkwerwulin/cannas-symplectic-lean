import CannasHarness.HW20ActualRowRelativeMatrix
import CannasHarness.HW20ActualUnitaryPointwiseInitial

/-! Literal standalone audit of the ambient relative product first jet
and genuine open-domain corestriction to the exact unitary Gram atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowRelativeMatrixRaw

open CannasHarness.Smooth.HW20ActualRowRelativeMatrix
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualUnitaryPointwiseInitial

theorem literal_relative_first_jet {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B C H K : Matrix ι κ ℂ) :
    fderiv ℝ (fun p : Matrix ι κ ℂ × Matrix ι κ ℂ ↦ p.1*p.2ᴴ) (B,C) (H,K) =
      H*Cᴴ+B*Kᴴ :=
  actualRowRelativeMatrix_fderiv_apply B C H K

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "Umodel" => ActualRowFixedModel ι ι
local instance unitaryCharted : ChartedSpace Umodel G := actualUnitaryGramChartedSpace ι

theorem literal_unitary_open_corestriction
    (f : Matrix ι ι ℂ → G) (O : Set (Matrix ι ι ℂ)) (hO : IsOpen O)
    (h : ContDiffOn ℝ ∞ (fun A ↦ (f A).val) O) :
    ContMDiffOn 𝓘(ℝ,Matrix ι ι ℂ) 𝓘(ℝ,Umodel) ∞ f O :=
  actualUnitary_contMDiffOn_of_ambient _ f O hO h.contMDiffOn

#print axioms literal_relative_first_jet
#print axioms literal_unitary_open_corestriction
end CannasHarness.Smooth.HW20ActualRowRelativeMatrixRaw
