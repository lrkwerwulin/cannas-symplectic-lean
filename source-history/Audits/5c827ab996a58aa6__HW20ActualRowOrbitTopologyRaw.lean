import CannasHarness.HW20ActualRowOrbitTopology

/-! Independently check exactly which native HW20(1) topological
conclusions are unconditional and which require the historical row
compactness premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function Set Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace CannasHarness.Smooth.HW20ActualRowOrbitTopologyRaw

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowOrbitTopology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ

theorem literal_actual_row_orbit_topology :
    T2Space Q ∧ SecondCountableTopology Q ∧ IsOpenMap (actualRowOrbitProject : Z → Q) ∧
      ∃ p : Q → Matrix κ κ ℂ, Continuous p ∧ Injective p ∧
        ∀ A : {A : Matrix ι κ ℂ // A * Aᴴ = (1 : Matrix ι ι ℂ)},
          p (actualRowOrbitProject A) = A.valᴴ * A.val :=
  ⟨actualRowOrbit_t2Space,actualRowOrbit_secondCountable,actualRowOrbitProject_isOpenMap,
    actualRowOrbitProjector,actualRowOrbitProjector_continuous,
    actualRowOrbitProjector_injective,actualRowOrbitProjector_apply⟩

theorem literal_compactness_transfer
    (hRows : CompactSpace {A : Matrix ι κ ℂ // A * Aᴴ = (1 : Matrix ι ι ℂ)}) :
    CompactSpace Q ∧ IsClosedEmbedding (actualRowOrbitProjector : Q → Matrix κ κ ℂ) :=
  ⟨actualRowOrbit_compactSpace_of_rows hRows,actualRowOrbitProjector_closedEmbedding_of_rows hRows⟩

#print axioms literal_actual_row_orbit_topology
#print axioms literal_compactness_transfer
end CannasHarness.Smooth.HW20ActualRowOrbitTopologyRaw
