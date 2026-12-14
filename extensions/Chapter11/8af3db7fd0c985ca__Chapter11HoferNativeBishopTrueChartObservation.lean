import CannasHarness.Chapter11HoferNativeBishopSameFarActualLocalC1

/-! The original height and Whitney observation expressed in the
true local target chart. Its smoothness is obtained from the
genuine inverse chart, not from ambient observation surjectivity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "F" => ℝ×E
local notation "G" => ℝ×V
local notation "IC" => ModelWithCorners.prod IR IE

def nativeBishopTrueChartObservation
    (j : M→V) (Q : OpenPartialHomeomorph (ℝ×M) F) (y : F) : G :=
  ((Q.symm y).1,j (Q.symm y).2)

omit [NormedSpace ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem native_bishop_true_chart_observation_on_source
    (j : M→V) (Q : OpenPartialHomeomorph (ℝ×M) F) (z : ℝ×M) (hz : z∈Q.source) :
    nativeBishopTrueChartObservation j Q (Q z)=(z.1,j z.2) := by
  unfold nativeBishopTrueChartObservation
  rw [Q.left_inv hz]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_bishop_true_chart_observation_smooth
    (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (Q : OpenPartialHomeomorph (ℝ×M) F)
    (hInv : ContMDiffOn 𝓘(ℝ,F) IC ∞ Q.symm Q.target) :
    ContDiffOn ℝ ∞ (nativeBishopTrueChartObservation j Q) Q.target := by
  have hO : ContMDiff IC 𝓘(ℝ,G) ∞ (Prod.map (id : ℝ→ℝ) j) := by
    rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod]
    exact (contDiff_id : ContDiff ℝ ∞ (id : ℝ→ℝ)).contMDiff.prodMap hj
  exact (hO.comp_contMDiffOn hInv).contDiffOn

#print axioms native_bishop_true_chart_observation_smooth
end CannasHarness.Smooth.Ch11HoferNativeBubble
