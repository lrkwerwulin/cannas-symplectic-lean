import CannasHarness.Chapter11HoferNativeBishopSameAffineInteriorC2
import CannasHarness.Chapter11HoferNativeBishopSameFarActualLocalC1

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18800000
set_option synthInstance.maxHeartbeats 1180000
noncomputable section
open Set Filter Function Metric Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace ActualHoferFarAffineSecondExtraction
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "L" => P→L[ℝ]F

theorem actual_given_local_C1_same_indices_second_uniform_limit
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0))
    {φ : ℕ→ℕ} {D : P→L}
    (hFirst : NativeBishopActualInteriorChartC1 x (B.domainRadius/32)
      (fun n z=>W.chart (a n z,u n z)) (fun z=>W.chart ((g z).1,W.v z)) φ D) :
    let r := B.domainRadius/512
    let f₀ := fun z=>W.chart ((g z).1,W.v z)
    ∃ (τ : ℕ→ℕ) (H : P→P→L[ℝ]L),StrictMono τ ∧ StrictMono (fun n=>φ (τ n)) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (fderiv ℝ (fun z=>W.chart (a (φ (τ n)) z,u (φ (τ n)) z))))
        H atTop (closedBall x r) ∧
      (∀ z∈ball x r,fderiv ℝ (fderiv ℝ f₀) z=H z) ∧ ContDiffOn ℝ 2 f₀ (ball x r) := by
  intro r f₀
  obtain ⟨τ,H,hτ,hφ,_,_,hU,_,hD,hC⟩ := B.refine_given_local_C1_to_true_local_C2 hη hFirst
  exact ⟨τ,H,hτ,hφ,hU,fun z hz=>(hD z hz).fderiv,hC⟩

theorem actual_original_affine_chart_limit_C2_without_supplied_subsequence
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    ContDiffOn ℝ 2 (fun z=>W.chart ((g z).1,W.v z)) (ball x (B.domainRadius/512)) := by
  obtain ⟨φ,D,hFirst,_,_⟩ := B.same_real_chart_local_C1_limit hη
  obtain ⟨_,_,_,_,_,_,hC⟩ := actual_given_local_C1_same_indices_second_uniform_limit B hη hFirst
  exact hC

#print axioms actual_given_local_C1_same_indices_second_uniform_limit
#print axioms actual_original_affine_chart_limit_C2_without_supplied_subsequence
end ActualHoferFarAffineSecondExtraction
