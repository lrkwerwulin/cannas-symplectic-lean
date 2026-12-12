import CannasHarness.Chapter11HoferNativeBishopCountableRefinementPreservesBase

/-! The actual strict chart-radius budget supplies real compact
target range and left chart images for any supplied windows.
It does not supply an actual left buffer for new windows, estimates
for derivatives, or coverage of additional source points. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 1150000
noncomputable section
open Set Filter Function Metric Manifold
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {R : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_countable_Cayley_strict_radius_budgets_supply_chart_range
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K)
    (b : ℕ→P) (ρ : ℕ→ℝ) (height : ℝ) (Q : OpenPartialHomeomorph W (ℝ×M))
    (μ : ℕ→ℕ) (s : ℝ) (hs : Q.source=ball (0:W) s)
    (p : ℕ→P) (ε R₀ : ℕ→ℝ) (hp : ∀ i,(p i).1=0)
    (hBuffer : ∀ i,R₀ i<s)
    (hOrig : ∀ i j z,z∈closedBall (p i) (ε i)→z.1≤0→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height (μ j) z,
        nativeHoferBishopCayleyProjection F b ρ (μ j) z)
      y∈Q.target ∧ ‖Q.symm y‖≤R₀ i) :
    let C := fun i=>closedBall (0:W) (R₀ i)
    let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
    let U := (⋃ i,ball (p i) (ε i))∩nativeHoferCROpenLeft
    (∀ i,IsCompact (C i)) ∧ (∀ i,C i⊆Q.source) ∧
    (∀ i j,MapsTo (nativeHoferEvenOddExtension (v (μ j))) (closedBall (p i) (ε i)) (C i)) ∧
    (∀ j z,z∈U→(nativeHoferBishopCayleyFixedHeight F b ρ height (μ j) z,
      nativeHoferBishopCayleyProjection F b ρ (μ j) z)∈Q.target) := by
  let v := nativeHoferBishopActualCayleyInChart F height Q.symm b ρ
  refine ⟨fun i=>isCompact_closedBall _ _,fun i=>hs.symm ▸ closedBall_subset_ball (hBuffer i),?_,?_⟩
  · intro i j z hz
    apply mem_closedBall_zero_iff.mpr
    by_cases hL : z.1≤0
    · rw [native_hofer_even_odd_left _ hL]
      exact (hOrig i j z hz hL).2
    · rw [show nativeHoferEvenOddExtension (v (μ j)) z=
        nativeHoferTargetConjugation (v (μ j) (nativeHoferSourceMirror z)) from if_neg hL,
        native_hofer_target_conjugation_norm_apply]
      exact (hOrig i j _ (native_hofer_CR_source_mirror_in_fixed_closed_window (p i) (hp i) (ε i) hz)
        (neg_nonpos.mpr (le_of_not_ge hL))).2
  · intro j z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz.1
    exact (hOrig i j z (ball_subset_closedBall hi) (show z.1<0 from hz.2).le).1

#print axioms actual_native_bishop_countable_Cayley_strict_radius_budgets_supply_chart_range
end CannasHarness.Smooth.Ch11HoferNativeBoundary
