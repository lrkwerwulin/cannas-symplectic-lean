import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! Smooth descent suffices once the literal first-stage projection is
given smooth local sections, as for a smooth principal bundle. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Filter Set
namespace CannasHarness.Smooth

variable {E F E' P B Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace P] [ChartedSpace E P]
  [TopologicalSpace B] [ChartedSpace F B]
  [TopologicalSpace Y] [ChartedSpace E' Y]

/-- Local smooth right inverses allow smoothness to be tested after
precomposing with the projection. -/
theorem productReduction_contMDiff_of_localSections
    (π : P → B) (f : B → Y)
    (hcomp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (f ∘ π))
    (hsec : ∀ b : B, ∃ (U : Set B) (s : B → P),
      IsOpen U ∧ b ∈ U ∧ ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ s U ∧
        ∀ y ∈ U, π (s y) = y) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E') ∞ f := by
  intro b
  obtain ⟨U,s,hU,hb,hs,hπ⟩ := hsec b
  have hloc := (hcomp (s b)).comp b (hs.contMDiffAt (hU.mem_nhds hb))
  apply hloc.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hb] with y hy
  exact (congrArg f (hπ y hy)).symm

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.productReduction_contMDiff_of_localSections
