import CannasHarness.Chapter30ActualFixedOrbitReductionSectionPullback
import CannasHarness.Chapter30ActualReducedSignedExteriorChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology TopologicalSpace ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ClockOrbitCenteredExteriorDescent
open Cannas.ActualBookNearbyFree

variable {G E F P L M : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace L] [ChartedSpace F L] [MulAction G L]
  [ChartedSpace P (BookBandOrbitQuotient G L)]
  [IsManifold 𝓘(ℝ,P) ∞ (BookBandOrbitQuotient G L)]
local notation "Q" => BookBandOrbitQuotient G L
local notation "π" => (bookBandOrbitClass G : L → Q)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,P)

/-- For a genuine local section into the original level, take the
ambient chart centered at the actual physical image of the chosen
coordinate point. Vanishing of the ambient exterior at every true
chart center thus suffices; no all-target ambient predicate or
change of quotient carrier is required. -/
theorem clock_fixedOrbit_two_closed_of_ambient_chart_centers
    (A : BookFixedOrbitProjection (E:=F) (F:=P) G (X:=L))
    (j : L → M) (hj : ContMDiff IF IE ∞ j)
    (Ω : BookNativeTwoForm E M) (hΩ : BookNativeTwoSmoothInCharts Ω)
    (hΩd : ∀ x : M, bookActualRealTwoExterior (bookActualNativeTwoInChart Ω x) (chartAt E x x) = 0)
    (η : BookNativeTwoForm P Q)
    (hη : bookNativeTwoPullback (E:=F) (F:=P) π η = bookNativeTwoPullback (E:=F) (F:=E) j Ω) :
    BookNativeTwoClosedInCharts η := by
  intro q y hy
  let c := chartAt P q
  obtain ⟨U,s,_,_,hV,hyV,hK,hSec⟩ :=
    book_actual_fixed_orbit_two_chart_original_section A j hj Ω η hη q y hy
  let V := c.target ∩ ((c.symm : P → Q) ⁻¹' (U : Set Q))
  let K : P → M := (j ∘ s) ∘ (c.symm : P → Q)
  let b := K y
  let e := chartAt E b
  let F₀ : P → E := (e : M → E) ∘ K
  let B := bookActualNativeTwoInChart Ω b
  obtain ⟨hFy,hF,hLoc⟩ := book_actual_native_two_model_pullback_coordinates
    Ω K V hV hK y hyV b (mem_chart_source E b)
  have hB : DifferentiableAt ℝ B (F₀ y) :=
    ((hΩ b).contDiffAt (e.open_target.mem_nhds hFy)).differentiableAt (by simp)
  have hF₂ : ContDiffAt ℝ 2 F₀ y := contDiffAt_infty.1 hF 2
  have hZero : bookActualRealTwoExterior B (F₀ y) = 0 := hΩd b
  have hEq : bookActualNativeTwoInChart η q =ᶠ[𝓝 y]
      (fun z => (B (F₀ z)).compContinuousLinearMap (fderiv ℝ F₀ z)) :=
    (Filter.eventuallyEq_of_mem (hV.mem_nhds hyV) hSec).trans hLoc
  have hD := congrArg (alternatizeUncurryFin (𝕜:=ℝ) (E:=P) (F:=ℝ)) hEq.fderiv_eq
  change bookActualRealTwoExterior (bookActualNativeTwoInChart η q) y =
    bookActualRealTwoExterior (fun z => (B (F₀ z)).compContinuousLinearMap (fderiv ℝ F₀ z)) y at hD
  have hExt := book_actual_real_two_exterior_pullback hF₂ hB
  refine hD.trans (hExt.trans ?_)
  rw [hZero]
  ext v
  rfl

#print axioms clock_fixedOrbit_two_closed_of_ambient_chart_centers
end CannasHarness.Chapter28ClockOrbitCenteredExteriorDescent
