import CannasHarness.Chapter30ActualFixedOrbitReductionSectionPullback
import CannasHarness.Chapter30ActualReducedSignedExteriorChart

/-! The signed exterior zero is evaluated on the same true section
open, not inferred from pointwise equality at its center. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {G E F H X M : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace X] [ChartedSpace F X] [MulAction G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
  [IsManifold 𝓘(ℝ,H) ∞ (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- Genuine chartwise closedness on the original quotient. The
Fréchet derivative is taken after proving original ambient
pullback equality throughout the true neighborhood. -/
theorem book_actual_fixed_orbit_two_closed_from_original
    (A : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=X))
    (i : X → M) (hi : ContMDiff IF IE ∞ i)
    (Ω : BookNativeTwoForm E M) (hΩ : BookNativeTwoSmoothInCharts Ω)
    (hΩd : BookNativeTwoClosedInCharts Ω)
    (Γ : BookNativeTwoForm H Q)
    (hΓ : bookNativeTwoPullback (E:=F) (F:=H) p Γ = bookNativeTwoPullback (E:=F) (F:=E) i Ω) :
    BookNativeTwoClosedInCharts Γ := by
  intro b y hy
  let c := chartAt H b
  obtain ⟨U,S,_,_,hV,hyV,hF,hEq⟩ := book_actual_fixed_orbit_two_chart_original_section A i hi Ω Γ hΓ b y hy
  let K : H → M := (i ∘ S) ∘ (c.symm : H → Q)
  have hG := Filter.eventuallyEq_of_mem (hV.mem_nhds hyV) hEq
  have hC := book_actual_native_two_model_pullback_closed_at Ω hΩ hΩd K _ hV hF y hyV
  unfold bookActualRealTwoExterior at hC ⊢
  rw [hG.fderiv_eq]
  exact hC

end Cannas.ActualBookNearbyFree
