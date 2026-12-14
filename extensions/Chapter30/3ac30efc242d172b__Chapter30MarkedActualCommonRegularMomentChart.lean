import CannasHarness.Chapter30MarkedActualRegularMomentKernelTransport
import CannasHarness.Chapter30ActualSmoothOpenSubmersionChart

/-! One actual stock kernel projection on the original source of the
retained comparison induces a second chart through its genuine
inverse. The two charts have exactly the same target and moment
coordinate; neither a second chart nor matched coordinates are input. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth.Ch30BookCircle (actual_submersion_Cinfty_open_product_projection)

variable {G D E N₀ N₁ : Type} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)
local notation "Dual" => (D →L[ℝ] ℝ)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)

structure MarkedActualCommonRegularMomentChart
    (e : OpenPartialHomeomorph X Y) (p : X) (μ₀ : X → Dual) (μ₁ : Y → Dual)
    (a : OpenPartialHomeomorph X (Dual × (fderiv ℝ μ₀ p).ker))
    (b : OpenPartialHomeomorph Y (Dual × (fderiv ℝ μ₀ p).ker)) : Prop where
  actualTargetChart : b = e.symm.trans a
  sourceContains : p ∈ a.source
  targetContains : e p ∈ b.source
  sourceIn : a.source ⊆ e.source
  targetIn : b.source ⊆ e.target
  actualSourceImage : b.source = e '' a.source
  sameChartTarget : b.target = a.target
  sourceCenter : a p = (0,0)
  targetCenter : b (e p) = (0,0)
  targetRegular : Surjective (fderiv ℝ μ₁ (e p))
  sourceChartSmooth : ContDiffOn ℝ ∞ a a.source
  sourceChartInverseSmooth : ContDiffOn ℝ ∞ a.symm a.target
  targetChartSmooth : ContDiffOn ℝ ∞ b b.source
  targetChartInverseSmooth : ContDiffOn ℝ ∞ b.symm b.target
  sourceMomentCoordinate : ∀ y ∈ a.source, μ₀ y = μ₀ p + (a y).1
  targetMomentCoordinate : ∀ z ∈ b.source, μ₁ z = μ₀ p + (b z).1
  sourceComparisonCoordinate : ∀ y ∈ a.source, b (e y) = a y
  inverseChartComparison :
    (b.symm : (Dual × (fderiv ℝ μ₀ p).ker) → Y) = e ∘ a.symm

variable [CompleteSpace E] [CompleteSpace N₀] [FiniteDimensional ℝ (D →L[ℝ] ℝ)]

/-- Construct a common actual kernel projection chart through a
genuine smooth open correspondence with exact moment matching. -/
theorem exists_actual_common_regular_moment_charts_from_maps
    (e : OpenPartialHomeomorph X Y) (μ₀ : X → Dual) (μ₁ : Y → Dual)
    (hFC : ContDiffOn ℝ ∞ e e.source) (hIC : ContDiffOn ℝ ∞ e.symm e.target)
    (hEq : EqOn (μ₁ ∘ e) μ₀ e.source)
    {p : X} (hp : p ∈ e.source) (hμ₀ : ContDiffOn ℝ ∞ μ₀ e.source)
    (hR : Surjective (fderiv ℝ μ₀ p)) (hR' : Surjective (fderiv ℝ μ₁ (e p))) :
    ∃ (a : OpenPartialHomeomorph X (Dual × (fderiv ℝ μ₀ p).ker))
      (b : OpenPartialHomeomorph Y (Dual × (fderiv ℝ μ₀ p).ker)),
      MarkedActualCommonRegularMomentChart e p μ₀ μ₁ a b := by
  obtain ⟨a,haP,haCenter,haSub,haC,haI,haM⟩ :=
    actual_submersion_Cinfty_open_product_projection μ₀ e.source e.open_source p hp hμ₀ hR
  let b := e.symm.trans a
  have hS : b.source = e '' a.source := by
    change (e.symm.trans a).source = e '' a.source
    rw [OpenPartialHomeomorph.trans_source'']
    change e '' (e.source ∩ a.source) = e '' a.source
    rw [inter_eq_right.mpr haSub]
  have hT : b.target = a.target := by
    change (e.symm.trans a).target = a.target
    rw [OpenPartialHomeomorph.trans_target'']
    change a '' (a.source ∩ e.source) = a.target
    rw [inter_eq_left.mpr haSub,a.image_source_eq_target]
  have hB : b.source ⊆ e.target := by
    rw [hS]
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_source (haSub hy)
  have hBa : MapsTo e.symm b.source a.source := by
    intro z hz
    change z ∈ (e.symm.trans a).source at hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    exact hz.2
  have hMatch (y : X) (hy : y ∈ a.source) : b (e y) = a y := by
    change a (e.symm (e y)) = a y
    rw [e.left_inv (haSub hy)]
  have hbC : ContDiffOn ℝ ∞ b b.source := haC.comp (hIC.mono hB) hBa
  have hbI : ContDiffOn ℝ ∞ b.symm b.target := by
    rw [hT]
    exact hFC.comp haI (fun z hz => haSub (a.map_target hz))
  have hbM (z : Y) (hz : z ∈ b.source) : μ₁ z = μ₀ p + (b z).1 := by
    have hZ := hEq (haSub (hBa hz))
    change μ₁ (e (e.symm z)) = μ₀ (e.symm z) at hZ
    rw [e.right_inv (hB hz)] at hZ
    exact hZ.trans (haM (e.symm z) (hBa hz))
  have hBP : e p ∈ b.source := by
    rw [hS]
    exact mem_image_of_mem e haP
  exact ⟨a,b,rfl,haP,hBP,haSub,hB,hS,hT,haCenter,(hMatch p haP).trans haCenter,
    hR',haC,haI,hbC,hbI,haM,hbM,hMatch,rfl⟩

/-- Use only the actual regularity of the original source and the
precise same retained comparison. The transported chart of the
target is on its actual image; both literal moments use the
same common coordinate, including when the moment rank exceeds one. -/
theorem exists_actual_marked_common_regular_moment_charts
    (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
    {A : E → X ≃L[ℝ] Y} {U : Set E} {S₀ : Set X} {S₁ : Set Y} {x : E}
    {B₀ : X → Two} {B₁ : Y → Two'} {μ₀ : X → Dual} {μ₁ : Y → Dual}
    {d e : OpenPartialHomeomorph X Y}
    (H : MarkedActualConstructedMomentRestriction ρ η₀ η₁ A U S₀ S₁ x B₀ B₁ μ₀ μ₁ d e)
    {p : X} (hp : p ∈ e.source) (hμ₀ : ContDiffOn ℝ ∞ μ₀ S₀)
    (hμ₁ : DifferentiableAt ℝ μ₁ (e p)) (hR : Surjective (fderiv ℝ μ₀ p)) :
    ∃ (a : OpenPartialHomeomorph X (Dual × (fderiv ℝ μ₀ p).ker))
      (b : OpenPartialHomeomorph Y (Dual × (fderiv ℝ μ₀ p).ker)),
      MarkedActualCommonRegularMomentChart e p μ₀ μ₁ a b := by
  obtain ⟨_,_,HJ⟩ := actual_marked_moment_kernel_comparison_of_retained_comparison ρ η₀ η₁ H hp hμ₁
  exact exists_actual_common_regular_moment_charts_from_maps e μ₀ μ₁
    H.forwardSmooth H.inverseSmooth H.forwardMoment hp
    (hμ₀.mono fun _ hz => (H.sourceInOriginal hz).2) hR (HJ.sameRankCondition.1 hR)

end Cannas.ActualCoisotropicAffine
