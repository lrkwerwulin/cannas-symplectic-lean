import CannasHarness.Chapter28ActualCommonCechSupportedPlateau
import CannasHarness.Chapter28ActualNativeSameCechFrontierChain

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualMarkedCechNativeFrontierChain
open CannasHarness.Chapter28ActualOriginalCechHamiltonianCorrection
open CannasHarness.Chapter28ActualNativeSupportedPhysicalGauge
open CannasHarness.Chapter28ActualCompactMomentSaturation
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualOriginalWindowMeridianSection
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualMarkedNativeCechWalkDomain
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualNativeSupportedPhysicalGauge
open CannasHarness.Chapter28ActualOriginalSupportedCechGauge
open CannasHarness.Chapter28ActualOriginalProtectedSeamAdapter
open CannasHarness.Chapter28ActualNativeOriginalTriangleCancellation
open CannasHarness.Chapter28ActualCommonCechSupportedPlateau
open CannasHarness.Chapter28ActualNativeSameCechFrontierChain
open CannasHarness.Chapter28ActualNativeFiniteBallRefinement

variable {ι I₀ J₀ I₁ J₁ I₂ J₂ N E F M P:Type}
  [Fintype I₀] [Fintype J₀] [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "IP" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph IP IP P P ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local notation "D₀" => CircleProductModel J₀
local notation "L₀" => (J₀→Circle)
local notation "F₀" => (J₀→ℝ)
local notation "W₀" => (I₀→Complex)
local notation "X₀" => ActualGaugeStockSpace I₀ J₀
local notation "I₀ₓ" => 𝓘(ℝ,D₀×(F₀×W₀))
local instance angleAtlas₀ : ChartedSpace D₀ L₀ := standardCircleProductChartedSpace J₀
local instance stockAtlas₀ : ChartedSpace (D₀×(F₀×W₀)) X₀ := prodChartedSpace D₀ L₀ (F₀×W₀) (F₀×W₀)
local notation "D₁" => CircleProductModel J₁
local notation "L₁" => (J₁→Circle)
local notation "F₁" => (J₁→ℝ)
local notation "W₁" => (I₁→Complex)
local notation "X₁" => ActualGaugeStockSpace I₁ J₁
local notation "I₁ₓ" => 𝓘(ℝ,D₁×(F₁×W₁))
local instance angleAtlas₁ : ChartedSpace D₁ L₁ := standardCircleProductChartedSpace J₁
local instance stockAtlas₁ : ChartedSpace (D₁×(F₁×W₁)) X₁ := prodChartedSpace D₁ L₁ (F₁×W₁) (F₁×W₁)
local notation "D₂" => CircleProductModel J₂
local notation "L₂" => (J₂→Circle)
local notation "F₂" => (J₂→ℝ)
local notation "W₂" => (I₂→Complex)
local notation "X₂" => ActualGaugeStockSpace I₂ J₂
local notation "I₂ₓ" => 𝓘(ℝ,D₂×(F₂×W₂))
local instance angleAtlas₂ : ChartedSpace D₂ L₂ := standardCircleProductChartedSpace J₂
local instance stockAtlas₂ : ChartedSpace (D₂×(F₂×W₂)) X₂ := prodChartedSpace D₂ L₂ (F₂×W₂) (F₂×W₂)

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

variable (φ:SmoothAction (CircleProductModel N) (N→Circle) F P) (ζ:SymplecticForm F P) (ν:P→CircleProductModel N→L[ℝ]ℝ)
  (A₀:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ φ ν)
  (A₁:ActualOriginalFullMarkedStockGaugeChart I₁ J₁ φ ν)
  (A₂:ActualOriginalFullMarkedStockGaugeChart I₂ J₂ φ ν)
  {a:(N→Circle)→M→M} {μ:M→CircleProductModel N→L[ℝ]ℝ} {Ω:Form E M 2}
  (S:ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form) (i j k:ι)
local notation "e₀" => A₀.affine.nativeChart
local notation "e₁" => A₁.affine.nativeChart
local notation "e₂" => A₂.affine.nativeChart
local notation "B₀" => (S.transition i j)
local notation "B₁" => (S.transition j k)
local notation "B₂" => (S.transition i k)
local notation "U₀" => (actualOriginalGaugeChartWindow e₀ B₀)
local notation "U₁" => (actualOriginalGaugeChartWindow e₁ B₁)
local notation "U₂" => (actualOriginalGaugeChartWindow e₂ B₂)
local notation "U" => (actualMarkedNativeCechWalkDomain e₀ e₁ e₂ B₀ B₁ B₂)
local notation "Y" => (ν '' U)
local notation "G₀" => (ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e₀ B₀ e₀) (ν∘e₀))
local notation "G₁" => (ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e₁ B₁ e₁) (ν∘e₁))
local notation "G₂" => (ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e₂ B₂ e₂) (ν∘e₂))

variable [DecidableEq I₀] [DecidableEq I₁] [DecidableEq I₂]



/-- Literal boundary case: the incumbent is an actual restriction
of the first original comparison. The attained frontier is outside
that restriction but inside the true signed marked three-walk.
No separately supplied calibration window or triangle condition
is needed for a second attained cut on the resulting common plateau. -/
theorem exists_actualMarkedCechNativeFrontierChain [CompactSpace P]
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hConv : Convex ℝ (range ν)) (hInt : (interior (range ν)).Nonempty)
    (hR₀ : ∀ a : I₀ ⊕ J₀, realIntegerLatticePoint (A₀.lattice a) = A₀.realBasis a)
    (hR₁ : ∀ a : I₁ ⊕ J₁, realIntegerLatticePoint (A₁.lattice a) = A₁.realBasis a)
    (hR₂ : ∀ a : I₂ ⊕ J₂, realIntegerLatticePoint (A₂.lattice a) = A₂.realBasis a)
    (x : P) (hx : x ∈ U) (hFiber : ∀ y : P, ν y = ν x → ∃ g : G, φ.action g x = y)
    (L : Set V) (hL : IsOpen L) (hL₀ : L ⊆ S.windows i)
    (hqL : ν x ∉ L) (hqCl : ν x ∈ closure (range ν ∩ L)) :
    Nonempty (ActualNativeSameCechFrontierChain φ ζ ν S i j k (ν x) L
      (actualStockComparisonPhysicalRestrict ν hν.smooth.continuous (S.arrows i) L hL)) := by
  obtain ⟨B⟩ := exists_actualCommonCechSupportedPlateau φ ζ ν A₀ A₁ A₂ S i j k
    hφ hν hConv hInt hR₀ hR₁ hR₂ x hx hFiber
  have he₀ := actualStockComparisonPhysicalRestrict_checked φ ζ ν hν (S.arrows i) (S.checked i) L hL
  rw [inter_eq_right.mpr hL₀] at he₀
  exact exists_actualNativeSameCechFrontierChain φ ζ ν hν S i j k (ν x) B _ he₀
    (mem_range_self x) hqL hqCl (fun _ _ ↦ rfl)

#print axioms exists_actualMarkedCechNativeFrontierChain
end CannasHarness.Chapter28ActualMarkedCechNativeFrontierChain
