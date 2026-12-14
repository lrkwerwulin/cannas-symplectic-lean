import CannasHarness.Chapter28ActualOriginalSupportedCechGauge
import CannasHarness.Chapter28ActualOriginalProtectedSeamAdapter
import CannasHarness.Chapter28ActualNativeOriginalTriangleCancellation
import CannasHarness.Chapter28ActualMarkedReverseMiddleWalk

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualCommonCechSupportedPlateau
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
open CannasHarness.Chapter28ActualMarkedReverseMiddleWalk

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


/-- Construct both checks on one common physical plateau from the
same original signed triple. The 02 correction uses the reversed
middle edge of that same reached walk, not an extra overlap
certificate. The actual one-orbit fibre at the anchor is needed
for the saturated promotion of both generating scalars. -/
theorem exists_actualCommonCechSupportedPlateau [CompactSpace P]
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hConv : Convex ℝ (range ν)) (hInt : (interior (range ν)).Nonempty)
    (hR₀ : ∀ a : I₀ ⊕ J₀, realIntegerLatticePoint (A₀.lattice a) = A₀.realBasis a)
    (hR₁ : ∀ a : I₁ ⊕ J₁, realIntegerLatticePoint (A₁.lattice a) = A₁.realBasis a)
    (hR₂ : ∀ a : I₂ ⊕ J₂, realIntegerLatticePoint (A₂.lattice a) = A₂.realBasis a)
    (x : P) (hx : x ∈ U) (hFiber : ∀ y : P, ν y = ν x → ∃ g : G, φ.action g x = y) :
    Nonempty (ActualNativeCommonCechPlateau S i j k (ν x)) := by
  obtain ⟨_,_,_,_,H₀,_,_,_,h₀,_,_⟩ := exists_actualOriginalCechSupportedGauge
    φ ζ ν A₀ A₁ A₂ S i j k hφ hν hConv hInt hR₀ hR₁ hR₂ x hx hFiber
  have hx' := actualMarkedReverseMiddleWalk φ ζ ν A₀ A₁ A₂ S i j k x hx
  obtain ⟨_,_,_,_,H₂,_,_,_,h₂,_,_⟩ := exists_actualOriginalCechSupportedGauge
    φ ζ ν A₂ A₁ A₀ S i k j hφ hν hConv hInt hR₂ hR₁ hR₀ x hx' hFiber
  have hp₀ := ((S.transition_checked i j).source_iff x).mp hx.1.2.1
  have hp₂ := ((S.transition_checked i k).source_iff x).mp hx.2.1.2.1
  let W := (H₀.plateau ∩ H₂.plateau) ∩ ((S.windows i ∩ S.windows j) ∩ S.windows k)
  have hW : IsOpen W := (H₀.plateau_open.inter H₂.plateau_open).inter
    (((S.checked i).window_open.inter (S.checked j).window_open).inter (S.checked k).window_open)
  have hqW : ν x ∈ W := ⟨⟨H₀.center_mem,H₂.center_mem⟩,hp₀,hp₂.2⟩
  exact ⟨⟨W,hW,hqW,inter_subset_right,actualNativeTargetSupportOfPhysicalGauge φ ζ ν H₀,
    actualNativeTargetSupportOfPhysicalGauge φ ζ ν H₂,fun _ hy ↦ h₀ hy.1.1,fun _ hy ↦ h₂ hy.1.2⟩⟩

#print axioms exists_actualCommonCechSupportedPlateau
end CannasHarness.Chapter28ActualCommonCechSupportedPlateau
