import CannasHarness.Chapter28ActualMarkedCechNativeFrontierChain
import CannasHarness.Chapter28ActualCechOutgoingRayFrontier

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace RawActualSameCechFrontier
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
open CannasHarness.Chapter28ActualMarkedCechNativeFrontierChain
open CannasHarness.Chapter28ActualCechOutgoingRayFrontier
open CannasHarness.Chapter28ActualNativeCalibratedAdjacentExtension

variable {ι I₀ J₀ I₁ J₁ I₂ J₂ E F M P:Type}
  [Fintype I₀] [Fintype J₀] [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "N" => Fin 3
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




/-- Rank three with all three actual stock marks and the real
one-orbit fibre at the chosen frontier. No old/new calibration
window, angle choice or pointwise triangle is supplied. The
verified first step adds an attained value, and the same native
chain can add a genuinely constructed second ray frontier. -/
theorem raw_rankThree_actualSignedChain_liftsBoundaryAndRay [CompactSpace P]
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hConv : Convex ℝ (range ν)) (hInt : (interior (range ν)).Nonempty)
    (hR₀ : ∀ a : I₀ ⊕ J₀, realIntegerLatticePoint (A₀.lattice a) = A₀.realBasis a)
    (hR₁ : ∀ a : I₁ ⊕ J₁, realIntegerLatticePoint (A₁.lattice a) = A₁.realBasis a)
    (hR₂ : ∀ a : I₂ ⊕ J₂, realIntegerLatticePoint (A₂.lattice a) = A₂.realBasis a)
    (x : P) (hx : x ∈ U) (hFiber : ∀ y : P, ν y = ν x → ∃ g : G, φ.action g x = y)
    (L : Set V) (hL : IsOpen L) (hL₀ : L ⊆ S.windows i)
    (hqL : ν x ∉ L) (hqCl : ν x ∈ closure (range ν ∩ L)) :
    let e := actualStockComparisonPhysicalRestrict ν hν.smooth.continuous (S.arrows i) L hL
    ∃ J : ActualNativeSameCechFrontierChain φ ζ ν S i j k (ν x) L e,
      (∃ w ∈ J.first.result.source \ e.source, μ w = ν x) ∧
      ∀ v ∈ range ν, v ∉ S.windows j →
        (∀ s ∈ Ioc (0 : ℝ) 1, AffineMap.lineMap (ν x) v s ∉ L) →
        ∃ q' ∈ range ν ∩ J.plateau.window, dist q' (ν x) = J.first.radius ∧
          ∃ K : ActualNativeCalibratedAdjacentExtension φ ζ ν a μ Ω J.first.result (S.arrows k)
            (L ∪ Metric.ball (ν x) J.first.radius) (S.windows k)
            (J.plateau.window ∪ J.plateau.second.physicalSupport) q',
            K.gauge = J.plateau.second ∧ EqOn K.result e e.source ∧
              ∃ w ∈ K.result.source \ J.first.result.source, μ w = q' := by
  intro e
  obtain ⟨J⟩ := exists_actualMarkedCechNativeFrontierChain φ ζ ν A₀ A₁ A₂ S i j k
    hφ hν hConv hInt hR₀ hR₁ hR₂ x hx hFiber L hL hL₀ hqL hqCl
  obtain ⟨w,hw,_,_,hμ,_⟩ := J.first.new_attainment
  refine ⟨J,⟨w,hw,hμ⟩,?_⟩
  intro v hv hv' hOut
  obtain ⟨q',hq',hd,K,hKG,hKeep,_,_,_⟩ :=
    exists_actualCechRaySecondFrontier J hConv (mem_range_self x) v hv
      (actualCechFirstRadius_lt_of_outsideMiddle J hv') hOut
  obtain ⟨z,hz,_,_,hzμ,_⟩ := K.new_attainment
  exact ⟨q',hq',hd,K,hKG,hKeep,z,hz,hzμ⟩

/-- The forward native 02 transition cannot repair an incorrect
01 correction on a true newly acquired point. No freeness
or choice of logarithm is required for this obstruction. -/
theorem raw_rankThree_mismatchedPriorGauge_obstructsTriangle
    (B : CannasHarness.Chapter28ActualNativeTargetSupportedComposition.ActualNativeTargetSupportedGauge
      φ.action ν ζ.form) (w : M)
    (hw₀ : w ∈ (S.arrows i).source) (hw₁ : w ∈ (S.arrows j).source) (hw₂ : w ∈ (S.arrows k).source)
    (hMismatch : B.gauge (S.arrows i w) ≠ S.arrows j w) :
    S.transition i k (B.gauge.symm (S.arrows j w)) ≠ S.arrows k w := by
  intro h
  exact hMismatch ((actualNativeOriginalTriangle_cancellation S i j k B w hw₀ hw₁ hw₂).mp h)

/-- In a literal compact interval the next ray frontier is the
specified radius, and not a witness in the old negative half. -/
theorem raw_halfInterval_secondFrontier_actual :
    (1/2 : ℝ) ∈ Icc (-1) 1 ∧ (1/2 : ℝ) ∉ Iio 0 ∪ Metric.ball 0 (1/2) ∧
      (1/2 : ℝ) ∈ closure (Icc (-1) 1 ∩ Metric.ball 0 (1/2)) := by
  have hout : ∀ t ∈ Ioc (0:ℝ) 1, AffineMap.lineMap (0:ℝ) 1 t ∉ Iio 0 := by
    intro t ht ht'
    have h : AffineMap.lineMap (0:ℝ) 1 t = t := by simp [AffineMap.lineMap_apply_ring']
    have hneg : AffineMap.lineMap (0:ℝ) 1 t < 0 := ht'
    rw [h] at hneg
    exact (not_lt_of_gt ht.1) hneg
  obtain ⟨z,hz,hd,hOut,hCl⟩ := exists_actualOutgoingRayFrontier
    (convex_Icc (-1:ℝ) 1) (q := (0:ℝ)) (v := (1:ℝ)) (by norm_num) (by norm_num)
    (r := (1/2:ℝ)) (by norm_num) (by norm_num [Real.dist_eq]) hout
  have hz₀ : 0 ≤ z := le_of_not_gt (fun hh ↦ hOut (Or.inl hh))
  have hd' : z = 1/2 := by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hz₀] using hd
  subst z
  exact ⟨hz,hOut,hCl⟩

#print axioms raw_rankThree_actualSignedChain_liftsBoundaryAndRay
#print axioms raw_rankThree_mismatchedPriorGauge_obstructsTriangle
#print axioms raw_halfInterval_secondFrontier_actual
end RawActualSameCechFrontier
