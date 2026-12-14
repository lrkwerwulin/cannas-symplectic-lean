import CannasHarness.Chapter28ActualRepeatedStockSaturatedWindow
import CannasHarness.Chapter28ActualNativeLocalGermReadout
import CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualRepeatedStockPhysicalGerm
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualGeneratingPotentialAngleRead
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeLocalGermReadout
open CannasHarness.Chapter28ActualRepeatedComparisonGeneratingPotential
open CannasHarness.Chapter28ActualRepeatedStockSaturatedWindow

variable {ι I J N E F M P : Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "Dₗ" => CircleProductModel J
local notation "L" => (J → Circle)
local notation "Y" => (J → ℝ)
local notation "W" => (I → ℂ)
local notation "X" => (L × (Y × W))
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N
local instance freeAtlas : ChartedSpace Dₗ L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (Dₗ × (Y × W)) X := prodChartedSpace Dₗ L (Y × W) (Y × W)

/-- A genuine local germ from two true original comparisons on
the same target, near the center of a true normalized signed
stock chart. Nothing is read from a formal unrelated corner:
the native saturation and signed encoder cover the whole small
actual original moment preimage. -/
theorem exists_actualRepeatedStockPhysicalGerm
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    (S : ActualNativeComparisonAtlas ι ψ.action φ.action μ ν Ω.form ζ.form) (i j : ι)
    (B : Basis (I ⊕ J) ℤ (N → ℤ)) (R : Basis (I ⊕ J) ℝ (N → ℝ))
    (hR : ∀ k, realIntegerLatticePoint (B k) = R k)
    (H : Subgroup G) (χ : H ≃* (I → Circle))
    (hMark : ∀ t : I → Circle, (χ.symm t).val =
      integerTorusHom (fun n i ↦ B (Sum.inl i) n) t)
    (A : ActualStockMixedAffineChart Y B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 φ ν)
    (hConn : IsPreconnected (ν ⁻¹' ({ν (A.nativeChart (1,0))} : Set V)))
    (hq : ν (A.nativeChart (1,0)) ∈ S.windows i ∩ S.windows j) :
    Nonempty (ActualNativePhysicalPotentialGerm φ ζ ν S i j (ν (A.nativeChart (1,0)))) := by
  let x₀ : X := (1,0)
  let b := S.transition i j
  let δ := actualNativeMarkedTransition A.nativeChart b A.nativeChart
  let m := ν ∘ A.nativeChart
  let q₀ := m x₀
  obtain ⟨hx₀,U,hU,hqU,hUParent,hSource⟩ :=
    exists_actualRepeatedStockSaturatedWindow φ ζ ν hν S i j B R hR H χ hMark A hConn hq
  obtain ⟨g,hGen⟩ := exists_actualRepeatedComparison_originalGeneratingPotential
    ψ Ω μ φ ζ ν hφ hν (S.windows i) (S.windows j) (S.arrows i) (S.arrows j)
    (S.checked i) (S.checked j) B R hR H χ hMark A
  let s : Finset I := Finset.univ
  have hZero (i : I) : i ∈ s ↔ x₀.2.2 i = 0 := by simp [s,x₀]
  obtain ⟨r,_hr,ε,_hε,ℓ,hSpec,hReads⟩ := hGen s x₀ hx₀ hZero
  let Eₘ := actualStockMixedMomentEncode s R q₀
  let Rₘ := actualStockMixedMomentRead s R q₀
  let p := Eₘ q₀
  let K := actualGeneratingPotentialSubcorner s p r ε
  let Yₘ := actualStockGaugePairMomentImage δ m
  rcases hSpec with ⟨_,_,_,_,_,_,⟨O,hO,hqO,hKO⟩,_,_,hSmooth,_,_,hDiff,hSlope,_⟩
  let O' := U ∩ O
  let Q := range ν ∩ O'
  have hO' : IsOpen O' := hU.inter hO
  have hqO' : q₀ ∈ O' := ⟨hqU,hqO⟩
  have hY (y : P) (hy : ν y ∈ U) : ν y ∈ Yₘ := by
    have hh := hSource y hy
    exact ⟨A.nativeChart.symm y,hh.1,congrArg ν hh.2⟩
  have hEnc : MapsTo Eₘ Q K := by
    intro v hv
    obtain ⟨y,rfl⟩ := hv.1
    have hvY := hY y hv.2.1
    obtain ⟨u,hu,he⟩ := hKO ⟨hv.2.2,hvY⟩
    have he' : Eₘ (ν y) = u :=
      (congrArg Eₘ he).symm.trans (actualStockMixedMomentEncode_read s R q₀ u)
    exact he'.symm ▸ hu
  have hEDiff : ContDiff ℝ ∞ Eₘ := by
    rw [show Eₘ = (fun v ↦ actualStockMixedMomentEncodeLinear s R v + Eₘ 0)
      from funext (actualStockMixedMomentEncode_affine s R q₀)]
    exact (actualStockMixedMomentEncodeLinear s R).contDiff.add contDiff_const
  let f := actualOriginalPhysicalGeneratingPotential s R q₀ q₀ ℓ
  let C := actualStockOverlapPairMark B (g.down ⟨q₀,mem_image_of_mem m hx₀⟩)
  have hf : ContDiffOn ℝ ∞ f Q := hSmooth.comp hEDiff.contDiffOn hEnc
  refine ⟨⟨O',hO',hqO',fun _ hv ↦ hUParent hv.1,f,C,hf,?_⟩⟩
  intro y hy
  let yy : actualStockGaugeOpen δ := ⟨A.nativeChart.symm y,(hSource y hy.1).1⟩
  have he := (hSource y hy.1).2
  have heM : m yy.val = ν y := congrArg ν he
  have hq : ν y ∈ Q := ⟨mem_range_self y,hy⟩
  have hyK : Eₘ (ν y) ∈ K := hEnc hq
  have hRep := hReads yy (show Eₘ (m yy.val) ∈ K from heM.symm ▸ hyK)
  have hFD := actualOriginalPhysicalGeneratingPotential_hasFDerivWithinAt s R q₀ q₀ ℓ K Q hEnc hDiff (ν y) hq
  have ha := actualPhysicalGaugeAngle_of_hasFDerivWithinAt Q f (ν y)
    (actualStockMarkedAngleVector R (ℓ (Eₘ (ν y))))
    (((uniqueDiffOn_convex hP hi).inter hO') _ hq) hFD
  change b (A.nativeChart yy.val) =
    φ.action (C * actualStockPeriodExp (actualStockMarkedAngleVector R
      (actualStockGaugePotentialSlope s R (fderivWithin ℝ (actualStockCornerGeneratingPotential s R p ℓ)
        K (Eₘ (m yy.val)))))) (A.nativeChart yy.val) at hRep
  have hEq : A.nativeChart yy.val = y := he
  have hs := hSlope (Eₘ (ν y)) hyK
  change actualStockGaugePotentialSlope s R
    (fderivWithin ℝ (actualStockCornerGeneratingPotential s R p ℓ) K (Eₘ (ν y))) = ℓ (Eₘ (ν y)) at hs
  rw [hEq,heM,hs] at hRep
  change φ.action (C * actualStockPeriodExp (actualPhysicalGaugeAngle Q f (ν y))) y = b y
  rw [ha]
  exact hRep.symm

#print axioms exists_actualRepeatedStockPhysicalGerm
end CannasHarness.Chapter28ActualRepeatedStockPhysicalGerm
