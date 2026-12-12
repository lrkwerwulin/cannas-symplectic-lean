import CannasHarness.Chapter28ActualCrossMarkedNativeCechPhysicalCorner

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualCrossMarkedNativeCechNormalized
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualOriginalWindowMeridianSection
open CannasHarness.Chapter28ActualThreeMarkMomentOverlap
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualMarkedNativeCechWalkDomain
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualGeneratingPotentialCommonCorner
open CannasHarness.Chapter28ActualStockPhysicalSubcornerNeighborhood
open CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
open CannasHarness.Chapter28ActualThreeMarkPhysicalCorner
open CannasHarness.Chapter28ActualCrossMarkedNativeCechPhases
open CannasHarness.Chapter28ActualPhysicalCechPeriodDefect
open CannasHarness.Chapter28ActualCrossMarkPhysicalAffineRemainder
open CannasHarness.Chapter28ActualCrossMarkedNativeCechPhysicalCorner
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart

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

/-- At one true actual marked walk of three native local
comparisons, construct the three actual gauges and physical
potentials. Their real logarithms and scalar derivatives add on
the constructed common corner, with the actual anchor constants
multiplying; this is local and does not trivialize a global cocycle. -/
theorem exists_actualCrossMarkedNativeCechNormalized
    (hφ:φ.IsSymplectic ζ) (hν:IsMomentMap φ ζ ν)
    (hR₀:∀x:I₀⊕J₀,realIntegerLatticePoint (A₀.lattice x)=A₀.realBasis x)
    (hR₁:∀x:I₁⊕J₁,realIntegerLatticePoint (A₁.lattice x)=A₁.realBasis x)
    (hR₂:∀x:I₂⊕J₂,realIntegerLatticePoint (A₂.lattice x)=A₂.realBasis x)
    (x:P) (hx:x∈U) :
    let q := ν x
    let c₀ := ν (e₀ (1,0))
    let c₁ := ν (e₁ (1,0))
    let c₂ := ν (e₂ (1,0))
    ∃(g₀:G₀) (g₁:G₁) (g₂:G₂) (S₀:Finset I₀) (S₁:Finset I₁) (S₂:Finset I₂)
      (p₀:ActualStockGaugeCornerPhysicalWitness S₀ A₀.realBasis c₀ (actualNativeMarkedTransition e₀ B₀ e₀) (ν∘e₀) g₀.down q)
      (p₁:ActualStockGaugeCornerPhysicalWitness S₁ A₁.realBasis c₁ (actualNativeMarkedTransition e₁ B₁ e₁) (ν∘e₁) g₁.down q)
      (p₂:ActualStockGaugeCornerPhysicalWitness S₂ A₂.realBasis c₂ (actualNativeMarkedTransition e₂ B₂ e₂) (ν∘e₂) g₂.down q)
      (Q:Set V),
      IsClosed Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty ∧ q∈Q ∧ Q⊆Y ∧ ActualPhysicalRelativeNeighborhood Y q Q ∧
      p₂.anchorPhase A₂.lattice=p₁.anchorPhase A₁.lattice*p₀.anchorPhase A₀.lattice ∧
      EqOn p₂.physicalAngle (fun v↦p₁.physicalAngle v+p₀.physicalAngle v) Q ∧
      EqOn p₂.physicalScalar (fun v↦p₁.physicalScalar v+p₀.physicalScalar v) Q ∧
      EqOn (fderivWithin ℝ p₂.physicalScalar Q) (fderivWithin ℝ (fun v↦p₁.physicalScalar v+p₀.physicalScalar v) Q) Q := by
  intro q c₀ c₁ c₂
  have hInv := actualOriginalMoment_invariant_of_abelian φ ζ ν hν
  have hB₀ := S.transition_checked i j
  have hB₁ := S.transition_checked j k
  have hB₂ := S.transition_checked i k
  obtain ⟨g₀⟩ := exists_actualOriginalStockMomentGaugeArrow φ ν hInv φ ν
    A₀.lattice A₀.realBasis A₀.isotropy A₀.characters A₀.mark A₀.affine A₀.affine B₀
    hB₀.action_source hB₀.physical_moment (fun _↦rfl)
  obtain ⟨g₁⟩ := exists_actualOriginalStockMomentGaugeArrow φ ν hInv φ ν
    A₁.lattice A₁.realBasis A₁.isotropy A₁.characters A₁.mark A₁.affine A₁.affine B₁
    hB₁.action_source hB₁.physical_moment (fun _↦rfl)
  obtain ⟨g₂⟩ := exists_actualOriginalStockMomentGaugeArrow φ ν hInv φ ν
    A₂.lattice A₂.realBasis A₂.isotropy A₂.characters A₂.mark A₂.affine A₂.affine B₂
    hB₂.action_source hB₂.physical_moment (fun _↦rfl)
  obtain ⟨S₀,_,⟨p₀⟩⟩ := exists_actualOriginalGaugePhysicalWitness_at_point φ ζ ν hφ hν A₀ hR₀ B₀
    hB₀.action_source hB₀.physical_moment hB₀.physical_form x hx.1 g₀
  have H₁ := exists_actualOriginalGaugePhysicalWitness_at_point φ ζ ν hφ hν A₁ hR₁ B₁
    hB₁.action_source hB₁.physical_moment hB₁.physical_form (B₀ x) hx.2.2 g₁
  have hM : ν (B₀ x)=q := hB₀.physical_moment x hx.1.2.1
  obtain ⟨S₁,_,⟨p₁'⟩⟩ := H₁
  let p₁ : ActualStockGaugeCornerPhysicalWitness S₁ A₁.realBasis c₁
      (actualNativeMarkedTransition e₁ B₁ e₁) (ν∘e₁) g₁.down q := hM ▸ p₁'
  obtain ⟨S₂,_,⟨p₂⟩⟩ := exists_actualOriginalGaugePhysicalWitness_at_point φ ζ ν hφ hν A₂ hR₂ B₂
    hB₂.action_source hB₂.physical_moment hB₂.physical_form x hx.2.1 g₂
  have hy : q∈Y := mem_image_of_mem ν hx
  let RY := actualMarkedNativeCechWalk_attained_projections φ ν A₀ A₁ A₂ B₀ B₁ B₂ hB₀.physical_moment
  have sub₁ : Y⊆actualStockGaugePairMomentImage (actualNativeMarkedTransition e₁ B₁ e₁) (ν∘e₁) := by
    rw [actualOriginalGaugeChartWindow_momentImage e₁ B₁ ν]; exact RY.2.1
  have sub₂ : Y⊆actualStockGaugePairMomentImage (actualNativeMarkedTransition e₂ B₂ e₂) (ν∘e₂) := by
    rw [actualOriginalGaugeChartWindow_momentImage e₂ B₂ ν]; exact RY.2.2
  let D := p₁.domain∩p₂.domain
  have hD : ActualPhysicalRelativeNeighborhood Y q D :=
    ((actualStockPhysicalWitness_relativeNeighborhood p₁).restrict sub₁).inter
      ((actualStockPhysicalWitness_relativeNeighborhood p₂).restrict sub₂)
  obtain ⟨ε,_,_,hCl,hCv,hInt,hqQ,hQY,hD₀,hD₁₂,hRel⟩ :=
    exists_actualMarkedCechWalkPhysicalCorner φ ν A₀ A₁ A₂ S i j k hInv g₀ S₀ c₀ q p₀ hy D hD
  let Q := actualStockPhysicalPotentialCorner S₀ A₀.realBasis c₀ q p₀.radius ε
  have hD₁ : Q⊆p₁.domain := fun _ hv↦(hD₁₂ hv).1
  have hD₂ : Q⊆p₂.domain := fun _ hv↦(hD₁₂ hv).2
  have h := actualCrossMarkedNativeCechPhysicalDefect φ ν A₀ A₁ A₂ S i j k hν.smooth.continuous hInv
    hR₀ hR₁ hR₂ g₀ g₁ g₂ S₀ S₁ S₂ c₀ c₁ c₂ q q q p₀ p₁ p₂ Q hCv hInt q hqQ hQY hD₀ hD₁ hD₂
  have hN := actualPhysicalCechPeriodDefect_normalized Q q _ _ _ _ _ _ _ _ _ h
    p₀.physicalAnchor_zero.1 p₁.physicalAnchor_zero.1 p₂.physicalAnchor_zero.1
    p₀.physicalAnchor_zero.2 p₁.physicalAnchor_zero.2 p₂.physicalAnchor_zero.2
  exact ⟨g₀,g₁,g₂,S₀,S₁,S₂,p₀,p₁,p₂,Q,hCl,hCv,hInt,hqQ,hQY,hRel,hN⟩

#print axioms exists_actualCrossMarkedNativeCechNormalized
end CannasHarness.Chapter28ActualCrossMarkedNativeCechNormalized
