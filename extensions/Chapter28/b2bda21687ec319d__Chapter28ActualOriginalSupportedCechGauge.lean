import CannasHarness.Chapter28ActualOriginalCechHamiltonianCorrection
import CannasHarness.Chapter28ActualNativeSupportedPhysicalGauge
import CannasHarness.Chapter28ActualCompactMomentSaturation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalSupportedCechGauge
open CannasHarness.Chapter28ActualOriginalCechHamiltonianCorrection
open CannasHarness.Chapter28ActualNativeSupportedPhysicalGauge
open CannasHarness.Chapter28ActualCompactMomentSaturation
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
open CannasHarness.Chapter28ActualCrossMarkedNativeCechNormalized
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualNativeGaugeCornerDerivativeRecovery
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow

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

/-- Promote the true previously witnessed correction to a supported
gauge on the SAME entire original target. Compactness and one orbit
over the actual anchor are used to get an ambient window whose
whole inverse image lies in the true marked walk. -/
theorem exists_actualOriginalCechSupportedGauge [CompactSpace P]
    (hφ:φ.IsSymplectic ζ) (hν:IsMomentMap φ ζ ν)
    (hConv:Convex ℝ (range ν)) (hInt:(interior (range ν)).Nonempty)
    (hR₀:∀a:I₀⊕J₀,realIntegerLatticePoint (A₀.lattice a)=A₀.realBasis a)
    (hR₁:∀a:I₁⊕J₁,realIntegerLatticePoint (A₁.lattice a)=A₁.realBasis a)
    (hR₂:∀a:I₂⊕J₂,realIntegerLatticePoint (A₂.lattice a)=A₂.realBasis a)
    (x:P) (hx:x∈U) (hFiber:∀y:P,ν y=ν x→∃g:G,φ.action g x=y) :
    let q := ν x
    ∃(Q W:Set V) (f:V→ℝ) (C:G)
      (H:ActualNativeSupportedPhysicalGauge φ ζ ν (range ν) Q W f C q univ),
      IsOpen W ∧ q∈W ∧ ν ⁻¹' W⊆U ∧ EqOn H.gauge B₀ (ν ⁻¹' H.plateau) ∧
      H.gauge x=φ.action C x ∧ f q=0 := by
  intro q
  obtain ⟨_,_,_,_,p₁,p₂,Q,O,B,hQ,hQi,_,hY,_,_,hUo,hxU,hUQ,hB,_,hEq,hf0,_,hBx,_,_,_,_⟩ :=
    exists_actualOriginalCechHamiltonianCorrection φ ζ ν A₀ A₁ A₂ S i j k hφ hν hR₀ hR₁ hR₂ x hx
  let U' := U∩ν ⁻¹' O
  let f := fun v↦p₂.physicalScalar v-p₁.physicalScalar v
  let C := p₂.anchorPhase A₂.lattice/p₁.anchorPhase A₁.lattice
  have hF : ν ⁻¹' ({q}:Set V)⊆U' := by
    intro y hy
    obtain ⟨g,hg⟩ := hFiber y (mem_singleton_iff.mp hy)
    exact hg ▸ (hB.equivariant g x hxU).1
  obtain ⟨Wbase,hWbase,hqWbase,hWbaseU⟩ :=
    exists_actualMomentSaturatedOpenNeighborhood ν hν.smooth.continuous U' hUo q hF
  let hp := actualMarkedNativeCechWalk_attained_projections φ ν A₀ A₁ A₂ B₀ B₁ B₂
    (S.transition_checked i j).physical_moment
  have sub₁ : Y⊆actualStockGaugePairMomentImage (actualNativeMarkedTransition e₁ B₁ e₁) (ν∘e₁) := by
    rw [actualOriginalGaugeChartWindow_momentImage e₁ B₁ ν]
    exact hp.2.1
  have sub₂ : Y⊆actualStockGaugePairMomentImage (actualNativeMarkedTransition e₂ B₂ e₂) (ν∘e₂) := by
    rw [actualOriginalGaugeChartWindow_momentImage e₂ B₂ ν]
    exact hp.2.2
  obtain ⟨Wa,hWa,hqWa,hD₁⟩ := (actualStockPhysicalWitness_relativeNeighborhood p₁).restrict sub₁
  obtain ⟨Wb,hWb,hqWb,hD₂⟩ := (actualStockPhysicalWitness_relativeNeighborhood p₂).restrict sub₂
  let W := Wbase∩(Wa∩Wb)
  let Q' := Q∩W
  have ho : IsOpen W := hWbase.inter (hWa.inter hWb)
  have hqW : q∈W := ⟨hqWbase,hqWa,hqWb⟩
  have hPWQ : range ν∩W⊆Q' := by
    rintro v ⟨⟨y,rfl⟩,hy⟩
    exact ⟨hUQ (hWbaseU hy.1),hy⟩
  have hu : UniqueDiffOn ℝ Q' := (uniqueDiffOn_convex hQ hQi).inter ho
  have hf₁ := (actualStockGaugeCornerPhysicalWitness_scalar_contDiffOn p₁).mono
    (show Q'⊆p₁.domain from fun _ hy↦hD₁ ⟨hy.2.2.1,hY hy.1⟩)
  have hf₂ := (actualStockGaugeCornerPhysicalWitness_scalar_contDiffOn p₂).mono
    (show Q'⊆p₂.domain from fun _ hy↦hD₂ ⟨hy.2.2.2,hY hy.1⟩)
  have hf : ContDiffOn ℝ ∞ f Q' := hf₂.sub hf₁
  obtain ⟨H⟩ := exists_actualNativeSupportedPhysicalGauge φ ζ ν hφ hν (range ν) Q' W hConv hInt
    hu ho hPWQ f hf C q hqW univ isOpen_univ (fun _ _ _↦mem_univ _)
    (fun t _↦mem_range_self t)
  have hComp : EqOn H.gauge B₀ (ν ⁻¹' H.plateau) := by
    intro y hy
    have hv : ν y∈W := H.plateau_inside hy
    have hyU : y∈U' := hWbaseU hv.1
    have he : actualPhysicalGaugeAngle Q' f (ν y)=actualPhysicalGaugeAngle Q f (ν y) := by
      unfold actualPhysicalGaugeAngle
      rw [Function.comp_apply,Function.comp_apply,
        fderivWithin_inter (f:=f) (s:=Q) (ho.mem_nhds hv)]
    calc
      _ = actualNativePhysicalGaugeMap φ ν Q' f C y := H.agrees_on_plateau y (mem_univ _) hy
      _ = actualNativePhysicalGaugeMap φ ν Q f C y := by
        change φ.action (C*actualStockPeriodExp (actualPhysicalGaugeAngle Q' f (ν y))) y=
          φ.action (C*actualStockPeriodExp (actualPhysicalGaugeAngle Q f (ν y))) y
        rw [he]
      _ = B y := (congrFun hB.forward y).symm
      _ = _ := hEq hyU
  exact ⟨Q',W,f,C,H,ho,hqW,fun _ ht↦(hWbaseU ht.1).1,hComp,
    (hComp H.center_mem).trans ((hEq hxU).symm.trans hBx),hf0⟩

#print axioms exists_actualOriginalCechSupportedGauge
end CannasHarness.Chapter28ActualOriginalSupportedCechGauge
