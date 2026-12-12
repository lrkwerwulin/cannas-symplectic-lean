import CannasHarness.Chapter28ActualNativeGaugeCornerDerivativeRecovery

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalCechHamiltonianCorrection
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

/-- Construct a genuine target symplectic correction from the
actual difference f02-f12 and retained phase ratio C02/C12.
It is the 01 transition on an ordinary open invariant original
window through the witnessed point. Composing the actual initial
original comparison with this correction gives the next original
comparison there, with a true common original source witness. -/
theorem exists_actualOriginalCechHamiltonianCorrection
    (hφ:φ.IsSymplectic ζ) (hν:IsMomentMap φ ζ ν)
    (hR₀:∀x:I₀⊕J₀,realIntegerLatticePoint (A₀.lattice x)=A₀.realBasis x)
    (hR₁:∀x:I₁⊕J₁,realIntegerLatticePoint (A₁.lattice x)=A₁.realBasis x)
    (hR₂:∀x:I₂⊕J₂,realIntegerLatticePoint (A₂.lattice x)=A₂.realBasis x)
    (x:P) (hx:x∈U) :
    let q := ν x
    let c₁ := ν (e₁ (1,0))
    let c₂ := ν (e₂ (1,0))
    ∃(g₁:G₁) (g₂:G₂) (S₁:Finset I₁) (S₂:Finset I₂)
      (p₁:ActualStockGaugeCornerPhysicalWitness S₁ A₁.realBasis c₁ (actualNativeMarkedTransition e₁ B₁ e₁) (ν∘e₁) g₁.down q)
      (p₂:ActualStockGaugeCornerPhysicalWitness S₂ A₂.realBasis c₂ (actualNativeMarkedTransition e₂ B₂ e₂) (ν∘e₂) g₂.down q)
      (Q O:Set V) (B:T),
      Convex ℝ Q ∧ (interior Q).Nonempty ∧ q∈Q ∧ Q⊆Y ∧ IsOpen O ∧ q∈O ∧
      let U' := U∩ν ⁻¹' O
      let f := fun v↦p₂.physicalScalar v-p₁.physicalScalar v
      let C := p₂.anchorPhase A₂.lattice/p₁.anchorPhase A₁.lattice
      let Z := (S.arrows i).source∩(S.arrows i) ⁻¹' U'
      IsOpen U' ∧ x∈U' ∧ MapsTo ν U' Q ∧
      ActualNativePhysicalSymplecticGauge φ ζ ν Q f C U' B ∧
      (∀y∈U', B y=φ.action
        ((p₂.anchorPhase A₂.lattice*actualStockPeriodExp (p₂.physicalAngle (ν y)))/
          (p₁.anchorPhase A₁.lattice*actualStockPeriodExp (p₁.physicalAngle (ν y)))) y) ∧
      EqOn B B₀ U' ∧ f q=0 ∧ actualPhysicalGaugeAngle Q f q=0 ∧ B x=φ.action C x ∧
      IsOpen Z ∧ Z⊆(S.arrows j).source ∧
      (∃z∈Z,(S.arrows i) z=x) ∧ EqOn (B∘S.arrows i) (S.arrows j) Z := by
  intro q c₁ c₂
  obtain ⟨g₀,g₁,g₂,S₀,S₁,S₂,p₀,p₁,p₂,Q₀,_,_,_,_,_,hCov₀,hPhase,hAngle₀,_,_⟩ :=
    exists_actualCrossMarkedNativeCechNormalized φ ζ ν A₀ A₁ A₂ S i j k hφ hν hR₀ hR₁ hR₂ x hx
  have hInv := actualOriginalMoment_invariant_of_abelian φ ζ ν hν
  have hChecked₀ := S.transition_checked i j
  have hChecked₁ := S.transition_checked j k
  have hChecked₂ := S.transition_checked i k
  obtain ⟨hOp,hSt,_,_,_⟩ := actualMarkedNativeCechWalkDomain_constraint φ ν A₀ A₁ A₂ B₀ B₁ B₂
    hChecked₀.action_source hChecked₁.action_source hChecked₂.action_source
  let projections := actualMarkedNativeCechWalk_attained_projections φ ν A₀ A₁ A₂ B₀ B₁ B₂ hChecked₀.physical_moment
  have sub₁ : Y⊆actualStockGaugePairMomentImage (actualNativeMarkedTransition e₁ B₁ e₁) (ν∘e₁) := by
    rw [actualOriginalGaugeChartWindow_momentImage e₁ B₁ ν]
    exact projections.2.1
  have sub₂ : Y⊆actualStockGaugePairMomentImage (actualNativeMarkedTransition e₂ B₂ e₂) (ν∘e₂) := by
    rw [actualOriginalGaugeChartWindow_momentImage e₂ B₂ ν]
    exact projections.2.2
  let D' := Q₀∩(p₁.domain∩p₂.domain)
  have nearq : ActualPhysicalRelativeNeighborhood Y q D' :=
    hCov₀.inter (((actualStockPhysicalWitness_relativeNeighborhood p₁).restrict sub₁).inter
      ((actualStockPhysicalWitness_relativeNeighborhood p₂).restrict sub₂))
  let c₀ := ν (e₀ (1,0))
  obtain ⟨ε,_,_,_,hQ,hi,hq,hY,hD₀,hDQ,hCov⟩ :=
    exists_actualMarkedCechWalkPhysicalCorner φ ν A₀ A₁ A₂ S i j k hInv g₀ S₀ c₀ q p₀
      (mem_image_of_mem ν hx) D' nearq
  let Q := actualStockPhysicalPotentialCorner S₀ A₀.realBasis c₀ q p₀.radius ε
  have hD₁ : Q⊆p₁.domain := fun _ hv↦(hDQ hv).2.1
  have hD₂ : Q⊆p₂.domain := fun _ hv↦(hDQ hv).2.2
  have hAngle := hAngle₀.mono (show Q⊆Q₀ from fun _ hv↦(hDQ hv).1)
  obtain ⟨O,hO,ho,ho',hx',hUQ,hG⟩ := exists_actualOriginalGaugeCorrectionWindow φ ν hν.smooth.continuous hInv
    U hOp hSt x hx Q hCov
  let U' := U∩ν ⁻¹' O
  let f := fun v↦p₂.physicalScalar v-p₁.physicalScalar v
  let C := p₂.anchorPhase A₂.lattice/p₁.anchorPhase A₁.lattice
  let Z := (S.arrows i).source∩(S.arrows i) ⁻¹' U'
  have hu := uniqueDiffOn_convex hQ hi
  have hf₁ := (actualStockGaugeCornerPhysicalWitness_scalar_contDiffOn p₁).mono hD₁
  have hf₂ := (actualStockGaugeCornerPhysicalWitness_scalar_contDiffOn p₂).mono hD₂
  have hf : ContDiffOn ℝ ∞ f Q := hf₂.sub hf₁
  obtain ⟨B,hB⟩ := exists_actualNativePhysicalSymplecticGauge φ ζ ν hφ hν Q hQ hi f hf C U' ho' hG hUQ
  have hA₁ (v:V) (hv:v∈Q) : actualPhysicalGaugeAngle Q p₁.physicalScalar v=p₁.physicalAngle v :=
    actualPhysicalGaugeAngle_of_hasFDerivWithinAt Q p₁.physicalScalar v (p₁.physicalAngle v) (hu v hv)
      (p₁.physicalScalar_hasFDerivWithinAt Q hD₁ v hv)
  have hA₂ (v:V) (hv:v∈Q) : actualPhysicalGaugeAngle Q p₂.physicalScalar v=p₂.physicalAngle v :=
    actualPhysicalGaugeAngle_of_hasFDerivWithinAt Q p₂.physicalScalar v (p₂.physicalAngle v) (hu v hv)
      (p₂.physicalScalar_hasFDerivWithinAt Q hD₂ v hv)
  have hAngleDiff (v:V) (hv:v∈Q) : actualPhysicalGaugeAngle Q f v=p₀.physicalAngle v := by
    rw [show f=(fun w↦p₂.physicalScalar w-p₁.physicalScalar w) from rfl,
      actualPhysicalGaugeAngle_sub Q p₂.physicalScalar p₁.physicalScalar v (hu v hv)
        (hf₂.differentiableOn (by simp) v hv) (hf₁.differentiableOn (by simp) v hv),
      hA₂ v hv,hA₁ v hv]
    have ha : p₂.physicalAngle v=p₁.physicalAngle v+p₀.physicalAngle v := hAngle hv
    rw [ha,add_comm,add_sub_cancel_right]
  have hC : C=p₀.anchorPhase A₀.lattice := by
    change p₂.anchorPhase A₂.lattice/p₁.anchorPhase A₁.lattice=p₀.anchorPhase A₀.lattice
    rw [hPhase, mul_comm (p₁.anchorPhase A₁.lattice), mul_div_cancel_right]
  have hr (y:P) (hy:y∈U') : B y=φ.action
      ((p₂.anchorPhase A₂.lattice*actualStockPeriodExp (p₂.physicalAngle (ν y)))/
        (p₁.anchorPhase A₁.lattice*actualStockPeriodExp (p₁.physicalAngle (ν y)))) y := by
    have hv : ν y∈Q := hUQ hy
    have h := actualNativePhysicalGaugeMap_sub_phase φ ν Q p₂.physicalScalar p₁.physicalScalar
      (p₂.anchorPhase A₂.lattice) (p₁.anchorPhase A₁.lattice) y (hu _ hv)
      (hf₂.differentiableOn (by simp) _ hv) (hf₁.differentiableOn (by simp) _ hv)
    have hB' := congrFun hB.forward y
    rw [hA₂ _ hv,hA₁ _ hv] at h
    exact hB'.trans h
  have hcEq : EqOn B B₀ U' := by
    intro y hy
    have hv : ν y∈Q := hUQ hy
    have hs := actualNativePhysicalGaugeMap_recovers_original φ ν hInv A₀ B₀
      hChecked₀.physical_moment hR₀ g₀ S₀ _ q p₀ Q hu hD₀ y hy.1.1 hv
    calc
      _ = actualNativePhysicalGaugeMap φ ν Q f C y := congrFun hB.forward y
      _ = actualNativePhysicalGaugeMap φ ν Q p₀.physicalScalar (p₀.anchorPhase A₀.lattice) y := by
        change φ.action (C*actualStockPeriodExp (actualPhysicalGaugeAngle Q f (ν y))) y=
          φ.action (p₀.anchorPhase A₀.lattice*actualStockPeriodExp (actualPhysicalGaugeAngle Q p₀.physicalScalar (ν y))) y
        rw [hC,hAngleDiff _ hv,
          actualPhysicalGaugeAngle_of_hasFDerivWithinAt Q p₀.physicalScalar (ν y) (p₀.physicalAngle (ν y)) (hu _ hv)
            (p₀.physicalScalar_hasFDerivWithinAt Q hD₀ _ hv)]
      _ = _ := hs
  have hqf : f q=0 := by change p₂.physicalScalar q-p₁.physicalScalar q=0; rw [p₂.physicalAnchor_zero.2,p₁.physicalAnchor_zero.2,sub_self]
  have ha0 : actualPhysicalGaugeAngle Q f q=0 := (hAngleDiff q hq).trans p₀.physicalAnchor_zero.1
  have hBx : B x=φ.action C x := by
    have h := congrFun hB.forward x
    change B x=φ.action (C*actualStockPeriodExp (actualPhysicalGaugeAngle Q f q)) x at h
    rwa [ha0,actualStockPeriodExp_zero,mul_one] at h
  have hzOp : IsOpen Z := (S.arrows i).contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
    (S.arrows i).open_source ho'
  have hzSub : Z⊆(S.arrows j).source := by
    intro z hz
    have hy :(S.arrows i) z∈U' := hz.2
    have hBY : (S.arrows i) z∈(B₀).source := hy.1.1.2.1
    have hV := (hChecked₀.source_iff _).mp hBY
    rw [(S.checked i).physical_moment _ hz.1] at hV
    exact ((S.checked j).source_iff z).mpr hV.2
  have hX : x∈(S.arrows i).target :=
    ((S.checked i).target_iff x).mpr (((hChecked₀.source_iff x).mp hx.1.2.1).1)
  have hz0 : ∃z∈Z,(S.arrows i) z=x := by
    let z := (S.arrows i).symm x
    have hL : (S.arrows i) z=x := (S.arrows i).right_inv hX
    exact ⟨z,⟨(S.arrows i).map_target hX,show (S.arrows i) z∈U' from hL.symm ▸ hx'⟩,hL⟩
  have hzComp : EqOn (B∘S.arrows i) (S.arrows j) Z := by
    intro z hz
    exact (hcEq (show (S.arrows i) z∈U' from hz.2)).trans
      (S.transition_at_shared_source i j z hz.1 (hzSub hz)).2
  exact ⟨g₁,g₂,S₁,S₂,p₁,p₂,Q,O,B,hQ,hi,hq,hY,hO,ho,ho',hx',hUQ,hB,
    hr,hcEq,hqf,ha0,hBx,hzOp,hzSub,hz0,hzComp⟩

#print axioms exists_actualOriginalCechHamiltonianCorrection
end CannasHarness.Chapter28ActualOriginalCechHamiltonianCorrection
