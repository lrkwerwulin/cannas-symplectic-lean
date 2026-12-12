import CannasHarness.Chapter28ActualThreeMarkOriginalPhysicalGerms

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualThreeMarkCanonicalPhysicalGerm
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualOriginalWindowMeridianSection
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualStockPhysicalSubcornerNeighborhood
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualCrossMarkRelativeFreeDomain
open CannasHarness.Chapter28ActualOriginalCrossMarkGaugeAgreement
open CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
open CannasHarness.Chapter28ActualCrossMarkPhysicalAffineRemainder
open CannasHarness.Chapter28ActualThreeMarkPhysicalCorner
open CannasHarness.Chapter28ActualThreeMarkMomentOverlap
open CannasHarness.Chapter28ActualThreeMarkAffineGermCocycle
open CannasHarness.Chapter28ActualPhysicalAffineGerms
open CannasHarness.Chapter28ActualThreeMarkOriginalPhysicalGerms
open CannasHarness.Chapter28ActualStockTripleMomentImage

variable {I₀ J₀ I₁ J₁ I₂ J₂ N E M:Type}
  [Fintype I₀] [Fintype J₀] [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂] [Fintype N]
  [DecidableEq I₀] [DecidableEq I₁] [DecidableEq I₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "T" => PartialDiffeomorph Iₘ Iₘ M M ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local notation "D₀" => CircleProductModel J₀
local notation "L₀" => (J₀→Circle)
local notation "F₀" => (J₀→ℝ)
local notation "W₀" => (I₀→Complex)
local notation "X₀" => ActualGaugeStockSpace I₀ J₀
local instance angleAtlas₀ : ChartedSpace D₀ L₀ := standardCircleProductChartedSpace J₀
local instance stockAtlas₀ : ChartedSpace (D₀×(F₀×W₀)) X₀ := prodChartedSpace D₀ L₀ (F₀×W₀) (F₀×W₀)
local notation "D₁" => CircleProductModel J₁
local notation "L₁" => (J₁→Circle)
local notation "F₁" => (J₁→ℝ)
local notation "W₁" => (I₁→Complex)
local notation "X₁" => ActualGaugeStockSpace I₁ J₁
local instance angleAtlas₁ : ChartedSpace D₁ L₁ := standardCircleProductChartedSpace J₁
local instance stockAtlas₁ : ChartedSpace (D₁×(F₁×W₁)) X₁ := prodChartedSpace D₁ L₁ (F₁×W₁) (F₁×W₁)
local notation "D₂" => CircleProductModel J₂
local notation "L₂" => (J₂→Circle)
local notation "F₂" => (J₂→ℝ)
local notation "W₂" => (I₂→Complex)
local notation "X₂" => ActualGaugeStockSpace I₂ J₂
local instance angleAtlas₂ : ChartedSpace D₂ L₂ := standardCircleProductChartedSpace J₂
local instance stockAtlas₂ : ChartedSpace (D₂×(F₂×W₂)) X₂ := prodChartedSpace D₂ L₂ (F₂×W₂) (F₂×W₂)

variable
  (ψ:SmoothAction (CircleProductModel N) (N→Circle) E M) (μ:M→CircleProductModel N→L[ℝ]ℝ)
  (A₀:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ ψ μ)
  (A₁:ActualOriginalFullMarkedStockGaugeChart I₁ J₁ ψ μ)
  (A₂:ActualOriginalFullMarkedStockGaugeChart I₂ J₂ ψ μ)
  (b:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M M ∞)
local notation "e₀" => A₀.affine.nativeChart
local notation "e₁" => A₁.affine.nativeChart
local notation "e₂" => A₂.affine.nativeChart
local notation "U₀" => (actualOriginalGaugeChartWindow e₀ b)
local notation "U₁" => (actualOriginalGaugeChartWindow e₁ b)
local notation "U₂" => (actualOriginalGaugeChartWindow e₂ b)
local notation "Y₀₁" => (μ '' actualOriginalCrossMarkWindow e₀ e₁ b)
local notation "Y₁₂" => (μ '' actualOriginalCrossMarkWindow e₁ e₂ b)
local notation "Y₀₂" => (μ '' actualOriginalCrossMarkWindow e₀ e₂ b)
local notation "Y" => (μ '' (U₀∩(U₁∩U₂)))
local notation "G₀" => (ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e₀ b e₀) (μ∘e₀))
local notation "G₁" => (ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e₁ b e₁) (μ∘e₁))
local notation "G₂" => (ActualOriginalStockMomentGaugeArrow (actualNativeMarkedTransition e₂ b e₂) (μ∘e₂))

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- At every true common original point of the three marked
windows of the same original symplectic map, construct all three
actual normalized gauges and one shared physical affine germ.
The literal normalized representatives and their within derivatives
already agree there. No overlap from abstract moment ranges and
no previously chosen corner or gauge is assumed. -/
theorem exists_actualThreeMarkSameAnchorPhysicalAffineGerm
    (η:SymplecticForm E M) (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (hR₀:∀i:I₀⊕J₀,realIntegerLatticePoint (A₀.lattice i)=A₀.realBasis i)
    (hR₁:∀i:I₁⊕J₁,realIntegerLatticePoint (A₁.lattice i)=A₁.realBasis i)
    (hR₂:∀i:I₂⊕J₂,realIntegerLatticePoint (A₂.lattice i)=A₂.realBasis i)
    (hb:∀g:G,∀x∈b.source,ψ.action g x∈b.source ∧ b (ψ.action g x)=ψ.action g (b x))
    (hbμ:∀x∈b.source,μ (b x)=μ x)
    (hbη:∀x∈b.source,Form.pullback (b:M→M) η.form x=η.form x)
    (q:M) (hq:q∈U₀∩(U₁∩U₂)) :
    let ν := μ q
    let c₀ := μ (e₀ (1,0))
    let c₁ := μ (e₁ (1,0))
    let c₂ := μ (e₂ (1,0))
    ∃(g₀:G₀) (g₁:G₁) (g₂:G₂) (S₀:Finset I₀) (S₁:Finset I₁) (S₂:Finset I₂)
      (p₀:ActualStockGaugeCornerPhysicalWitness S₀ A₀.realBasis c₀
        (actualNativeMarkedTransition e₀ b e₀) (μ∘e₀) g₀.down ν)
      (p₁:ActualStockGaugeCornerPhysicalWitness S₁ A₁.realBasis c₁
        (actualNativeMarkedTransition e₁ b e₁) (μ∘e₁) g₁.down ν)
      (p₂:ActualStockGaugeCornerPhysicalWitness S₂ A₂.realBasis c₂
        (actualNativeMarkedTransition e₂ b e₂) (μ∘e₂) g₂.down ν)
      (Q:Set V),
      (∀i:I₀,i∈S₀↔((e₀).symm q).2.2 i=0) ∧ (∀i:I₁,i∈S₁↔((e₁).symm q).2.2 i=0) ∧
      (∀i:I₂,i∈S₂↔((e₂).symm q).2.2 i=0) ∧
      IsClosed Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty ∧ ν∈Q ∧ Q⊆Y ∧
      ActualPhysicalRelativeNeighborhood Y ν Q ∧
      ActualThreeMarkPhysicalAffineGermCocycle Y₀₁ Y₁₂ Y₀₂ Y Q ν p₀.physicalAngle p₁.physicalAngle p₂.physicalAngle
        p₀.physicalScalar p₁.physicalScalar p₂.physicalScalar
        (p₀.anchorPhase A₀.lattice) (p₁.anchorPhase A₁.lattice) (p₂.anchorPhase A₂.lattice) ∧
      EqOn p₀.physicalScalar p₁.physicalScalar Q ∧ EqOn p₁.physicalScalar p₂.physicalScalar Q ∧
      EqOn (fderivWithin ℝ p₀.physicalScalar Q) (fderivWithin ℝ p₁.physicalScalar Q) Q ∧
      EqOn (fderivWithin ℝ p₁.physicalScalar Q) (fderivWithin ℝ p₂.physicalScalar Q) Q := by
  intro ν c₀ c₁ c₂
  have hInv := actualOriginalMoment_invariant_of_abelian ψ η μ hμ
  obtain ⟨g₀⟩ := exists_actualOriginalStockMomentGaugeArrow ψ μ hInv ψ μ
    A₀.lattice A₀.realBasis A₀.isotropy A₀.characters A₀.mark A₀.affine A₀.affine b hb hbμ (fun _↦rfl)
  obtain ⟨g₁⟩ := exists_actualOriginalStockMomentGaugeArrow ψ μ hInv ψ μ
    A₁.lattice A₁.realBasis A₁.isotropy A₁.characters A₁.mark A₁.affine A₁.affine b hb hbμ (fun _↦rfl)
  obtain ⟨g₂⟩ := exists_actualOriginalStockMomentGaugeArrow ψ μ hInv ψ μ
    A₂.lattice A₂.realBasis A₂.isotropy A₂.characters A₂.mark A₂.affine A₂.affine b hb hbμ (fun _↦rfl)
  obtain ⟨S₀,hm₀,⟨p₀⟩⟩ := exists_actualOriginalGaugePhysicalWitness_at_point ψ η μ hψ hμ A₀ hR₀ b hb hbμ hbη q hq.1 g₀
  obtain ⟨S₁,hm₁,⟨p₁⟩⟩ := exists_actualOriginalGaugePhysicalWitness_at_point ψ η μ hψ hμ A₁ hR₁ b hb hbμ hbη q hq.2.1 g₁
  obtain ⟨S₂,hm₂,⟨p₂⟩⟩ := exists_actualOriginalGaugePhysicalWitness_at_point ψ η μ hψ hμ A₂ hR₂ b hb hbμ hbη q hq.2.2 g₂
  have hD₀ : Y⊆actualStockGaugePairMomentImage (actualNativeMarkedTransition e₀ b e₀) (μ∘e₀) := by
    rw [actualOriginalGaugeChartWindow_momentImage e₀ b μ]
    exact image_mono inter_subset_left
  have hD₁ : Y⊆actualStockGaugePairMomentImage (actualNativeMarkedTransition e₁ b e₁) (μ∘e₁) := by
    rw [actualOriginalGaugeChartWindow_momentImage e₁ b μ]
    exact image_mono (fun _ (hx: _∈U₀∩(U₁∩U₂))↦hx.2.1)
  have hD₂ : Y⊆actualStockGaugePairMomentImage (actualNativeMarkedTransition e₂ b e₂) (μ∘e₂) := by
    rw [actualOriginalGaugeChartWindow_momentImage e₂ b μ]
    exact image_mono (fun _ (hx: _∈U₀∩(U₁∩U₂))↦hx.2.2)
  have H := exists_actualThreeMarkOriginalPhysicalAffineGerm ψ μ A₀ A₁ A₂ b η hψ hμ hR₀ hR₁ hR₂ hb hbμ hbη
    g₀ g₁ g₂ S₀ S₁ S₂ c₀ c₁ c₂ ν ν ν p₀ p₁ p₂ q hq
    ((actualStockPhysicalWitness_relativeNeighborhood p₀).restrict hD₀)
    ((actualStockPhysicalWitness_relativeNeighborhood p₁).restrict hD₁)
    ((actualStockPhysicalWitness_relativeNeighborhood p₂).restrict hD₂)
  obtain ⟨Q,hCl,hCv,hInt,hQ,hY,_,_,_,hRel,hC,hS⟩ := H
  exact ⟨g₀,g₁,g₂,S₀,S₁,S₂,p₀,p₁,p₂,Q,hm₀,hm₁,hm₂,hCl,hCv,hInt,hQ,hY,hRel,hC,hS rfl rfl rfl⟩

#print axioms exists_actualThreeMarkSameAnchorPhysicalAffineGerm
end CannasHarness.Chapter28ActualThreeMarkCanonicalPhysicalGerm
