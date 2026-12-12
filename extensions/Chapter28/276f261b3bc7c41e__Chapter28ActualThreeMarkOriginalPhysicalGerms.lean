import CannasHarness.Chapter28ActualThreeMarkPhysicalCorner
import CannasHarness.Chapter28ActualThreeMarkAffineGermCocycle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualThreeMarkOriginalPhysicalGerms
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

omit [DecidableEq I₀] [DecidableEq I₁] [DecidableEq I₂] in
/-- These two pair domains each contain a witnessed comparison
inside the same first original window. Exact meridian transport
produces one actual simultaneous triple witness. -/
theorem actualOriginalThreeMarkedPairImages_exact
    (hInv:∀g:G,∀x:M,μ (ψ.action g x)=μ x)
    (hb:∀g:G,∀x∈b.source,ψ.action g x∈b.source ∧ b (ψ.action g x)=ψ.action g (b x)) :
    Y=Y₀₁∩Y₀₂ :=
  actualOriginalGaugeAttainedWindow_intersect_in_one_window ψ μ hInv A₀ b hb U₁ U₂
    (actualOriginalGaugeChartWindow_stable ψ μ A₁ b hb) (actualOriginalGaugeChartWindow_stable ψ μ A₂ b hb)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Independently anchored actual potentials determine one physical
affine germ on the genuine three-mark overlap of the same original
map. The necessary input on previously chosen corners is genuine
relative coverage at the actual common value, not membership
alone, and their anchors need not match. The comparison corner,
all three pairwise original phases and the three affine transitions
are constructed from the original data. -/
theorem exists_actualThreeMarkOriginalPhysicalAffineGerm
    (η:SymplecticForm E M) (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (hR₀:∀i:I₀⊕J₀,realIntegerLatticePoint (A₀.lattice i)=A₀.realBasis i)
    (hR₁:∀i:I₁⊕J₁,realIntegerLatticePoint (A₁.lattice i)=A₁.realBasis i)
    (hR₂:∀i:I₂⊕J₂,realIntegerLatticePoint (A₂.lattice i)=A₂.realBasis i)
    (hb:∀g:G,∀x∈b.source,ψ.action g x∈b.source ∧ b (ψ.action g x)=ψ.action g (b x))
    (hbμ:∀x∈b.source,μ (b x)=μ x)
    (hbη:∀x∈b.source,Form.pullback (b:M→M) η.form x=η.form x)
    (g₀:G₀) (g₁:G₁) (g₂:G₂)
    (S₀:Finset I₀) (S₁:Finset I₁) (S₂:Finset I₂) (c₀ c₁ c₂ ν₀ ν₁ ν₂:V)
    (p₀:ActualStockGaugeCornerPhysicalWitness S₀ A₀.realBasis c₀ (actualNativeMarkedTransition e₀ b e₀) (μ∘e₀) g₀.down ν₀)
    (p₁:ActualStockGaugeCornerPhysicalWitness S₁ A₁.realBasis c₁ (actualNativeMarkedTransition e₁ b e₁) (μ∘e₁) g₁.down ν₁)
    (p₂:ActualStockGaugeCornerPhysicalWitness S₂ A₂.realBasis c₂ (actualNativeMarkedTransition e₂ b e₂) (μ∘e₂) g₂.down ν₂)
    (q:M) (hq:q∈U₀∩(U₁∩U₂))
    (h₀:ActualPhysicalRelativeNeighborhood Y (μ q) p₀.domain)
    (h₁:ActualPhysicalRelativeNeighborhood Y (μ q) p₁.domain)
    (h₂:ActualPhysicalRelativeNeighborhood Y (μ q) p₂.domain) :
    ∃Q:Set V,IsClosed Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty ∧ μ q∈Q ∧
      Q⊆Y ∧ Q⊆p₀.domain ∧ Q⊆p₁.domain ∧ Q⊆p₂.domain ∧
      ActualPhysicalRelativeNeighborhood Y (μ q) Q ∧
      ActualThreeMarkPhysicalAffineGermCocycle Y₀₁ Y₁₂ Y₀₂ Y Q (μ q) p₀.physicalAngle p₁.physicalAngle p₂.physicalAngle
        p₀.physicalScalar p₁.physicalScalar p₂.physicalScalar
        (p₀.anchorPhase A₀.lattice) (p₁.anchorPhase A₁.lattice) (p₂.anchorPhase A₂.lattice) ∧
      (ν₀=μ q→ν₁=μ q→ν₂=μ q→
        EqOn p₀.physicalScalar p₁.physicalScalar Q ∧ EqOn p₁.physicalScalar p₂.physicalScalar Q ∧
        EqOn (fderivWithin ℝ p₀.physicalScalar Q) (fderivWithin ℝ p₁.physicalScalar Q) Q ∧
        EqOn (fderivWithin ℝ p₁.physicalScalar Q) (fderivWithin ℝ p₂.physicalScalar Q) Q) := by
  have hInv := actualOriginalMoment_invariant_of_abelian ψ η μ hμ
  have hμc : Continuous μ := hμ.smooth.continuous
  have hν : μ q∈Y := mem_image_of_mem μ hq
  have hG₀₁ := actualOriginalCrossMarkGaugeAgreement ψ μ hμc hInv A₀ A₁ b hb hbμ g₀ g₁
  have hG₁₂ := actualOriginalCrossMarkGaugeAgreement ψ μ hμc hInv A₁ A₂ b hb hbμ g₁ g₂
  have hG₀₂ := actualOriginalCrossMarkGaugeAgreement ψ μ hμc hInv A₀ A₂ b hb hbμ g₀ g₂
  obtain ⟨S,_,⟨p⟩⟩ := exists_actualOriginalGaugePhysicalWitness_at_point ψ η μ hψ hμ A₀ hR₀ b hb hbμ hbη q hq.1 g₀
  let D := p₀.domain∩(p₁.domain∩p₂.domain)
  obtain ⟨ε,_,_,hCl,hCv,hInt,hqr,hQY,_,hQD,hRel⟩ :=
    exists_actualThreeMarkPhysicalCorner ψ μ hInv A₀ A₁ A₂ b hb g₀ S (μ (e₀ (1,0))) (μ q) p hν D (h₀.inter (h₁.inter h₂))
  let Q := actualStockPhysicalPotentialCorner S A₀.realBasis (μ (e₀ (1,0))) (μ q) p.radius ε
  have d₀ : Q⊆p₀.domain := fun _ hx↦(hQD hx).1
  have d₁ : Q⊆p₁.domain := fun _ hx↦(hQD hx).2.1
  have d₂ : Q⊆p₂.domain := fun _ hx↦(hQD hx).2.2
  have s₀₁ : Y⊆Y₀₁ :=
    image_mono (fun _ (hx: _∈U₀∩(U₁∩U₂))↦show _∈U₀∩U₁ from ⟨hx.1,hx.2.1⟩)
  have s₁₂ : Y⊆Y₁₂ := image_mono inter_subset_right
  have s₀₂ : Y⊆Y₀₂ :=
    image_mono (fun _ (hx: _∈U₀∩(U₁∩U₂))↦show _∈U₀∩U₂ from ⟨hx.1,hx.2.2⟩)
  have H₀₁ := actualCrossMarkGaugePotential_physicalAffineDefect ψ μ A₀ A₁ b g₀ g₁ hG₀₁ hR₀ hR₁
    S₀ S₁ c₀ ν₀ c₁ ν₁ p₀ p₁ Q hCv hInt (hQY.trans s₀₁) d₀ d₁ (μ q) hqr
  have H₁₂ := actualCrossMarkGaugePotential_physicalAffineDefect ψ μ A₁ A₂ b g₁ g₂ hG₁₂ hR₁ hR₂
    S₁ S₂ c₁ ν₁ c₂ ν₂ p₁ p₂ Q hCv hInt (hQY.trans s₁₂) d₁ d₂ (μ q) hqr
  have H₀₂ := actualCrossMarkGaugePotential_physicalAffineDefect ψ μ A₀ A₂ b g₀ g₂ hG₀₂ hR₀ hR₂
    S₀ S₂ c₀ ν₀ c₂ ν₂ p₀ p₂ Q hCv hInt (hQY.trans s₀₂) d₀ d₂ (μ q) hqr
  obtain ⟨O₀,O₁,_,ho₀,ho₁,_,he₀,he₁,_⟩ := actualOriginalThreeGaugeWindows_ambientOpen ψ μ hInv A₀ A₁ A₂ b hb
  have C₀₁ : O₀∩Y₀₁=Y := actualMomentOpenCut_intermediate _ _ _ _ s₀₁ (image_mono inter_subset_left) he₀
  have C₁₂ : O₁∩Y₁₂=Y := actualMomentOpenCut_intermediate _ _ _ _ s₁₂ (image_mono inter_subset_left) he₁
  have C₀₂ : O₀∩Y₀₂=Y := actualMomentOpenCut_intermediate _ _ _ _ s₀₂ (image_mono inter_subset_left) he₀
  have hOut := actualThreeMarkPhysicalAffineGermCocycle_of_corner _ _ _ _ Q (μ q)
    p₀.physicalAngle p₁.physicalAngle p₂.physicalAngle p₀.physicalScalar p₁.physicalScalar p₂.physicalScalar
    (p₀.anchorPhase A₀.lattice) (p₁.anchorPhase A₁.lattice) (p₂.anchorPhase A₂.lattice)
    H₀₁.1 H₁₂.1 H₀₂.1 (hRel.from_openCut ho₀ C₀₁ hν)
    (hRel.from_openCut ho₁ C₁₂ hν) (hRel.from_openCut ho₀ C₀₂ hν) s₀₁ s₁₂
  refine ⟨Q,hCl,hCv,hInt,hqr,hQY,d₀,d₁,d₂,hRel,hOut,?_⟩
  intro a₀ a₁ a₂
  have eq₀₁ := H₀₁.2 (a₀.trans a₁.symm) (a₀.symm ▸ hqr)
  have eq₁₂ := H₁₂.2 (a₁.trans a₂.symm) (a₁.symm ▸ hqr)
  exact ⟨eq₀₁.2.1,eq₁₂.2.1,eq₀₁.2.2,eq₁₂.2.2⟩

#print axioms actualOriginalThreeMarkedPairImages_exact
#print axioms exists_actualThreeMarkOriginalPhysicalAffineGerm
end CannasHarness.Chapter28ActualThreeMarkOriginalPhysicalGerms
