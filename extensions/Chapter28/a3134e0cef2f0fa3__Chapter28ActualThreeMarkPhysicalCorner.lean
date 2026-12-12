import CannasHarness.Chapter28ActualCrossMarkSharedPhysicalCorner
import CannasHarness.Chapter28ActualThreeMarkMomentOverlap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualThreeMarkPhysicalCorner
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
open CannasHarness.Chapter28ActualGeneratingPotentialCommonCorner
open CannasHarness.Chapter28ActualStockPhysicalSubcornerNeighborhood
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualGaugeTrueOriginalChartWindow
open CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
open CannasHarness.Chapter28ActualThreeMarkMomentOverlap

variable {I₀ J₀ I₁ J₁ I₂ J₂ N E M:Type}
  [Fintype I₀] [Fintype J₀] [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂] [Fintype N]
  [DecidableEq I₀]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D₀" => CircleProductModel J₀
local notation "L₀" => (J₀→Circle)
local notation "F₀" => (J₀→ℝ)
local notation "W₀" => (I₀→Complex)
local notation "X₀" => ActualGaugeStockSpace I₀ J₀
local notation "I₀ₓ" => 𝓘(ℝ,D₀×(F₀×W₀))
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "T" => PartialDiffeomorph Iₘ Iₘ M M ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas₀ : ChartedSpace D₀ L₀ := standardCircleProductChartedSpace J₀
local instance stockAtlas₀ : ChartedSpace (D₀×(F₀×W₀)) X₀ := prodChartedSpace D₀ L₀ (F₀×W₀) (F₀×W₀)

/-- Each actual normalized physical potential has a relative
neighborhood of its own physical anchor on the literal one-sided
attained image. -/
theorem actualStockPhysicalWitness_relativeNeighborhood
    {S:Finset I₀} {R:Basis (I₀⊕J₀) ℝ (N→ℝ)} {c ν:V}
    {δ:PartialDiffeomorph I₀ₓ I₀ₓ X₀ X₀ ∞} {m:X₀→V}
    {k:actualStockGaugePairMomentImage δ m→(L₀×(I₀→Circle))}
    (p:ActualStockGaugeCornerPhysicalWitness S R c δ m k ν) :
    ActualPhysicalRelativeNeighborhood (actualStockGaugePairMomentImage δ m) ν p.domain := by
  obtain ⟨_,_,_,_,_,_,hCov,_,_,_,_,_,_,_,_⟩ := p.core
  obtain ⟨O,ho,hq,hRead⟩ := hCov
  refine ⟨O,ho,hq,?_⟩
  intro v hv
  obtain ⟨w,hw,he⟩ := hRead hv
  change actualStockMixedMomentEncode S R c v∈
    actualGeneratingPotentialSubcorner S (actualStockMixedMomentEncode S R c ν) p.radius p.epsilon
  rw [←he,actualStockMixedMomentEncode_read]
  exact hw

/-- One real witnessed three-mark overlap has a smaller literal
closed convex full-dimensional physical corner through its actual
physical point. It may be shrunk into any stated relative
neighborhood of that point, e.g. into three previously chosen
corner domains with independent anchors. -/
theorem exists_actualThreeMarkPhysicalCorner
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀g:G,∀x:M,μ (ψ.action g x)=μ x)
    (A₀:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ ψ μ)
    (A₁:ActualOriginalFullMarkedStockGaugeChart I₁ J₁ ψ μ)
    (A₂:ActualOriginalFullMarkedStockGaugeChart I₂ J₂ ψ μ) (b:T)
    (hb:∀g:G,∀x∈b.source,ψ.action g x∈b.source ∧ b (ψ.action g x)=ψ.action g (b x))
    (g₀:ActualOriginalStockMomentGaugeArrow
      (actualNativeMarkedTransition A₀.affine.nativeChart b A₀.affine.nativeChart) (μ∘A₀.affine.nativeChart))
    (S:Finset I₀) (c ν:V)
    (p:ActualStockGaugeCornerPhysicalWitness S A₀.realBasis c
      (actualNativeMarkedTransition A₀.affine.nativeChart b A₀.affine.nativeChart) (μ∘A₀.affine.nativeChart) g₀.down ν) :
    let U₀ := actualOriginalGaugeChartWindow A₀.affine.nativeChart b
    let U₁ := actualOriginalGaugeChartWindow A₁.affine.nativeChart b
    let U₂ := actualOriginalGaugeChartWindow A₂.affine.nativeChart b
    let Y := μ '' (U₀∩(U₁∩U₂))
    ∀(_:ν∈Y) (D:Set V) (_:ActualPhysicalRelativeNeighborhood Y ν D),
    ∃ε>0,ε≤p.epsilon ∧
      let Q := actualStockPhysicalPotentialCorner S A₀.realBasis c ν p.radius ε
      IsClosed Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty ∧ ν∈Q ∧
        Q⊆Y ∧ Q⊆p.domain ∧ Q⊆D ∧ ActualPhysicalRelativeNeighborhood Y ν Q := by
  intro U₀ U₁ U₂ Y hν D hD
  let e := A₀.affine.nativeChart
  let Y₀ := actualStockGaugePairMomentImage (actualNativeMarkedTransition e b e) (μ∘e)
  have heY := actualOriginalGaugeChartWindow_momentImage e b μ
  have hYY : Y⊆Y₀ := by
    change Y⊆actualStockGaugePairMomentImage (actualNativeMarkedTransition e b e) (μ∘e)
    rw [heY]
    exact image_mono inter_subset_left
  obtain ⟨O,_,_,ho,_,_,hO,_,_⟩ := actualOriginalThreeGaugeWindows_ambientOpen ψ μ hInv A₀ A₁ A₂ b hb
  have hcut : O∩Y₀=Y := by
    change O∩actualStockGaugePairMomentImage (actualNativeMarkedTransition e b e) (μ∘e)=Y
    rw [heY]
    exact hO
  have hqO : ν∈O := (show ν∈O∩Y₀ from hcut.symm ▸ hν).1
  obtain ⟨P,hp,hqP,hD⟩ := hD
  obtain ⟨ε,hε,hε',hIn⟩ := exists_actualStockPhysicalPotentialCorner_shrink_into S A₀.realBasis c ν
    p.radius p.epsilon p.epsilon_pos (O∩P) (ho.inter hp) ⟨hqO,hqP⟩
  let Q := actualStockPhysicalPotentialCorner S A₀.realBasis c ν p.radius ε
  obtain ⟨hz,_,_,_,_,_,hCov,_,_,_,_,_,_,_,_⟩ := p.core
  obtain ⟨hCl,hCv,hInt,hq,hImage,_⟩ := actualStockPhysicalPotentialCorner_data S A₀.realBasis c ν
    p.radius ε p.radius_pos hε hz
  have hD₀ : Q⊆p.domain :=
    fun _ hv↦actualGeneratingPotentialSubcorner_mono S (actualStockMixedMomentEncode S A₀.realBasis c ν)
      p.radius_pos.le le_rfl hε' hv
  have hYQ : Q⊆Y :=
    fun v hv↦hcut ▸ (show v∈O∩Y₀ from ⟨(hIn hv).1,p.domain_subset_attained (hD₀ hv)⟩)
  obtain ⟨L,hl,hqL,hQL⟩ := actualGeneratingPotentialSubcorner_relativeCover_resize S A₀.realBasis c ν Y₀ Y hYY
    p.radius p.epsilon p.radius ε p.radius_pos hε hz hCov
  have hRel : ActualPhysicalRelativeNeighborhood Y ν Q := by
    refine ⟨L,hl,hqL,?_⟩
    change L∩Y⊆actualStockPhysicalPotentialCorner S A₀.realBasis c ν p.radius ε
    rw [hImage]
    exact hQL
  exact ⟨ε,hε,hε',hCl,hCv,hInt,hq,hYQ,hD₀,fun _ hv↦hD ⟨(hIn hv).2,hYQ hv⟩,hRel⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Build the genuine one-sided corner of a precisely given
downstairs original gauge arrow at a true original source point,
down to the literal zero slots. -/
theorem exists_actualOriginalGaugePhysicalWitness_at_point
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (A:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ ψ μ)
    (hR:∀i:I₀⊕J₀,realIntegerLatticePoint (A.lattice i)=A.realBasis i)
    (b:T) (hb:∀g:G,∀x∈b.source,ψ.action g x∈b.source ∧ b (ψ.action g x)=ψ.action g (b x))
    (hbμ:∀x∈b.source,μ (b x)=μ x)
    (hbη:∀x∈b.source,Form.pullback (b:M→M) η.form x=η.form x)
    (q:M) (hq:q∈actualOriginalGaugeChartWindow A.affine.nativeChart b)
    (g:ActualOriginalStockMomentGaugeArrow
      (actualNativeMarkedTransition A.affine.nativeChart b A.affine.nativeChart) (μ∘A.affine.nativeChart)) :
    let e := A.affine.nativeChart
    let c := μ (e (1,0))
    ∃S:Finset I₀,
      (∀i:I₀,i∈S↔(e.symm q).2.2 i=0) ∧
      Nonempty (ActualStockGaugeCornerPhysicalWitness S A.realBasis c
        (actualNativeMarkedTransition e b e) (μ∘e) g.down (μ q)) := by
  classical
  intro e c
  let x := e.symm q
  let S : Finset I₀ := Finset.univ.filter fun i↦x.2.2 i=0
  have hMask (i:I₀) : i∈S↔x.2.2 i=0 := by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
  have hx := actualOriginalGaugeChartWindow_inverse_source e b q hq
  have he : μ (e x)=μ q := congrArg μ (e.right_inv hq.1)
  obtain ⟨r,hr,ε,hε,l,ha,_⟩ := actualOriginalSymplecticSelfComparison_cornerGeneratingPotential ψ η μ hψ hμ
    A.lattice A.realBasis hR A.isotropy A.characters A.mark A.affine b hb hbμ hbη
    g.native g.native_property g.down g.downstairs S x hx hMask
  change ActualStockCornerGeneratingPotentialData S A.realBasis c (actualNativeMarkedTransition e b e)
    (μ∘e) g.down (μ (e x)) r ε l at ha
  rw [he] at ha
  exact ⟨S,hMask,⟨⟨r,hr,ε,hε,l,ha⟩⟩⟩

#print axioms actualStockPhysicalWitness_relativeNeighborhood
#print axioms exists_actualThreeMarkPhysicalCorner
#print axioms exists_actualOriginalGaugePhysicalWitness_at_point
end CannasHarness.Chapter28ActualThreeMarkPhysicalCorner
