import CannasHarness.Chapter28ActualSymplecticComparisonGaugeClosed
import CannasHarness.Chapter28ActualGeneratingPotentialAngleRead
import CannasHarness.Chapter28ActualGeneratingPotentialSubcorner

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Metric Module ContinuousAlternatingMap
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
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
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualNamedJointSquaredRadius
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualOriginalSelfComparisonGaugeAction
open CannasHarness.Chapter28ActualGaugeCornerExteriorClosure
open CannasHarness.Chapter28ActualSymplecticComparisonGaugeClosed
open CannasHarness.Chapter28ActualClosedConvexRadialPotential
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualGeneratingPotentialAngleRead

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "X" => (L×(F×W))
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local notation "Y" => ActualMixedMomentCoordinates J
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

/-- The *literal* radial generating scalar in the actual signed
 physical moment coordinates, rather than a supplied function. -/
def actualStockCornerGeneratingPotential (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (p:Y S) (ℓ:Y S→Uᵃ) : Y S→ℝ :=
  actualClosedConvexRadialPotential (actualStockGaugeAngleForm S R ℓ) p

/-- Full centered-potential specification on the actual smaller
closed convex corner. In particular its derivative itself recovers
all period angles, and reconstructs the already existing gauge. -/
def ActualStockCornerGeneratingPotentialData
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c:V) (δ:T) (m:X→V)
    (k:actualStockGaugePairMomentImage δ m→P) (ν:V) (r ε:ℝ) (ℓ:Y S→Uᵃ) : Prop :=
  let p := actualStockMixedMomentEncode S R c ν
  let Rₘ := actualStockMixedMomentRead S R c
  let Yₘ := actualStockGaugePairMomentImage δ m
  let D₀ := actualGeneratingPotentialSubcorner S p r ε
  let α := actualStockGaugeAngleForm S R ℓ
  let f := actualStockCornerGeneratingPotential S R p ℓ
  p.2=0 ∧ p∈D₀ ∧ IsClosed D₀ ∧ Convex ℝ D₀ ∧ (interior D₀).Nonempty ∧
    MapsTo Rₘ D₀ Yₘ ∧ (∃O:Set V,IsOpen O ∧ ν∈O ∧ O∩Yₘ⊆Rₘ '' D₀) ∧
    ℓ p=0 ∧ ContDiffOn ℝ ∞ ℓ D₀ ∧ ContDiffOn ℝ ∞ f D₀ ∧ f p=0 ∧ fderivWithin ℝ f D₀ p=0 ∧
    (∀u∈D₀,HasFDerivWithinAt f (actualRadialOneFormCovector (α u)) D₀ u) ∧
    (∀u∈D₀,actualStockGaugePotentialSlope S R (fderivWithin ℝ f D₀ u)=ℓ u) ∧
    ∀u∈D₀,∀(hu:Rₘ u∈Yₘ)(h₀:ν∈Yₘ),
      k ⟨ν,h₀⟩*actualStockCornerPairPeriodExp (actualStockGaugePotentialSlope S R (fderivWithin ℝ f D₀ u))=
        k ⟨Rₘ u,hu⟩

/-- Integrate the already actually closed lift on a genuine smaller
closed convex corner, retaining the particular original gauge. -/
theorem actualStockCornerGeneratingPotential_ofClosedLift
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c:V) (δ:T) (m:X→V)
    (k:actualStockGaugePairMomentImage δ m→P) (ν:V)
    (h:ActualSymplecticStockCornerClosedLift S R c δ m k ν) :
    ∃r>0,∃ε>0,∃ℓ:Y S→Uᵃ,ActualStockCornerGeneratingPotentialData S R c δ m k ν r ε ℓ := by
  let p := actualStockMixedMomentEncode S R c ν
  let Rₘ := actualStockMixedMomentRead S R c
  let Yₘ := actualStockGaugePairMomentImage δ m
  obtain ⟨hZero,r,hr,ε,hε,hMap,hCover,ℓ,hℓ₀,hℓ,hRec,hα,hCl⟩ := h
  let Q := actualJointSquaredBox (ActualCollapsedIndex S) (closedBall p.1 r) r
  let U := ball p ε∩Q
  let D₀ := actualGeneratingPotentialSubcorner S p r ε
  let α := actualStockGaugeAngleForm S R ℓ
  let f := actualStockCornerGeneratingPotential S R p ℓ
  obtain ⟨hDCl,hDCv,hDInt,hDU,hp,hUn⟩ := actualGeneratingPotentialSubcorner_data S p r ε hr hε hZero
  obtain ⟨hαD,hClD⟩ := actualStockGaugeExteriorClosed_restrict U D₀ hDU hUn α hα hCl
  have hF : ContDiffOn ℝ ∞ f D₀ :=
    actualClosedConvexRadialPotential_smooth D₀ hDCl hDCv hDInt α hαD p hp
  have hDer (u:Y S) (hu:u∈D₀) : HasFDerivWithinAt f (actualRadialOneFormCovector (α u)) D₀ u :=
    actualClosedConvexRadialPotential_hasFDerivWithinAt D₀ hDCl hDCv hDInt α hαD hClD p u hp hu
  have hS₀ : fderivWithin ℝ f D₀ p=0 := by
    rw [(hDer p hp).fderivWithin (hUn p hp)]
    change actualRadialOneFormCovector (actualStockGaugeAngleFormOperator S R (ℓ p))=0
    rw [hℓ₀,_root_.map_zero,_root_.map_zero]
  have hSlope (u:Y S) (hu:u∈D₀) : actualStockGaugePotentialSlope S R (fderivWithin ℝ f D₀ u)=ℓ u := by
    rw [(hDer u hu).fderivWithin (hUn u hu)]
    exact actualStockGaugePotentialSlope_ofForm S R (ℓ u)
  refine ⟨r,hr,ε,hε,ℓ,hZero,hp,hDCl,hDCv,hDInt,?_,?_,hℓ₀,hℓ.mono hDU,hF,
    actualClosedConvexRadialPotential_center α p,hS₀,hDer,hSlope,?_⟩
  · exact hMap.mono_left hDU
  · exact actualGeneratingPotentialSubcorner_relativeCover S R c ν Yₘ r ε hε hCover
  · intro u hu hY h₀
    rw [hSlope u hu]
    exact hRec u (hDU hu) hY h₀

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₘ" => 𝓘(ℝ,E)

/-- The reconstructed angles from the true within derivative give
not only the existing downstairs pair gauge, but the exact action
formula for the original symplectic self-comparison on the domain
in that same marked chart. The constant anchor is kept explicitly. -/
theorem actualOriginalSymplecticSelfComparison_cornerGeneratingPotential
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ Vᵃ)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i) (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (b:PartialDiffeomorph Iₘ Iₘ M M ∞)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (hbμ:∀q∈b.source,μ (b q)=μ q)
    (hbη:∀q∈b.source,Form.pullback (b:M→M) η.form q=η.form q) :
    let δ := actualNativeMarkedTransition A.nativeChart b A.nativeChart
    let m := μ∘A.nativeChart
    let c := μ (A.nativeChart (1,0))
    let Yₘ := actualStockGaugePairMomentImage δ m
    ∀(g:actualStockGaugeOpen δ→P),ActualStockPairGauge δ g→
      ∀(k:Yₘ→P),ActualStockMomentGaugeDescends δ m g k→
      ∀(S:Finset I)(x:X)(hx:x∈δ.source),(∀i:I,i∈S↔x.2.2 i=0)→
      ∃r>0,∃ε>0,∃ℓ:Y S→Uᵃ,
        ActualStockCornerGeneratingPotentialData S R c δ m k (m x) r ε ℓ ∧
        let Eₘ := actualStockMixedMomentEncode S R c
        let p := Eₘ (m x)
        let D₀ := actualGeneratingPotentialSubcorner S p r ε
        let f := actualStockCornerGeneratingPotential S R p ℓ
        ∀y:actualStockGaugeOpen δ,Eₘ (m y.1)∈D₀→b (A.nativeChart y.1)=
          ψ.action (actualStockOverlapPairMark B (k ⟨m x,mem_image_of_mem m hx⟩)*
            actualStockPeriodExp (actualStockMarkedAngleVector R
              (actualStockGaugePotentialSlope S R (fderivWithin ℝ f D₀ (Eₘ (m y.1)))))) (A.nativeChart y.1) := by
  intro δ m c Yₘ g hg k hk S x hx hMask
  let Eₘ := actualStockMixedMomentEncode S R c
  let Rₘ := actualStockMixedMomentRead S R c
  let p := Eₘ (m x)
  have h := actualOriginalSymplecticSelfComparison_cornerClosedGauge ψ η μ hψ hμ B R hR H χ hMark A b hb hbμ hbη
    g hg k hk S x hx hMask
  obtain ⟨r,hr,ε,hε,ℓ,hData⟩ := actualStockCornerGeneratingPotential_ofClosedLift S R c δ m k (m x) h
  refine ⟨r,hr,ε,hε,ℓ,hData,?_⟩
  intro E₁ p₁ D₀ f y hy
  obtain ⟨_,_,_,_,_,hMap,_,_,_,_,_,_,_,_,hRec⟩ := hData
  have hVal : Rₘ (Eₘ (m y.1))=m y.1 := actualStockMixedMomentRead_encode S R c (m y.1)
  have hyₘ : Rₘ (Eₘ (m y.1))∈Yₘ := hMap hy
  have hY : (⟨Rₘ (Eₘ (m y.1)),hyₘ⟩:Yₘ)=actualStockGaugeMomentProjection δ m y := Subtype.ext hVal
  have hK := hRec (Eₘ (m y.1)) hy hyₘ (mem_image_of_mem m hx)
  rw [hY] at hK
  have hG := congrArg (actualStockOverlapPairMark B) hK
  rw [map_mul,actualStockMarkedAngleVector_periodExp B R hR] at hG
  have hOrig := actualOriginalSelfComparison_isPhysicalGauge ψ μ
    (actualOriginalMoment_invariant_of_abelian ψ η μ hμ) B R H χ hMark A b hbμ g hg k hk y
  exact hOrig.trans (congrArg (fun g:G↦ψ.action g (A.nativeChart y.1)) hG.symm)

#print axioms actualStockCornerGeneratingPotential_ofClosedLift
#print axioms actualOriginalSymplecticSelfComparison_cornerGeneratingPotential
end CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
