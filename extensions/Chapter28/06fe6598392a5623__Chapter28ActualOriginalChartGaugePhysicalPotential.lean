import CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "V" => (CircleProductModel N→L[ℝ]ℝ)
local notation "G" => (N→Circle)
local notation "Rᵖ" => (N→ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "X" => (L×(F×W))
local notation "Y" => ActualMixedMomentCoordinates J
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

/-- Retain the existing actual corner potential of this very
downstairs arrow, including its checked signed corner data. -/
structure ActualStockGaugeCornerPhysicalWitness
    (S:Finset I) (R:Basis (I⊕J) ℝ Rᵖ) (c:V) (δ:T) (m:X→V)
    (k:actualStockGaugePairMomentImage δ m→(L×C)) (ν:V) where
  radius : ℝ
  radius_pos : 0<radius
  epsilon : ℝ
  epsilon_pos : 0<epsilon
  angles : Y S→Uᵃ
  core : ActualStockCornerGeneratingPotentialData S R c δ m k ν radius epsilon angles


variable {S:Finset I} {R:Basis (I⊕J) ℝ (N→ℝ)} {c ν:CircleProductModel N→L[ℝ]ℝ}
  {δ:PartialDiffeomorph
    𝓘(ℝ,CircleProductModel J×((J→ℝ)×(I→Complex))) 𝓘(ℝ,CircleProductModel J×((J→ℝ)×(I→Complex)))
    ((J→Circle)×((J→ℝ)×(I→Complex))) ((J→Circle)×((J→ℝ)×(I→Complex))) ∞}
  {m:((J→Circle)×((J→ℝ)×(I→Complex)))→CircleProductModel N→L[ℝ]ℝ}
  {k:actualStockGaugePairMomentImage δ m→((J→Circle)×(I→Circle))}
local notation "P₀" => ActualStockGaugeCornerPhysicalWitness S R c δ m k ν

def ActualStockGaugeCornerPhysicalWitness.domain (p:P₀) : Set V :=
  actualStockMixedMomentEncode S R c ⁻¹'
    actualGeneratingPotentialSubcorner S (actualStockMixedMomentEncode S R c ν) p.radius p.epsilon

def ActualStockGaugeCornerPhysicalWitness.physicalAngle (p:P₀) : V→Rᵖ :=
  actualStockMarkedAngleVector R∘p.angles∘actualStockMixedMomentEncode S R c

def ActualStockGaugeCornerPhysicalWitness.physicalScalar (p:P₀) : V→ℝ :=
  actualOriginalPhysicalGeneratingPotential S R c ν p.angles

theorem ActualStockGaugeCornerPhysicalWitness.domain_subset_attained (p:P₀) : p.domain⊆actualStockGaugePairMomentImage δ m := by
  obtain ⟨_,_,_,_,_,hMap,_,_,_,_,_,_,_,_,_⟩ := p.core
  intro v hv
  have h := hMap hv
  rwa [actualStockMixedMomentRead_encode] at h

theorem ActualStockGaugeCornerPhysicalWitness.anchor_mem_domain (p:P₀) : ν∈p.domain := by
  obtain ⟨_,h,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := p.core
  exact h

def ActualStockGaugeCornerPhysicalWitness.anchorPhase (p:P₀) (B:Basis (I⊕J) ℤ (N→ℤ)) : G :=
  actualStockOverlapPairMark B (k ⟨ν,p.domain_subset_attained p.anchor_mem_domain⟩)

theorem ActualStockGaugeCornerPhysicalWitness.physicalAnchor_zero (p:P₀) :
    p.physicalAngle ν=0 ∧ p.physicalScalar ν=0 := by
  obtain ⟨_,_,_,_,_,_,_,h₁,_,_,h₂,_,_,_,_⟩ := p.core
  constructor
  · change actualStockMarkedAngleVector R (p.angles (actualStockMixedMomentEncode S R c ν))=0
    rw [h₁,map_zero]
  · exact h₂

theorem ActualStockGaugeCornerPhysicalWitness.physicalAngle_continuousOn (p:P₀) : ContinuousOn p.physicalAngle p.domain := by
  obtain ⟨_,_,_,_,_,_,_,_,h,_,_,_,_,_,_⟩ := p.core
  exact (actualStockMarkedAngleVector R).continuous.comp_continuousOn
    (h.continuousOn.comp (actualStockMixedMomentEncode_continuous S R c).continuousOn (fun _ hv↦hv))

/-- Recover this same original G phase in physical period-one
coordinates, keeping this arrow's actual anchor phase. -/
theorem ActualStockGaugeCornerPhysicalWitness.physicalPhase_reconstruct (p:P₀) (B:Basis (I⊕J) ℤ (N→ℤ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (v:V) (hv:v∈p.domain) (hAtt:v∈actualStockGaugePairMomentImage δ m) :
    p.anchorPhase B*actualStockPeriodExp (p.physicalAngle v)=actualStockOverlapPairMark B (k ⟨v,hAtt⟩) := by
  obtain ⟨_,_,_,_,_,hMap,_,_,_,_,_,_,_,hSlope,hRec⟩ := p.core
  let Eₘ := actualStockMixedMomentEncode S R c
  let Rₘ := actualStockMixedMomentRead S R c
  have hV : Rₘ (Eₘ v)∈actualStockGaugePairMomentImage δ m := hMap hv
  have hSub : (⟨Rₘ (Eₘ v),hV⟩:actualStockGaugePairMomentImage δ m)=⟨v,hAtt⟩ :=
    Subtype.ext (actualStockMixedMomentRead_encode S R c v)
  have h := hRec (Eₘ v) hv hV (p.domain_subset_attained p.anchor_mem_domain)
  rw [hSlope (Eₘ v) hv] at h
  change k ⟨ν,p.domain_subset_attained p.anchor_mem_domain⟩*actualStockCornerPairPeriodExp (p.angles (Eₘ v))=
    k ⟨Rₘ (Eₘ v),hV⟩ at h
  rw [hSub] at h
  have hg := congrArg (actualStockOverlapPairMark B) h
  rw [map_mul,actualStockMarkedAngleVector_periodExp B R hR] at hg
  exact hg

/-- Transport the actual already obtained within derivative on
the literal corner to one shared physical moment domain. -/
theorem ActualStockGaugeCornerPhysicalWitness.physicalScalar_hasFDerivWithinAt (p:P₀)
    (K:Set V) (hK:K⊆p.domain) (v:V) (hv:v∈K) :
    HasFDerivWithinAt p.physicalScalar (actualOriginalPhysicalAngleCovector (p.physicalAngle v)) K v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hD,_,_⟩ := p.core
  exact actualOriginalPhysicalGeneratingPotential_hasFDerivWithinAt S R c ν p.angles
    _ K (fun _ hu↦hK hu) hD v hv

#print axioms ActualStockGaugeCornerPhysicalWitness.domain_subset_attained
#print axioms ActualStockGaugeCornerPhysicalWitness.anchor_mem_domain
#print axioms ActualStockGaugeCornerPhysicalWitness.physicalAnchor_zero
#print axioms ActualStockGaugeCornerPhysicalWitness.physicalAngle_continuousOn
#print axioms ActualStockGaugeCornerPhysicalWitness.physicalPhase_reconstruct
#print axioms ActualStockGaugeCornerPhysicalWitness.physicalScalar_hasFDerivWithinAt
end CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
