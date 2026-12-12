import CannasHarness.Chapter28ActualRepeatedComparisonDistinctAnchors

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric Module
open scoped ContDiff Manifold Topology
namespace RawActualRepeatedDistinctAnchorAffineDefect
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison
open CannasHarness.Chapter28ActualRepeatedComparisonGaugeTriangle
open CannasHarness.Chapter28ActualCornerPeriodDifference
open CannasHarness.Chapter28ActualDistinctAnchorAngleDefect
open CannasHarness.Chapter28ActualClosedCornerAffineGeneratingDefect
open CannasHarness.Chapter28ActualOriginalTriangleAffineRemainder
open CannasHarness.Chapter28ActualRepeatedComparisonDistinctAnchors

local notation "I" => Fin 2
local notation "J" => Fin 1
local notation "N" => Fin 3
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "ep" => (actualStockCornerPairPeriodExp : Uᵃ→((J→Circle)×(I→Circle)))

/-- Quarter-period shift between two actual scalar centers.
The original phase product holds, but the real defect is not
forced into the integral lattice by that product. -/
theorem raw_actualDistinctQuarterAnchor_nonintegral
    : let A : ℝ→Uᵃ := fun x _↦x
      let B : ℝ→Uᵃ := fun _↦0
      let C : ℝ→Uᵃ := fun x _↦x-1/4
      A 0=0 ∧ B 0=0 ∧ C (1/4)=0 ∧
      (∀u∈Icc (0:ℝ) 1,(C u-(B u+A u)) (Sum.inl (0:I))=-(1/4:ℝ)) ∧
      ¬(∀i:I⊕J,(C 0-(B 0+A 0)) i∈range (Int.cast:ℤ→ℝ)) := by
  intro A B C
  have hA : Continuous A := continuous_pi (fun _↦continuous_id)
  have hB : Continuous B := continuous_const
  have hC : Continuous C := continuous_pi (fun _↦continuous_id.sub continuous_const)
  let v : Uᵃ := fun _↦1/4
  have hComp (u:ℝ) (_hu:u∈Icc (0:ℝ) 1) : ep v*ep (C u)=(1*1)*ep (B u+A u) := by
    rw [←actualStockCornerPairPeriodExp_add]
    change ep (v+C u)=(1*1)*ep (0+A u)
    rw [one_mul,one_mul,zero_add]
    apply congrArg ep
    funext i
    change 1/4+(u-1/4)=u
    ring
  obtain ⟨_,hE⟩ := actualStockDistinctAnchorAngleDefect_constant (Icc (0:ℝ) 1) isPreconnected_Icc
    0 ⟨le_rfl,zero_le_one⟩ A B C hA.continuousOn hB.continuousOn hC.continuousOn (1) (1) (ep v) hComp
  refine ⟨rfl,rfl,funext (fun _↦sub_self _),?_,?_⟩
  · intro u hu
    have h := congrFun (hE hu) (Sum.inl (0:I))
    change (C u-(B u+A u)) (Sum.inl (0:I))=0-1/4-(0+0) at h
    simpa only [zero_add,sub_zero,zero_sub] using h
  · intro hZ
    obtain ⟨m,hm⟩ := hZ (Sum.inl (0:I))
    change (m:ℝ)=0-1/4-(0+0) at hm
    have hL : (-1:ℤ)<m := by exact_mod_cast (show (-1:ℝ)<(m:ℝ) by linarith only [hm])
    have hU : m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith only [hm])
    omega

variable {E F M P:Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph I₀ I₁ M P ∞
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "Fʸ" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "X" => (L×(Fʸ×W))
local notation "Iₓ" => 𝓘(ℝ,D×(Fʸ×W))
local notation "Y" => ActualMixedMomentCoordinates J
local notation "pot" => actualStockCornerGeneratingPotential
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(Fʸ×W)) X := prodChartedSpace D L (Fʸ×W) (Fʸ×W)

/-- Raw original three-window comparison, two collapsed slots at
each of three independent reference points, and literal physical
moment pairing of the nonnormalized scalar defect on the exact
same common corner. No gauge, phase product or affine map is input. -/
theorem raw_actualTwoCollapsedDistinctAnchors_physicalAffineRemainder
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (φ:SmoothAction Dɢ G F P) (ζ:SymplecticForm F P) (ν:P→V)
    (hφ:φ.IsSymplectic ζ) (hν:IsMomentMap φ ζ ν)
    (O₀ O₁ O₂:Set V) (e₀ e₁ e₂:T)
    (h₀:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₀ e₀)
    (h₁:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₁ e₁)
    (h₂:ActualNativeSaturatedComparison ψ.action φ.action μ ν η.form ζ.form O₂ e₂)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i) (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart Fʸ B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 φ ν)
    (x₀₁ x₁₂ x₀₂:X)
    (hx₀₁:x₀₁∈(actualNativeMarkedTransition A.nativeChart (actualRepeatedNativeComparison e₀ e₁) A.nativeChart).source)
    (hx₁₂:x₁₂∈(actualNativeMarkedTransition A.nativeChart (actualRepeatedNativeComparison e₁ e₂) A.nativeChart).source)
    (hx₀₂:x₀₂∈(actualNativeMarkedTransition A.nativeChart (actualRepeatedNativeComparison e₀ e₂) A.nativeChart).source)
    (hZ₀₁:∀i:I,x₀₁.2.2 i=0) (hZ₁₂:∀i:I,x₁₂.2.2 i=0) (hZ₀₂:∀i:I,x₀₂.2.2 i=0) :
    let S : Finset I := Finset.univ
    let c := ν (A.nativeChart (1,0))
    let m := ν∘A.nativeChart
    let Eₘ := actualStockMixedMomentEncode S R c
    let Rₘ := actualStockMixedMomentRead S R c
    ∃r₀₁ ε₀₁ r₁₂ ε₁₂ r₀₂ ε₀₂:ℝ,∃a b w:Y S→Uᵃ,
      let K := actualStockDistinctAnchorCommonCorner S R c (m x₀₁) (m x₁₂) (m x₀₂) r₀₁ ε₀₁ r₁₂ ε₁₂ r₀₂ ε₀₂
      let U := ν '' actualRepeatedComparisonTripleChartDomain ν O₀ O₁ O₂ e₀ e₁ e₂ A.nativeChart
      let defect := fun u↦pot S R (Eₘ (m x₀₂)) w u-(pot S R (Eₘ (m x₁₂)) b u+pot S R (Eₘ (m x₀₁)) a u)
      (interior K).Nonempty→∀q∈K,
        Rₘ '' K=U∩Eₘ ⁻¹' K ∧
        EqOn defect (fun u↦defect q+(Rₘ u-Rₘ q) (actualStockMarkedAngleTangent R (w q-(b q+a q)))) K ∧
        EqOn (fderivWithin ℝ defect K) (fun _↦actualStockGaugeAngleOneFormOperator S R (w q-(b q+a q))) K := by
  intro S c m Eₘ Rₘ
  obtain ⟨hU,g,hG⟩ := exists_actualRepeatedComparison_distinctAnchorsOriginalPotentials ψ η μ φ ζ ν hφ hν
    O₀ O₁ O₂ e₀ e₁ e₂ h₀ h₁ h₂ B R hR H χ hMark A
  have hS := hG S x₀₁ x₁₂ x₀₂ hx₀₁ hx₁₂ hx₀₂
    (fun i↦⟨fun _↦hZ₀₁ i,fun _↦Finset.mem_univ i⟩)
    (fun i↦⟨fun _↦hZ₁₂ i,fun _↦Finset.mem_univ i⟩)
    (fun i↦⟨fun _↦hZ₀₂ i,fun _↦Finset.mem_univ i⟩)
  obtain ⟨r₀₁,_,ε₀₁,_,r₁₂,_,ε₁₂,_,r₀₂,_,ε₀₂,_,a,b,w,_,_,_,hA⟩ := hS
  refine ⟨r₀₁,ε₀₁,r₁₂,ε₁₂,r₀₂,ε₀₂,a,b,w,?_⟩
  intro K U defect hIn q hq
  obtain ⟨_,_,_,hFoot,_,_,_,_,_,_,_,hDer,_,hPhys,_⟩ := hA hIn q hq
  rw [hU] at hFoot
  exact ⟨hFoot,hPhys,hDer⟩

#print axioms raw_actualDistinctQuarterAnchor_nonintegral
#print axioms raw_actualTwoCollapsedDistinctAnchors_physicalAffineRemainder
end RawActualRepeatedDistinctAnchorAffineDefect
