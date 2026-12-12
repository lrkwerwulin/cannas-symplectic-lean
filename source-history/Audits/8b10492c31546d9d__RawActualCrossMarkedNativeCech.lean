import CannasHarness.Chapter28ActualCrossMarkedNativeCechNormalized

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace RawActualCrossMarkedNativeCech
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualThreeMarkMomentOverlap
open CannasHarness.Chapter28ActualMarkedNativeCechWalkDomain
open CannasHarness.Chapter28ActualCrossMarkedNativeCechPhases
open CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
open CannasHarness.Chapter28ActualCrossMarkedNativeCechPhysicalCorner
open CannasHarness.Chapter28ActualCrossMarkedNativeCechNormalized

local notation "I₀" => Fin 1
local notation "I₁" => Fin 2
local notation "I₂" => Fin 3
local notation "J₀" => Fin 2
local notation "J₁" => Fin 1
local notation "J₂" => Fin 0
local notation "N" => Fin 3
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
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

variable {E F M P:Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P]

/-- The middle edge is read on the literal first image, with
three independent marked active ranks and real preserved period
constants. No gauge, common corner, anchors, or composition law
is supplied. -/
theorem raw_actualCrossMarkedNativeCech_from_original_walk
    (a:G→M→M) (Ω:Form E M 2) (μ:M→V)
    (φ:SmoothAction Dɢ G F P) (ζ:SymplecticForm F P) (ν:P→V)
    (hφ:φ.IsSymplectic ζ) (hν:IsMomentMap φ ζ ν)
    (S:ActualNativeComparisonAtlas (Fin 3) a φ.action μ ν Ω ζ.form)
    (A₀:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ φ ν)
    (A₁:ActualOriginalFullMarkedStockGaugeChart I₁ J₁ φ ν)
    (A₂:ActualOriginalFullMarkedStockGaugeChart I₂ J₂ φ ν)
    (hR₀:∀i:I₀⊕J₀,realIntegerLatticePoint (A₀.lattice i)=A₀.realBasis i)
    (hR₁:∀i:I₁⊕J₁,realIntegerLatticePoint (A₁.lattice i)=A₁.realBasis i)
    (hR₂:∀i:I₂⊕J₂,realIntegerLatticePoint (A₂.lattice i)=A₂.realBasis i)
    (x:P) (hx:x∈actualMarkedNativeCechWalkDomain A₀.affine.nativeChart A₁.affine.nativeChart A₂.affine.nativeChart
      (S.transition 0 1) (S.transition 1 2) (S.transition 0 2)) :
    let B₀ := S.transition 0 1
    let B₁ := S.transition 1 2
    let B₂ := S.transition 0 2
    let U := actualMarkedNativeCechWalkDomain A₀.affine.nativeChart A₁.affine.nativeChart A₂.affine.nativeChart B₀ B₁ B₂
    ∃(Q:Set V) (C₀ C₁ C₂:G) (f₀ f₁ f₂:V→ℝ),
      (interior Q).Nonempty ∧ ν x∈Q ∧ Q⊆ν '' U ∧ ActualPhysicalRelativeNeighborhood (ν '' U) (ν x) Q ∧
      B₀ x=φ.action C₀ x ∧ B₁ (B₀ x)=φ.action C₁ (B₀ x) ∧ B₂ x=φ.action C₂ x ∧ C₂=C₁*C₀ ∧
      EqOn f₂ (fun v↦f₁ v+f₀ v) Q ∧
      EqOn (fderivWithin ℝ f₂ Q) (fderivWithin ℝ (fun v↦f₁ v+f₀ v) Q) Q := by
  intro B₀ B₁ B₂ U
  obtain ⟨g₀,g₁,g₂,S₀,S₁,S₂,p₀,p₁,p₂,Q,_,_,hi,hq,hY,hCov,hC,_,hF,hD⟩ :=
    exists_actualCrossMarkedNativeCechNormalized φ ζ ν A₀ A₁ A₂ S 0 1 2 hφ hν hR₀ hR₁ hR₂ x hx
  have hInv := actualOriginalMoment_invariant_of_abelian φ ζ ν hν
  have hp := actualCrossMarkedNativeCechPhase φ ν A₀ A₁ A₂ S 0 1 2 hν.smooth.continuous hInv g₀ g₁ g₂
  let Y := ν '' U
  let u:Y := ⟨ν x,mem_image_of_mem ν hx⟩
  let t := actualMarkedNativeCechWalk_attained_projections φ ν A₀ A₁ A₂ B₀ B₁ B₂ (S.transition_checked 0 1).physical_moment
  have h₀ := actualMarkedNativeCechEdgePhase_reconstruct ν A₀.affine.nativeChart B₀ A₀.lattice A₀.realBasis hR₀
    g₀ S₀ _ (ν x) p₀ Y t.1 u p₀.anchor_mem_domain
  have h₁ := actualMarkedNativeCechEdgePhase_reconstruct ν A₁.affine.nativeChart B₁ A₁.lattice A₁.realBasis hR₁
    g₁ S₁ _ (ν x) p₁ Y t.2.1 u p₁.anchor_mem_domain
  have h₂ := actualMarkedNativeCechEdgePhase_reconstruct ν A₂.affine.nativeChart B₂ A₂.lattice A₂.realBasis hR₂
    g₂ S₂ _ (ν x) p₂ Y t.2.2 u p₂.anchor_mem_domain
  change p₀.anchorPhase A₀.lattice*actualStockPeriodExp (p₀.physicalAngle (ν x))=_ at h₀
  change p₁.anchorPhase A₁.lattice*actualStockPeriodExp (p₁.physicalAngle (ν x))=_ at h₁
  change p₂.anchorPhase A₂.lattice*actualStockPeriodExp (p₂.physicalAngle (ν x))=_ at h₂
  rw [p₀.physicalAnchor_zero.1,actualStockPeriodExp_zero,mul_one] at h₀
  rw [p₁.physicalAnchor_zero.1,actualStockPeriodExp_zero,mul_one] at h₁
  rw [p₂.physicalAnchor_zero.1,actualStockPeriodExp_zero,mul_one] at h₂
  exact ⟨Q,p₀.anchorPhase A₀.lattice,p₁.anchorPhase A₁.lattice,p₂.anchorPhase A₂.lattice,
    p₀.physicalScalar,p₁.physicalScalar,p₂.physicalScalar,hi,hq,hY,hCov,
    (hp.first_action ⟨x,hx⟩).trans (congrArg (fun C:G↦φ.action C x) h₀.symm),
    (hp.middle_action ⟨x,hx⟩).trans (congrArg (fun C:G↦φ.action C (B₀ x)) h₁.symm),
    (hp.direct_action ⟨x,hx⟩).trans (congrArg (fun C:G↦φ.action C x) h₂.symm),hC,hF,hD⟩

#print axioms raw_actualCrossMarkedNativeCech_from_original_walk
end RawActualCrossMarkedNativeCech
