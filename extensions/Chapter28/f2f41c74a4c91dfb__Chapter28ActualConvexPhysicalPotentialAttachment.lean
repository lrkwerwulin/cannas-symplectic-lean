import CannasHarness.Chapter28ActualOriginalOverlappingPotentialAttachment
import CannasHarness.Chapter28ActualStockCenteredFreeOverlap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualConvexPhysicalPotentialAttachment
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition
open CannasHarness.Chapter28ActualNativeJoinedPhysicalPotential
open CannasHarness.Chapter28ActualOriginalOverlappingPotentialAttachment
open CannasHarness.Chapter28ActualConvexPhysicalCutTopology
open CannasHarness.Chapter28ActualReachedPhysicalSeam
open CannasHarness.Chapter28ActualStockCenteredFreeOverlap

variable {N E F M P : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- Actual attachment over two overlapping chosen convex cuts:
there is no supplied dense set, free point, preconnected overlap
or compact seam carrier. The checked original centred charts
supply free actual points on the literal interior; convexity and
openness give their density at the original seam. The closure
condition is for the entire attached seam; the centred-chart and
original fibre-connectedness inputs remain explicit. -/
theorem exists_actualConvexPhysicalPotentialAttachment
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2} {L R : Set V}
    (e f : T) (he : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (hf : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form R f)
    (U₀ U₁ : Set V) (ho₀ : IsOpen U₀) (ho₁ : IsOpen U₁)
    (hCv₀ : Convex ℝ U₀) (hCv₁ : Convex ℝ U₁)
    (hOverlap : (range ν ∩ (U₀ ∩ U₁)).Nonempty)
    (hW : range ν ∩ (U₀ ∩ U₁) ⊆ L ∩ R)
    (hCl : closure (range ν ∩ (L ∩ R)) ⊆ U₀ ∪ U₁)
    (hChart : ∀ y ∈ e.target ∩ f.target, ν y ∈ interior (range ν) ∩ (U₀ ∩ U₁) →
      ActualStockCenteredWitness φ ν y)
    (hConn : ∀ v ∈ interior (range ν) ∩ (U₀ ∩ U₁), IsPreconnected (ν ⁻¹' ({v} : Set V)))
    (f₀ f₁ : V → ℝ) (C₀ C₁ : G)
    (hf₀ : ContDiffOn ℝ ∞ f₀ (range ν ∩ U₀)) (hf₁ : ContDiffOn ℝ ∞ f₁ (range ν ∩ U₁))
    (hMove₀ : EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ U₀) f₀ C₀ ∘ e) f
      ((e.source ∩ f.source) ∩ μ ⁻¹' U₀))
    (hMove₁ : EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ U₁) f₁ C₁ ∘ e) f
      ((e.source ∩ f.source) ∩ μ ⁻¹' U₁)) :
    ∃ (q : V) (K : Set V)
      (H : ActualNativeJoinedPhysicalPotential φ ζ ν U₀ U₁ K f₀ f₁ C₀ C₁ q) (g : T),
      q ∈ range ν ∩ (U₀ ∩ U₁) ∧ (∃ x ∈ e.source ∩ f.source, μ x = q) ∧
      IsCompact K ∧ MapsTo μ (e.source ∩ f.source) K ∧ K ⊆ U₀ ∪ U₁ ∧
      EqOn (H.joined.gauge ∘ e) f (e.source ∩ f.source) ∧
      ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (L ∪ R) g ∧
      EqOn g e e.source ∧ EqOn g (H.joined.gauge.symm ∘ f) f.source ∧
      EqOn g f (f.source ∩ μ ⁻¹' H.joined.physicalSupportᶜ) := by
  obtain ⟨q,hq⟩ := hOverlap
  have hqX : ∃ x ∈ e.source ∩ f.source, μ x = q := by
    have hh : q ∈ μ '' (e.source ∩ f.source) :=
      (actualSaturatedOverlap_seam_image he hf).symm ▸ ⟨hq.1,hW hq⟩
    exact hh
  obtain ⟨K,hK,hSeam,hCov⟩ :=
    (actualSaturatedOverlap_compact_carrier_iff hν.smooth.continuous he hf (U₀ ∪ U₁)).mpr hCl
  let J := interior (range ν) ∩ (U₀ ∩ U₁)
  have hJ : J ⊆ range ν ∩ (U₀ ∩ U₁) := fun _ h ↦ ⟨interior_subset h.1,h.2⟩
  have hDense : range ν ∩ (U₀ ∩ U₁) ⊆ closure J :=
    actualConvexInteriorCut_approaches hP hi (ho₀.inter ho₁)
  have hFree : ∀ v ∈ J, ∃ y : P, ν y = v ∧ Injective (fun g : G ↦ φ.action g y) := by
    intro v hv
    obtain ⟨y,_,_,_,heq,_,_,_,hF,_⟩ :=
      exists_actualStockFreeCommonPoint φ ζ ν hν hP e f he hf hW hChart hConn hv
    exact ⟨y,heq,hF⟩
  obtain ⟨H,g,hJ',hg,hOld,hNew,hExt⟩ :=
    exists_actualOriginalOverlappingPotentialAttachment φ ζ ν hφ hν hP hi e f he hf
      U₀ U₁ K ho₀ ho₁ hK hCov hSeam q hq (actualConvexPhysicalCuts_preconnected hP hCv₀ hCv₁)
      (actualSaturatedOverlap_target_cut he hf hW) J hJ hDense hFree f₀ f₁ C₀ C₁ hf₀ hf₁ hMove₀ hMove₁
  exact ⟨q,K,H,g,hq,hqX,hK,hSeam,hCov,hJ',hg,hOld,hNew,hExt⟩

#print axioms exists_actualConvexPhysicalPotentialAttachment
end CannasHarness.Chapter28ActualConvexPhysicalPotentialAttachment
