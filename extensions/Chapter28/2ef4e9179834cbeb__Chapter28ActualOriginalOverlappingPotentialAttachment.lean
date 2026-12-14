import CannasHarness.Chapter28ActualNativeJoinedPhysicalPotential
import CannasHarness.Chapter28ActualOriginalOverlapGaugePhase
import CannasHarness.Chapter28ActualNativeIncumbentAttachment

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalOverlappingPotentialAttachment
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition
open CannasHarness.Chapter28ActualNativeIncumbentAttachment
open CannasHarness.Chapter28ActualNativeJoinedPhysicalPotential
open CannasHarness.Chapter28ActualOriginalOverlapGaugePhase

variable {N E F M P:Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "D" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (D→L[ℝ]ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- A single original correction on an actual two-branch attained
seam, followed by genuine attachment of the next bounded
comparison. The actual map equations determine the phase on the
free dense witnesses; phase equality or a coboundary is NOT an
extra supplied input. The window, compactness and density
requirements remain explicit. -/
theorem exists_actualOriginalOverlappingPotentialAttachment
    (φ:SmoothAction D G F P) (ζ:SymplecticForm F P) (ν:P→V)
    (hφ:φ.IsSymplectic ζ) (hν:IsMomentMap φ ζ ν)
    (hP:Convex ℝ (range ν)) (hi:(interior (range ν)).Nonempty)
    {a:G→M→M} {μ:M→V} {Ω:Form E M 2} {L R:Set V}
    (e f:T) (he:ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (hf:ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form R f)
    (U₀ U₁ K:Set V) (ho₀:IsOpen U₀) (ho₁:IsOpen U₁) (hK:IsCompact K) (hCov:K⊆U₀∪U₁)
    (hSeam:MapsTo μ (e.source∩f.source) K)
    (q:V) (hq:q∈range ν∩(U₀∩U₁)) (hc:IsPreconnected (range ν∩(U₀∩U₁)))
    (hCommon:ν ⁻¹' (U₀∩U₁)⊆e.target∩f.target)
    (J:Set V) (hJ:J⊆range ν∩(U₀∩U₁)) (hDense:range ν∩(U₀∩U₁)⊆closure J)
    (hFree:∀v∈J,∃x:P,ν x=v ∧ Injective (fun g:G↦φ.action g x))
    (f₀ f₁:V→ℝ) (C₀ C₁:G)
    (hf₀:ContDiffOn ℝ ∞ f₀ (range ν∩U₀)) (hf₁:ContDiffOn ℝ ∞ f₁ (range ν∩U₁))
    (hMove₀:EqOn (actualNativePhysicalGaugeMap φ ν (range ν∩U₀) f₀ C₀∘e) f
      ((e.source∩f.source)∩μ ⁻¹' U₀))
    (hMove₁:EqOn (actualNativePhysicalGaugeMap φ ν (range ν∩U₁) f₁ C₁∘e) f
      ((e.source∩f.source)∩μ ⁻¹' U₁)) :
    ∃(H:ActualNativeJoinedPhysicalPotential φ ζ ν U₀ U₁ K f₀ f₁ C₀ C₁ q) (g:T),
      EqOn (H.joined.gauge∘e) f (e.source∩f.source) ∧
      ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (L∪R) g ∧
      EqOn g e e.source ∧ EqOn g (H.joined.gauge.symm∘f) f.source ∧
      EqOn g f (f.source∩μ ⁻¹' H.joined.physicalSupportᶜ) := by
  let b₀ := actualNativePhysicalGaugeMap φ ν (range ν∩U₀) f₀ C₀
  let b₁ := actualNativePhysicalGaugeMap φ ν (range ν∩U₁) f₁ C₁
  have hSame : EqOn b₀ b₁ (ν ⁻¹' (U₀∩U₁)) := by
    intro y hy
    let x := e.symm y
    have ht := hCommon hy
    have hx : e x=y := e.right_inv ht.1
    have hxe : x∈e.source := e.map_target ht.1
    have hμ : μ x=ν y := he.inverse_moment y ht.1
    have hxf : x∈f.source := (hf.source_iff x).mpr (hμ.symm ▸ (hf.target_iff y).mp ht.2)
    have h₀ : μ x∈U₀ := hμ.symm ▸ hy.1
    have h₁ : μ x∈U₁ := hμ.symm ▸ hy.2
    have ha : b₀ (e x)=f x := hMove₀ ⟨⟨hxe,hxf⟩,h₀⟩
    have hb : b₁ (e x)=f x := hMove₁ ⟨⟨hxe,hxf⟩,h₁⟩
    exact (congrArg b₀ hx.symm).trans (ha.trans (hb.symm.trans (congrArg b₁ hx)))
  have hPhase := actualOriginalOverlapGaugePhase_eq_of_free_dense φ ν hP hi U₀ U₁ ho₀ ho₁
    f₀ f₁ C₀ C₁ hf₀ hf₁ hSame J hJ hDense hFree
  obtain ⟨H⟩ := exists_actualNativeJoinedPhysicalPotential φ ζ ν hφ hν hP hi
    U₀ U₁ K ho₀ ho₁ hK hCov q hq hc f₀ f₁ C₀ C₁ hf₀ hf₁ hPhase
  have hJoined : EqOn (H.joined.gauge∘e) f (e.source∩f.source) := by
    intro x hx
    have hv := hSeam hx
    have hO := H.plate_covers hv
    have hxν := he.physical_moment x hx.1
    rcases hCov hv with h|h
    · have hP' : ν (e x)∈H.plateau∩U₀ := hxν.symm ▸ ⟨hO,h⟩
      exact (H.agrees_left hP').trans (hMove₀ ⟨hx,h⟩)
    · have hP' : ν (e x)∈H.plateau∩U₁ := hxν.symm ▸ ⟨hO,h⟩
      exact (H.agrees_right hP').trans (hMove₁ ⟨hx,h⟩)
  obtain ⟨g,hg,he',hf',hExt,_,_⟩ := exists_actualNativeIncumbentAttachment e f he hf H.joined hJoined
  exact ⟨H,g,hJoined,hg,he',hf',hExt⟩

#print axioms exists_actualOriginalOverlappingPotentialAttachment
end CannasHarness.Chapter28ActualOriginalOverlappingPotentialAttachment
