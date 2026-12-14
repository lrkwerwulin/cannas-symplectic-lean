import CannasHarness.Chapter28ActualOriginalOverlappingPotentialAttachment

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace RawActualOverlappingPhysicalPotentialAttachment
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRelativeAffineSlope
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition
open CannasHarness.Chapter28ActualNativeJoinedPhysicalPotential
open CannasHarness.Chapter28ActualOriginalOverlappingPotentialAttachment

local notation "N" => Fin 3
local notation "D" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (D→L[ℝ]ℝ)
local instance concreteAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance concreteManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

variable {E F M P:Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞

/-- The literal joint original seam has a middle point and two
attained exclusive branch points. The compactly supported joined
gauge corrects all three and attaches the next comparison while
preserving the entire original incumbent. No equality of torus
phases or common extended potential is a supplied input. -/
theorem raw_actualTwoNonDisjointPhysicalBranches_attach
    (φ:SmoothAction D G F P) (ζ:SymplecticForm F P) (ν:P→V)
    (hφ:φ.IsSymplectic ζ) (hν:IsMomentMap φ ζ ν)
    (hP:Convex ℝ (range ν)) (hi:(interior (range ν)).Nonempty)
    {a:G→M→M} {μ:M→V} {Ω:Form E M 2} {L R:Set V}
    (e f:T) (he:ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (hf:ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form R f)
    (U₀ U₁ K:Set V) (hU₀:IsOpen U₀) (hU₁:IsOpen U₁) (hK:IsCompact K) (hCov:K⊆U₀∪U₁)
    (hSeam:MapsTo μ (e.source∩f.source) K)
    (hc:IsPreconnected (range ν∩(U₀∩U₁))) (hCommon:ν ⁻¹' (U₀∩U₁)⊆e.target∩f.target)
    (S:Set V) (hS:S⊆range ν∩(U₀∩U₁)) (hDense:range ν∩(U₀∩U₁)⊆closure S)
    (hFree:∀v∈S,∃y:P,ν y=v ∧ Injective (fun g:G↦φ.action g y))
    (f₀ f₁:V→ℝ) (C₀ C₁:G)
    (hf₀:ContDiffOn ℝ ∞ f₀ (range ν∩U₀)) (hf₁:ContDiffOn ℝ ∞ f₁ (range ν∩U₁))
    (hMove₀:EqOn (CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph.actualNativePhysicalGaugeMap
      φ ν (range ν∩U₀) f₀ C₀∘e) f ((e.source∩f.source)∩μ ⁻¹' U₀))
    (hMove₁:EqOn (CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph.actualNativePhysicalGaugeMap
      φ ν (range ν∩U₁) f₁ C₁∘e) f ((e.source∩f.source)∩μ ⁻¹' U₁))
    (x₀ z x₁:M) (hx₀:x₀∈e.source∩f.source) (hz:z∈e.source∩f.source) (hx₁:x₁∈e.source∩f.source)
    (hp₀:μ x₀∈U₀\U₁) (hpz:μ z∈U₀∩U₁) (hp₁:μ x₁∈U₁\U₀) :
    ∃(H:ActualNativeJoinedPhysicalPotential φ ζ ν U₀ U₁ K f₀ f₁ C₀ C₁ (ν (e z))) (g:T),
      ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (L∪R) g ∧
      EqOn g e e.source ∧ EqOn g f (f.source∩μ ⁻¹' H.joined.physicalSupportᶜ) ∧
      (ν (e x₀)∈U₀\U₁ ∧ H.joined.gauge (e x₀)= f x₀) ∧
      (ν (e z)∈U₀∩U₁ ∧ H.joined.gauge (e z)= f z) ∧
      (ν (e x₁)∈U₁\U₀ ∧ H.joined.gauge (e x₁)= f x₁) := by
  have hzq : ν (e z)∈U₀∩U₁ := (he.physical_moment z hz.1).symm ▸ hpz
  obtain ⟨H,g,hJoin,hg,hOld,_,hExt⟩ :=
    exists_actualOriginalOverlappingPotentialAttachment φ ζ ν hφ hν hP hi e f he hf
      U₀ U₁ K hU₀ hU₁ hK hCov hSeam (ν (e z)) ⟨mem_range_self _,hzq⟩ hc hCommon
      S hS hDense hFree f₀ f₁ C₀ C₁ hf₀ hf₁ hMove₀ hMove₁
  have hq₀ : ν (e x₀)∈U₀\U₁ := (he.physical_moment x₀ hx₀.1).symm ▸ hp₀
  have hq₁ : ν (e x₁)∈U₁\U₀ := (he.physical_moment x₁ hx₁.1).symm ▸ hp₁
  exact ⟨H,g,hg,hOld,hExt,⟨hq₀,hJoin hx₀⟩,⟨hzq,hJoin hz⟩,⟨hq₁,hJoin hx₁⟩⟩

/-- Literal winding one on each of the three original circles
has a nonzero real angle but the identity actual phase. The
calibrated affine removal on the same physical set is exact. -/
theorem raw_actualIntegerWinding_nontrivialAngle_trivialPhase
    (Q:Set V) (hQ:Convex ℝ Q) (hi:(interior Q).Nonempty) (q v:V) (hv:v∈Q) (c:ℝ) :
    let κ : N→ℝ := fun _↦1
    let u : V→ℝ := fun w↦c+actualOriginalPhysicalAngleCovector κ (w-q)
    actualPhysicalGaugeAngle Q u v=κ ∧ actualPhysicalGaugeAngle Q u v≠0 ∧
      actualPhysicalPotentialPhase Q u 1 v=1 ∧
      EqOn (actualSubtractPhysicalAffine u q κ c) (fun _↦0) Q := by
  intro κ u
  have hu : actualPhysicalGaugeAngle Q u v=κ :=
    actualPhysicalGaugeAngle_of_hasFDerivWithinAt Q u v κ (uniqueDiffOn_convex hQ hi v hv)
      (actualCenteredAffine_hasFDerivAt (actualOriginalPhysicalAngleCovector κ) q v c).hasFDerivWithinAt
  have hκ : κ≠0 := by
    intro h
    have h' : (1:ℝ)=0 := congrFun h 0
    exact one_ne_zero h'
  have hep : actualPhysicalPotentialPhase Q u 1 v=1 := by
    unfold actualPhysicalPotentialPhase
    rw [hu,one_mul]
    exact actualStockPeriodExp_of_integer κ (fun _↦⟨1,by simp [κ]⟩)
  exact ⟨hu,hu.symm ▸ hκ,hep,fun w _↦sub_self (c+actualOriginalPhysicalAngleCovector κ (w-q))⟩

#print axioms raw_actualTwoNonDisjointPhysicalBranches_attach
#print axioms raw_actualIntegerWinding_nontrivialAngle_trivialPhase
end RawActualOverlappingPhysicalPotentialAttachment
