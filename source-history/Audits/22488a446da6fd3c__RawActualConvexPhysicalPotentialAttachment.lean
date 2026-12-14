import CannasHarness.Chapter28ActualConvexPhysicalPotentialAttachment
import CannasHarness.Chapter28ActualSmallReachedConvexSeam

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace RawActualConvexPhysicalPotentialAttachment
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition
open CannasHarness.Chapter28ActualNativeJoinedPhysicalPotential
open CannasHarness.Chapter28ActualConvexPhysicalCutTopology
open CannasHarness.Chapter28ActualStockCenteredFreeOverlap
open CannasHarness.Chapter28ActualSmallReachedConvexSeam
open CannasHarness.Chapter28ActualConvexPhysicalPotentialAttachment

local notation "N" => Fin 3
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local instance concreteAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance concreteManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

variable {E F M P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P]
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞

/-- Rank three, at an attained boundary value. The compact carrier
and actual free sequence witnesses are obtained in the same chosen
comparisons, simultaneously on the source and target. -/
theorem raw_actualBoundaryValue_approachedByCommonFreePoints
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hν : IsMomentMap φ ζ ν) (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2} {L R : Set V}
    (e f : T) (he : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (hf : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form R f)
    (hChart : ∀ y ∈ e.target ∩ f.target, ν y ∈ interior (range ν) → ActualStockCenteredWitness φ ν y)
    (hConn : ∀ v ∈ interior (range ν), IsPreconnected (ν ⁻¹' ({v} : Set V)))
    (p : P) (hp : p ∈ e.target ∩ f.target) (hb : ν p ∉ interior (range ν))
    (W : Set V) (hW : IsOpen W) (hpW : ν p ∈ W) :
    ∃ r > 0, IsCompact (Metric.closedBall (ν p) r) ∧ Metric.closedBall (ν p) r ⊆ W ∧
      ∀ ε > 0, ∃ y ∈ e.target ∩ f.target, ∃ x ∈ e.source ∩ f.source,
        ν y ∈ interior (range ν) ∩ Metric.ball (ν p) r ∧ ν y ≠ ν p ∧ dist (ν y) (ν p) < ε ∧
        e x = y ∧ μ x = ν y ∧ ν (f x) = ν y ∧
        Injective (fun g : G ↦ φ.action g y) ∧ Injective (fun g : G ↦ a g x) := by
  obtain ⟨r,hr,_,_,_,_,hK,_,hKW,_⟩ := exists_actualSmallerReachedConvexSeam he hf hP hW hp hpW
  let B := Metric.ball (ν p) r
  have hB : range ν ∩ B ⊆ L ∩ R := fun _ hx ↦ (hKW (Metric.ball_subset_closedBall hx.2)).1
  refine ⟨r,hr,hK,fun _ hx ↦ (hKW hx).2,?_⟩
  intro ε hε
  obtain ⟨y,hy,x,hx,hyI,hd,hμ,heq,hfν,hFy,hFx⟩ :=
    exists_actualStockFreeCommonApproximation φ ζ ν hν hP hi e f he hf Metric.isOpen_ball hB
      (fun z hz hv ↦ hChart z hz hv.1) (fun v hv ↦ hConn v hv.1)
      (q := ν p) ⟨⟨p,rfl⟩,Metric.mem_ball_self hr⟩ hε
  have hn : ν y ≠ ν p := fun h ↦ hb (h ▸ hyI.1)
  exact ⟨y,hy,x,hx,hyI,hn,hd,heq,hμ,hfν,hFy,hFx⟩

/-- True two-branch attachment with genuine attained exclusive
values and a common original anchor. Independent client code
passes neither a dense-free certificate nor a compact K. -/
theorem raw_actualChosenConvexCuts_attachWithExclusiveValues
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2} {L R : Set V}
    (e f : T) (he : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (hf : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form R f)
    (U₀ U₁ : Set V) (ho₀ : IsOpen U₀) (ho₁ : IsOpen U₁)
    (hCv₀ : Convex ℝ U₀) (hCv₁ : Convex ℝ U₁)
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
      ((e.source ∩ f.source) ∩ μ ⁻¹' U₁))
    (x₀ z x₁ : M) (hx₀ : x₀ ∈ e.source ∩ f.source) (hz : z ∈ e.source ∩ f.source)
    (hx₁ : x₁ ∈ e.source ∩ f.source) (hzU : μ z ∈ U₀ ∩ U₁)
    (hx₀U : μ x₀ ∈ U₀ \ U₁) (hx₁U : μ x₁ ∈ U₁ \ U₀) :
    ∃ (q : V) (K : Set V)
      (H : ActualNativeJoinedPhysicalPotential φ ζ ν U₀ U₁ K f₀ f₁ C₀ C₁ q) (g : T),
      (∃ x ∈ e.source ∩ f.source, μ x = q) ∧ IsCompact K ∧
      ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (L ∪ R) g ∧ EqOn g e e.source ∧
      (ν (e x₀) ∈ U₀ \ U₁ ∧ H.joined.gauge (e x₀) = f x₀) ∧
      (ν (e x₁) ∈ U₁ \ U₀ ∧ H.joined.gauge (e x₁) = f x₁) := by
  have hO : (range ν ∩ (U₀ ∩ U₁)).Nonempty :=
    ⟨μ z,⟨e z,he.physical_moment _ hz.1⟩,hzU⟩
  obtain ⟨q,K,H,g,_,hq,hK,_,_,hJ,hg,hOld,_,_⟩ :=
    exists_actualConvexPhysicalPotentialAttachment φ ζ ν hφ hν hP hi e f he hf
      U₀ U₁ ho₀ ho₁ hCv₀ hCv₁ hO hW hCl hChart hConn f₀ f₁ C₀ C₁ hf₀ hf₁ hMove₀ hMove₁
  have hh₀ : ν (e x₀) ∈ U₀ \ U₁ := (he.physical_moment _ hx₀.1).symm ▸ hx₀U
  have hh₁ : ν (e x₁) ∈ U₁ \ U₀ := (he.physical_moment _ hx₁.1).symm ▸ hx₁U
  exact ⟨q,K,H,g,hq,hK,hg,hOld,⟨hh₀,hJ hx₀⟩,⟨hh₁,hJ hx₁⟩⟩

/-- A compact attained range does not automatically put the
closure of an unshrunk open seam inside its own open carrier. -/
theorem raw_actualOpenSeam_noCompactCarrierInItself :
    ¬ ∃ K : Set ℝ, IsCompact K ∧ Ioo 0 1 ⊆ K ∧ K ⊆ Ioo 0 1 := by
  intro h
  have hCl := (actualCompactPhysicalSeam_carrier_iff (P := Icc (0:ℝ) 1)
    isCompact_Icc Ioo_subset_Icc_self).mp h
  have hz : (0:ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨le_rfl,zero_le_one⟩
  exact lt_irrefl _ (hCl hz).1

#print axioms raw_actualBoundaryValue_approachedByCommonFreePoints
#print axioms raw_actualChosenConvexCuts_attachWithExclusiveValues
#print axioms raw_actualOpenSeam_noCompactCarrierInItself
end RawActualConvexPhysicalPotentialAttachment
