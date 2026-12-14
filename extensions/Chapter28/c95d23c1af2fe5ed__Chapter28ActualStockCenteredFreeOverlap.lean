import CannasHarness.Chapter28ActualStockInteriorNoActive
import CannasHarness.Chapter28ActualReachedPhysicalSeam

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualStockCenteredFreeOverlap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockInteriorNoActive
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualConvexPhysicalCutTopology
open CannasHarness.Chapter28ActualReachedPhysicalSeam

variable {N F P : Type} [Fintype N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- Data that the actual original marked construction is centred
at the specified target point. The active and free indices and the
slice models may vary with this point. The constructor does not
require the point's stabilizer to be trivial or the point regular. -/
inductive ActualStockCenteredWitness (φ : SmoothAction D G F P) (ν : P → V) : P → Prop where
  | ofChart {I J K S Y : Type} [Fintype I] [Fintype J]
      [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (H : Subgroup G) (χ : H ≃* (K → Circle)) (ρ : H →* (S ≃L[ℝ] S))
      (Ψ : S ≃L[ℝ] (K → ℂ)) (κ : I ≃ K)
      (B : Basis (I ⊕ J) ℤ (N → ℤ)) (R : Basis (I ⊕ J) ℝ (N → ℝ))
      (hR : ∀ i : I ⊕ J, realIntegerLatticePoint (B i) = R i)
      (hMark : ∀ a : I → Circle, (χ.symm (fun k ↦ a (κ.symm k))).val =
        integerTorusHom (fun n i ↦ B (Sum.inl i) n) a)
      (γ : ℝ) (hγ : 0 < γ)
      (hPhase : ∀ (h : H) (w : S) (k : K), Ψ (ρ h w) k = (χ h k : ℂ) * Ψ w k)
      (C : ActualStockMixedAffineChart Y B R H ρ Ψ κ γ φ ν) :
      ActualStockCenteredWitness φ ν (C.nativeChart (1,0,0))

variable [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P]

/-- The existing no-active-direction theorem now applies to the
literal specified original point, not an unrelated free model. -/
theorem actualStockCenteredWitness_free_at_interior
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hν : IsMomentMap φ ζ ν) (hP : Convex ℝ (range ν)) {p : P}
    (hC : ActualStockCenteredWitness φ ν p)
    (hConn : IsPreconnected (ν ⁻¹' ({ν p} : Set V))) (hp : ν p ∈ interior (range ν)) :
    Injective (fun g : G ↦ φ.action g p) := by
  cases hC with
  | ofChart H χ ρ Ψ κ B R hR hMark γ hγ hPhase C =>
    exact (actualStockAffineChart_interior_noActive_and_free φ ζ ν hν hP
      H χ ρ Ψ κ B R hR hMark γ hγ hPhase C hConn hp).2

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞

/-- On the common attained interior, the two given genuine arrows
provide a common original point, and an actual target point of
that same value. Its actual centred chart yields freeness. The
first original comparison then transports freeness to the common
source, not just to a coordinate torus. -/
theorem exists_actualStockFreeCommonPoint
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hν : IsMomentMap φ ζ ν) (hP : Convex ℝ (range ν))
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2} {L R W : Set V}
    (e f : T) (he : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (hf : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form R f)
    (hW : range ν ∩ W ⊆ L ∩ R)
    (hChart : ∀ y ∈ e.target ∩ f.target, ν y ∈ interior (range ν) ∩ W →
      ActualStockCenteredWitness φ ν y)
    (hConn : ∀ v ∈ interior (range ν) ∩ W, IsPreconnected (ν ⁻¹' ({v} : Set V)))
    {v : V} (hv : v ∈ interior (range ν) ∩ W) :
    ∃ y ∈ e.target ∩ f.target, ∃ x ∈ e.source ∩ f.source,
      ν y = v ∧ μ x = v ∧ e x = y ∧ ν (f x) = v ∧
      Injective (fun g : G ↦ φ.action g y) ∧ Injective (fun g : G ↦ a g x) := by
  obtain ⟨y,rfl⟩ := interior_subset hv.1
  have hy := actualSaturatedOverlap_target_cut he hf hW hv.2
  have hx := actualSaturatedOverlap_commonPoint he hf (hW ⟨⟨y,rfl⟩,hv.2⟩)
  have hFree := actualStockCenteredWitness_free_at_interior φ ζ ν hν hP
    (hChart y hy hv) (hConn _ hv) hv.1
  refine ⟨y,hy,e.symm y,hx.1,rfl,hx.2.2.1,hx.2.1,hx.2.2.2.2,hFree,?_⟩
  intro g h hgh
  apply hFree
  change φ.action g y = φ.action h y
  change a g (e.symm y) = a h (e.symm y) at hgh
  rw [← hx.2.1]
  exact (he.action_source g _ hx.1.1).2.symm.trans
    ((congrArg (e : M → P) hgh).trans (he.action_source h _ hx.1.1).2)

/-- Quantitative free approximation at every actual value of a
chosen open overlap, even if the value itself has stabilizer. -/
theorem exists_actualStockFreeCommonApproximation
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hν : IsMomentMap φ ζ ν) (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2} {L R W : Set V}
    (e f : T) (he : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form L e)
    (hf : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form R f)
    (ho : IsOpen W) (hW : range ν ∩ W ⊆ L ∩ R)
    (hChart : ∀ y ∈ e.target ∩ f.target, ν y ∈ interior (range ν) ∩ W →
      ActualStockCenteredWitness φ ν y)
    (hConn : ∀ v ∈ interior (range ν) ∩ W, IsPreconnected (ν ⁻¹' ({v} : Set V)))
    {q : V} (hq : q ∈ range ν ∩ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ e.target ∩ f.target, ∃ x ∈ e.source ∩ f.source,
      ν y ∈ interior (range ν) ∩ W ∧ dist (ν y) q < ε ∧
      μ x = ν y ∧ e x = y ∧ ν (f x) = ν y ∧
      Injective (fun g : G ↦ φ.action g y) ∧ Injective (fun g : G ↦ a g x) := by
  obtain ⟨v,hv,hvq⟩ := exists_actualConvexInteriorCut_approximation hP hi ho hq hε
  obtain ⟨y,hy,x,hx,hny,hm,heq,hfν,hF,hFA⟩ :=
    exists_actualStockFreeCommonPoint φ ζ ν hν hP e f he hf hW hChart hConn hv
  exact ⟨y,hy,x,hx,hny.symm ▸ hv,hny.symm ▸ hvq,hm.trans hny.symm,heq,hfν.trans hny.symm,hF,hFA⟩

#print axioms actualStockCenteredWitness_free_at_interior
#print axioms exists_actualStockFreeCommonPoint
#print axioms exists_actualStockFreeCommonApproximation
end CannasHarness.Chapter28ActualStockCenteredFreeOverlap
