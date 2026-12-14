import CannasHarness.Chapter28ActualRepeatedStockPhysicalGerm
import CannasHarness.Chapter28ActualNativeLocalGermCechTerminal

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualUnitStockCenterGermAtlas
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeLocalGermReadout
open CannasHarness.Chapter28ActualStockCenteredFreeOverlap
open CannasHarness.Chapter28ActualRepeatedStockPhysicalGerm
open CannasHarness.Chapter28ActualNativeLocalGermCechTerminal

variable {ι N E F M P : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N
/-- A normalized centered chart at an actual target point.
The native signed model, exact period-one marking, and unit
quadratic coefficient are genuine data. Neither a potential
nor a repeated transition reading is bundled. -/
inductive ActualNativeUnitStockCenter (φ : SmoothAction D G F P) (ν : P → V) : P → Prop where
  | ofChart {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
      (B : Basis (I ⊕ J) ℤ (N → ℤ)) (R : Basis (I ⊕ J) ℝ (N → ℝ))
      (hR : ∀ k, realIntegerLatticePoint (B k) = R k)
      (H : Subgroup G) (χ : H ≃* (I → Circle))
      (hMark : ∀ t : I → Circle, (χ.symm t).val =
        integerTorusHom (fun n i ↦ B (Sum.inl i) n) t)
      (A : ActualStockMixedAffineChart (J → ℝ) B R H
        (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
        (ContinuousLinearEquiv.refl ℝ (I → ℂ)) (Equiv.refl I) 1 φ ν) :
      ActualNativeUnitStockCenter φ ν (A.nativeChart (1,0))

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P] in
theorem ActualNativeUnitStockCenter.toCentered
    (φ : SmoothAction D G F P) (ν : P → V) {y : P} (h : ActualNativeUnitStockCenter φ ν y) :
    ActualStockCenteredWitness φ ν y := by
  cases h with
  | ofChart B R hR H χ hMark A =>
    exact ActualStockCenteredWitness.ofChart H χ _ _ _ B R hR (by simpa using hMark)
      1 zero_lt_one (fun _ _ _ ↦ rfl) A

/-- At every real attained parent-pair value, obtain a true
local reading from any actual normalized signed target chart
centered on that fiber. No original pair germ is an input. -/
theorem actualNativePhysicalCechGerms_ofUnitStockCenters
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    (S : ActualNativeComparisonAtlas ι ψ.action φ.action μ ν Ω.form ζ.form)
    (hCenter : ∀ y : P, ActualNativeUnitStockCenter φ ν y)
    (hConn : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    ActualNativePhysicalCechGerms φ ζ ν S := by
  intro i j q hq
  obtain ⟨y,rfl⟩ := hq.1
  cases hCenter y with
  | ofChart B R hR H χ hMark A =>
    exact exists_actualRepeatedStockPhysicalGerm ψ Ω μ φ ζ ν hφ hν hP hi S i j B R hR H χ hMark A
      (hConn _ (mem_range_self _)) hq.2

/-- Full native comparison once an actual original saturated
cover and true unit stock charts on the target are available.
The local potentials are now derived, while construction of the
whole original saturated cover and of these normalized charts
continues to be separate. -/
theorem exists_actualNativeFullPhysicalComparison_ofUnitStockCenters
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    (S : ActualNativeComparisonAtlas ι ψ.action φ.action μ ν Ω.form ζ.form)
    (hCover : range ν ⊆ ⋃ i, S.windows i) (hRange : range μ ⊆ range ν)
    (hCenter : ∀ y : P, ActualNativeUnitStockCenter φ ν y)
    (hConn : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    ∃ e : T, e.source = univ ∧ e.target = univ ∧
      (∀ x : M, ν (e x) = μ x) ∧
      (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
      (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x) :=
  exists_actualNativeFullPhysicalComparison_ofLocalGerms φ ζ ν hφ hν hP hi S hCover hRange
    (actualNativePhysicalCechGerms_ofUnitStockCenters ψ Ω μ φ ζ ν hφ hν hP hi S hCenter hConn)
    (fun y _ ↦ (hCenter y).toCentered φ ν)
    (fun q hq ↦ hConn q (interior_subset hq))

#print axioms ActualNativeUnitStockCenter.toCentered
#print axioms actualNativePhysicalCechGerms_ofUnitStockCenters
#print axioms exists_actualNativeFullPhysicalComparison_ofUnitStockCenters
end CannasHarness.Chapter28ActualUnitStockCenterGermAtlas
