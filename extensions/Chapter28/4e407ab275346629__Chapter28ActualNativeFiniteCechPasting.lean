import CannasHarness.Chapter28ActualNativeCechCorrectedAtlas
import CannasHarness.Chapter28ActualNativeSaturatedTwoWindowGlue
import CannasHarness.Chapter28ActualNativeFiniteBallRefinement

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeFiniteCechPasting
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeSaturatedTwoWindowGlue
open CannasHarness.Chapter28ActualNativeFiniteBallRefinement
open CannasHarness.Chapter28ActualNativePhysicalCechReadout
open CannasHarness.Chapter28ActualStockCenteredFreeOverlap
open CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect
open CannasHarness.Chapter28ActualPhysicalCechApexContraction
open CannasHarness.Chapter28ActualFinitePhysicalPartition
open CannasHarness.Chapter28ActualNativeCechCorrectedAtlas

variable {ι N E F M P : Type} [Fintype ι] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- Finite union of compatible actual two-sided comparisons;
domain and codomain are the literal attained saturated union.
The compatibility is an equality of real native maps, not just
of an abstract graph along chosen edges. -/
theorem exists_actualNativePhysicalAtlas_finitePaste
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V) (hν : IsMomentMap φ ζ ν)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form) (seed : ι)
    (hEq : ∀ i j, EqOn (S.arrows i) (S.arrows j) ((S.arrows i).source ∩ (S.arrows j).source)) :
    ∃ e : T, ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (⋃ i, S.windows i) e ∧
      ∀ i, EqOn e (S.arrows i) (S.arrows i).source := by
  classical
  have he (s : Finset ι) :
      ∃ e : T, ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (⋃ i ∈ s, S.windows i) e ∧
        ∀ i ∈ s, EqOn e (S.arrows i) (S.arrows i).source := by
    induction s using Finset.induction_on with
    | empty =>
      let e := actualStockComparisonPhysicalRestrict ν hν.smooth.continuous (S.arrows seed) ∅ isOpen_empty
      have h := actualStockComparisonPhysicalRestrict_checked φ ζ ν hν (S.arrows seed) (S.checked seed) ∅ isOpen_empty
      exact ⟨e,by simpa [e] using h,fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
    | @insert i s hnot ih =>
      obtain ⟨e,hE,hKeep⟩ := ih
      have hC : EqOn (S.arrows i) e ((S.arrows i).source ∩ e.source) := by
        intro x hx
        obtain ⟨j,hj,hμ⟩ := mem_iUnion₂.mp ((hE.source_iff x).mp hx.2)
        have hxj := ((S.checked j).source_iff x).mpr hμ
        exact (hEq i j ⟨hx.1,hxj⟩).trans ((hKeep j hj hxj).symm)
      obtain ⟨g,hG,hI,hRest⟩ := exists_actualNativeSaturatedComparison_glueTwo (S.arrows i) e (S.checked i) hE hC
      refine ⟨g,by simpa only [Finset.set_biUnion_insert] using hG,?_⟩
      intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hI hx
      · have hv := ((S.checked j).source_iff x).mp hx
        exact (hRest ((hE.source_iff x).mpr (mem_iUnion₂.mpr ⟨j,hj,hv⟩))).trans (hKeep j hj hx)
  obtain ⟨e,h,hE⟩ := he Finset.univ
  exact ⟨e,by simpa using h,fun i ↦ hE i (Finset.mem_univ _)⟩

/-- Conditional terminal loop closure on an actual finite coned
cover. The phase law follows from original native comparisons,
the two affine coefficients are contracted using the true apex
quadruples, and the finite partition constructs the actual local
correcting maps. Coverage of both original ranges is explicit. -/
theorem exists_actualNativeConedPhysicalCechPaste [T2Space P] [CompactSpace P]
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form)
    (hCv : ∀ i, Convex ℝ (S.windows i)) (hReach : ∀ i, (range ν ∩ S.windows i).Nonempty)
    (hCover : range ν ⊆ ⋃ i, S.windows i) (hRange : range μ ⊆ range ν)
    (F : ActualNativePhysicalCechReadout φ ζ ν S) (b : ι)
    (hA : ActualPhysicalCechHasApex (range ν) S.windows b)
    (hChart : ∀ y : P, ν y ∈ interior (range ν) → ActualStockCenteredWitness φ ν y)
    (hConn : ∀ q ∈ interior (range ν), IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    ∃ C : ActualNativeCechCorrectedAtlas φ ζ ν S, ∃ e : T,
      ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (⋃ i, S.windows i) e ∧
      e.source = univ ∧ e.target = univ ∧
      ∀ i, EqOn e (C.atlas.arrows i) (C.atlas.arrows i).source := by
  have ho (i : ι) : IsOpen (S.windows i) := (S.checked i).window_open
  let P' := actualNativePhysicalCechReadout_potentials φ ζ ν hν hP hi S F hChart hConn
  obtain ⟨K⟩ := exists_actualConedPhysicalCechNormalization (range ν) S.windows hP hi ho hCv P' b hA
  obtain ⟨B⟩ := exists_actualFinitePhysicalBumpPartition (range ν) S.windows
    (isCompact_range hν.smooth.continuous) ho hCover
  obtain ⟨C⟩ := exists_actualNativeCechCorrectedAtlas φ ζ ν hφ hν hP hi S hCv hReach F K.normalized
    K.phases_same B
  obtain ⟨e,he,hSame⟩ := exists_actualNativePhysicalAtlas_finitePaste φ ζ ν hν C.atlas b C.pastes
  have hw : (⋃ i, C.atlas.windows i) = ⋃ i, S.windows i := by simp only [C.window_eq]
  rw [hw] at he
  refine ⟨C,e,he,Set.eq_univ_of_forall ?_,Set.eq_univ_of_forall ?_,hSame⟩
  · intro x
    exact (he.source_iff x).mpr (hCover (hRange (mem_range_self x)))
  · intro y
    exact (he.target_iff y).mpr (hCover (mem_range_self y))

#print axioms exists_actualNativePhysicalAtlas_finitePaste
#print axioms exists_actualNativeConedPhysicalCechPaste
end CannasHarness.Chapter28ActualNativeFiniteCechPasting
