import CannasHarness.Chapter28ActualNativePhysicalRefinementReadout
import CannasHarness.Chapter28ActualNativeFiniteCechPasting

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Function
open scoped ContDiff Topology Manifold
namespace CannasHarness.Chapter28ActualNativeRefinedCechTerminal
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualPhysicalRadialCover
open CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect
open CannasHarness.Chapter28ActualPhysicalRadialCechNormalization
open CannasHarness.Chapter28ActualNativePhysicalRefinementReadout
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativePhysicalCechReadout
open CannasHarness.Chapter28ActualNativeCechCorrectedAtlas
open CannasHarness.Chapter28ActualNativeFiniteCechPasting
open CannasHarness.Chapter28ActualFinitePhysicalPartition
open CannasHarness.Chapter28ActualStockCenteredFreeOverlap

variable {ι N E F M P : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- No common apex is required of the original cover. The fine
cover, labels, true prism data, compatible potentials and original
correcting arrows are constructed from the actual convex covered
range. Whole original pair readouts and centered/free geometry
remain hypotheses. -/
theorem exists_actualNativeRefinedPhysicalCechPaste [T2Space P] [CompactSpace P]
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form)
    (hCv : ∀ i, Convex ℝ (S.windows i)) (hCover : range ν ⊆ ⋃ i, S.windows i)
    (hRange : range μ ⊆ range ν) (F₀ : ActualNativePhysicalCechReadout φ ζ ν S)
    (hChart : ∀ y : P, ν y ∈ interior (range ν) → ActualStockCenteredWitness φ ν y)
    (hConn : ∀ q ∈ interior (range ν), IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    ∃ (b : V) (_ : b ∈ range ν) (B : ActualPhysicalLebesgueBallCover (range ν) S.windows)
      (L : ActualPhysicalRadialLabels B b)
      (C : ActualNativeCechCorrectedAtlas φ ζ ν (actualNativeRefinedPhysicalAtlas φ ζ ν hν S L))
      (e : T),
      ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (⋃ i, B.window i) e ∧
      e.source = univ ∧ e.target = univ ∧
      ∀ i, EqOn e (C.atlas.arrows i) (C.atlas.arrows i).source := by
  classical
  have hK := isCompact_range hν.smooth.continuous
  have ho (i : ι) : IsOpen (S.windows i) := (S.checked i).window_open
  obtain ⟨b,hb⟩ := hi
  have hb₀ : b ∈ range ν := interior_subset hb
  obtain ⟨B⟩ := exists_actualPhysicalLebesgueBallCover (range ν) S.windows hK ho hCover
  obtain ⟨L⟩ := exists_actualPhysicalRadialLabels B hK hP b hb₀
  let S' := actualNativeRefinedPhysicalAtlas φ ζ ν hν S L
  let F' := actualNativeRefinedPhysicalReadout φ ζ ν hν S L hP ⟨b,hb⟩ F₀
  let O := actualNativePhysicalCechReadout_potentials φ ζ ν hν hP ⟨b,hb⟩ S F₀ hChart hConn
  obtain ⟨R⟩ := exists_actualRadialPhysicalCechNormalization L hP ⟨b,hb⟩ hb₀ ho hCv O
  obtain ⟨H⟩ := exists_actualFinitePhysicalBumpPartition (range ν) B.window hK
    (fun _ ↦ isOpen_ball) B.covers
  have hReach (i : ↥B.centers) : (range ν ∩ B.window i).Nonempty :=
    ⟨i.val.val,i.val.property,mem_ball_self B.pos⟩
  have hPhase (i j : ↥B.centers) := R.phases_same i j
  obtain ⟨C⟩ := exists_actualNativeCechCorrectedAtlas φ ζ ν hφ hν hP ⟨b,hb⟩ S'
    (fun i ↦ convex_ball (i.val.val : V) B.radius) hReach F' R.normalized hPhase H
  obtain ⟨i,hi₀⟩ := mem_iUnion.mp (B.covers hb₀)
  obtain ⟨e,he,hSame⟩ := exists_actualNativePhysicalAtlas_finitePaste φ ζ ν hν C.atlas i C.pastes
  have hw : (⋃ i, C.atlas.windows i) = ⋃ i, B.window i := by
    simp only [C.window_eq]
    rfl
  rw [hw] at he
  refine ⟨b,hb₀,B,L,C,e,he,Set.eq_univ_of_forall ?_,Set.eq_univ_of_forall ?_,hSame⟩
  · intro x
    exact (he.source_iff x).mpr (B.covers (hRange (mem_range_self x)))
  · intro y
    exact (he.target_iff y).mpr (B.covers (mem_range_self y))

#print axioms exists_actualNativeRefinedPhysicalCechPaste
end CannasHarness.Chapter28ActualNativeRefinedCechTerminal
