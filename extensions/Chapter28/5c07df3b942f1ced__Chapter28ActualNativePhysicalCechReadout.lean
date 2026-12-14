import CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect
import CannasHarness.Chapter28ActualNativeComparisonAtlas
import CannasHarness.Chapter28ActualOriginalOverlapGaugePhase
import CannasHarness.Chapter28ActualStockCenteredFreeOverlap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativePhysicalCechReadout
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration
open CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect
open CannasHarness.Chapter28ActualOriginalOverlapGaugePhase
open CannasHarness.Chapter28ActualConvexPhysicalCutTopology
open CannasHarness.Chapter28ActualStockCenteredFreeOverlap

variable {ι N E F M P : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- The generating scalar really reads the chosen original
transition on its entire attained pair. This is a substantial
input, not inferred from abstract coverage. Constant phases
are already included in the unit-phase scalar. -/
structure ActualNativePhysicalCechReadout
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form) where
  scalar : ι → ι → V → ℝ
  smooth : ∀ i j, ContDiffOn ℝ ∞ (scalar i j) (actualPair (range ν) S.windows i j)
  reads : ∀ i j, EqOn
    (actualNativePhysicalGaugeMap φ ν (actualPair (range ν) S.windows i j) (scalar i j) 1)
    (S.transition i j) (ν ⁻¹' (S.windows i ∩ S.windows j))

/-- The actual original comparison identities imply the literal
period-one cocycle. Freeness is derived on the true full-dimensional
interior and continuity handles every genuine collapsed face. -/
def actualNativePhysicalCechReadout_potentials [T2Space P] [CompactSpace P]
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hν : IsMomentMap φ ζ ν) (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form)
    (F : ActualNativePhysicalCechReadout φ ζ ν S)
    (hChart : ∀ y : P, ν y ∈ interior (range ν) → ActualStockCenteredWitness φ ν y)
    (hConn : ∀ q ∈ interior (range ν), IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    ActualPhysicalOrderedCechPotentials (range ν) S.windows := by
  refine ⟨F.scalar,F.smooth,?_⟩
  intro i j k
  let U := S.windows i ∩ (S.windows j ∩ S.windows k)
  let E := interior (range ν) ∩ U
  let p (r s : ι) := actualPhysicalPotentialPhase (actualPair (range ν) S.windows r s) (F.scalar r s) 1
  have hp (r s : ι) : ContinuousOn (p r s) (actualPair (range ν) S.windows r s) :=
    actualPhysicalPotentialPhase_continuousOn _ _ _ ((uniqueDiffOn_convex hP hi).inter
      ((S.checked r).window_open.inter (S.checked s).window_open)) (F.smooth r s)
  have hD : EqOn (p i k) (fun v ↦ p j k v * p i j v) E := by
    intro v hv
    obtain ⟨y,rfl⟩ := interior_subset hv.1
    have hI := hv.2
    have hY : y ∈ (S.transition i j).source :=
      ((S.transition_checked i j).source_iff y).mpr ⟨hI.1,hI.2.1⟩
    have hJ : ν (S.transition i j y) = ν y := (S.transition_checked i j).physical_moment y hY
    have h12 : ν (S.transition i j y) ∈ S.windows j ∩ S.windows k := hJ.symm ▸ hI.2
    have hc := (actualRepeatedNativeComparison_triple (S.checked i) (S.checked j) (S.checked k)).2.2.2
    have h := hc (show y ∈ ν ⁻¹' ((S.windows i ∩ S.windows j) ∩ S.windows k) from ⟨⟨hI.1,hI.2.1⟩,hI.2.2⟩)
    change S.transition i k y = S.transition j k (S.transition i j y) at h
    have h0 := F.reads i k (show y ∈ ν ⁻¹' (S.windows i ∩ S.windows k) from ⟨hI.1,hI.2.2⟩)
    have h1 := F.reads j k (show S.transition i j y ∈ ν ⁻¹' (S.windows j ∩ S.windows k) from h12)
    have h2 := F.reads i j (show y ∈ ν ⁻¹' (S.windows i ∩ S.windows j) from ⟨hI.1,hI.2.1⟩)
    change φ.action (p i k (ν y)) y = S.transition i k y at h0
    change φ.action (p j k (ν (S.transition i j y))) (S.transition i j y) =
      S.transition j k (S.transition i j y) at h1
    change φ.action (p i j (ν y)) y = S.transition i j y at h2
    rw [hJ] at h1
    apply (actualStockCenteredWitness_free_at_interior φ ζ ν hν hP
      (hChart y hv.1) (hConn _ hv.1) hv.1)
    change φ.action (p i k (ν y)) y = φ.action (p j k (ν y) * p i j (ν y)) y
    calc
      _ = S.transition i k y := h0
      _ = S.transition j k (S.transition i j y) := h
      _ = φ.action (p j k (ν y)) (S.transition i j y) := h1.symm
      _ = _ := by rw [←h2,φ.mul]
  have ho : IsOpen U := (S.checked i).window_open.inter
    ((S.checked j).window_open.inter (S.checked k).window_open)
  have hs : E ⊆ actualTriple (range ν) S.windows i j k := fun _ h ↦ ⟨interior_subset h.1,h.2⟩
  exact hD.of_subset_closure ((hp i k).mono (fun _ h ↦ ⟨h.1,h.2.1,h.2.2.2⟩))
    (((hp j k).mono (fun _ h ↦ ⟨h.1,h.2.2⟩)).mul ((hp i j).mono (fun _ h ↦ ⟨h.1,h.2.1,h.2.2.1⟩)))
    hs (actualConvexInteriorCut_approaches hP hi ho)

#print axioms actualNativePhysicalCechReadout_potentials
end CannasHarness.Chapter28ActualNativePhysicalCechReadout
