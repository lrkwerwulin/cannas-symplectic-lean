import CannasHarness.Chapter28ActualNativeCompactCoreGermAtlas
import CannasHarness.Chapter28ActualNativeRefinedCechTerminal

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Topology Manifold
namespace CannasHarness.Chapter28ActualNativeLocalGermCechTerminal
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeLocalGermReadout
open CannasHarness.Chapter28ActualNativeCompactCoreGermAtlas
open CannasHarness.Chapter28ActualNativeRefinedCechTerminal
open CannasHarness.Chapter28ActualStockCenteredFreeOverlap
open CannasHarness.Chapter28ActualPhysicalRadialCover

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

/-- On a correctly covered compact convex actual range, local
scalar germs of the true pair transitions suffice for full native
pasting. No complete original pair readout need be supplied; no
convexity of the original parent windows is required, since the
actual new windows are balls. Original group, moment, and tensors
are not replaced. -/
theorem exists_actualNativeFullPhysicalComparison_ofLocalGerms [T2Space P] [CompactSpace P]
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form)
    (hCover : range ν ⊆ ⋃ i, S.windows i) (hRange : range μ ⊆ range ν)
    (hGerm : ActualNativePhysicalCechGerms φ ζ ν S)
    (hChart : ∀ y : P, ν y ∈ interior (range ν) → ActualStockCenteredWitness φ ν y)
    (hConn : ∀ q ∈ interior (range ν), IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    ∃ e : T, e.source = univ ∧ e.target = univ ∧
      (∀ x : M, ν (e x) = μ x) ∧
      (∀ g : G, ∀ x : M, e (a g x) = φ.action g (e x)) ∧
      (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω x) := by
  obtain ⟨A⟩ := exists_actualNativeCompactCoreGermRefinement φ ζ ν S hν hP hi hCover hGerm
  obtain ⟨_,_,_,_,_,e,he,hs,ht,_⟩ := exists_actualNativeRefinedPhysicalCechPaste
    φ ζ ν hφ hν hP hi A.atlas A.convex_window A.cover hRange A.whole_readout hChart hConn
  have hS (x : M) : x ∈ e.source := hs.symm ▸ mem_univ x
  exact ⟨e,hs,ht,fun x ↦ he.physical_moment x (hS x),
    fun g x ↦ (he.action_source g x (hS x)).2,fun x ↦ he.physical_form x (hS x)⟩

#print axioms exists_actualNativeFullPhysicalComparison_ofLocalGerms
end CannasHarness.Chapter28ActualNativeLocalGermCechTerminal
