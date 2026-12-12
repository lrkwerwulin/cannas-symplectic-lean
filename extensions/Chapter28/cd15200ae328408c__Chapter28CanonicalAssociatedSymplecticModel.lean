import CannasHarness.Chapter28CanonicalCouplingBasic

/-! Genuine closed nondegenerate canonical associated model on the
unchanged actual quotient, constructed from original compact Hamiltonian
geometry. This is NOT the nonlinear comparison with original omega. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CanonicalAssociatedSymplecticModel
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28NativeBasicTwoTensors
open CannasHarness.Chapter28ActualClosedBasicReduction
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalTransportedCouplingSource
open CannasHarness.Chapter28CanonicalCouplingBasic
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} {B : LinearMap.BilinForm ℝ E}
  (S : ActualCanonicalOrbitFiber ψ p B) (hn : B.Nondegenerate)
  (C : ActualStabilizerTransverseChart ψ p
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
  (T : ActualTopologicalAssociatedTube ψ p C)
local notation "N" => (S.W ⊔ S.T : Submodule ℝ E)
local notation "Y" => D×N
local instance oldSourceCharts : ChartedSpace Y (G×normalOpen T) := associatedSourceChartedSpace T
variable (F : ActualOrbitLocalFactorization ψ p)
  (omega : M → LinearMap.BilinForm ℝ E) (hBp : omega p = B) (ha : B.IsAlt)
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
  (R : UniformOrbitProduct T)

omit [IsMulCommutative G] in
/-- Actual canonical source is smooth on the full original source. -/
theorem canonicalOldCoupling_smoothOn_univ :
    Form.IsSmoothOn (canonicalOldCouplingTwoForm S hn C T F) univ := by
  have hs := (canonicalOldCouplingTwoForm_smooth_closed S hn C T F).1
  intro q y hy
  exact (hs q y hy.1).mono inter_subset_left

include omega hBp ha homega R in
/-- CONSTRUCTED native canonical symplectic model. Connection, quadratic
slice momentum, source tensor, actual quotient and its radical matching
are already derived, and none is supplied as a matching witness. -/
def canonicalAssociatedSymplecticForm :
    letI := tubeChartedSpace T
    letI := tube_isManifold T
    SymplecticForm E (TubeQuotient T) :=
  actualReducedSymplecticForm T R (canonicalOldCouplingTwoForm S hn C T F)
    (canonicalOldCoupling_basic S hn C T F omega hBp ha homega R)
    (canonicalOldCoupling_smoothOn_univ S hn C T F)
    (canonicalOldCouplingTwoForm_smooth_closed S hn C T F).2
    (fun z u hu ↦ (canonicalOldCoupling_radical_iff S hn C T F omega hBp ha homega R z u).mp hu)

include omega hBp ha homega R in
/-- Exact native source pullback of the genuine descended canonical
symplectic form on the unchanged actual associated quotient. -/
theorem canonicalAssociatedSymplecticForm_pullback :
    letI := tubeChartedSpace T
    letI := tube_isManifold T
    Form.pullback (E := Y) (F := E) (tubeProjection T)
      (canonicalAssociatedSymplecticForm S hn C T F omega hBp ha homega R).form =
        canonicalOldCouplingTwoForm S hn C T F :=
  actualReducedSymplecticForm_pullback T R (canonicalOldCouplingTwoForm S hn C T F)
    (canonicalOldCoupling_basic S hn C T F omega hBp ha homega R)
    (canonicalOldCoupling_smoothOn_univ S hn C T F)
    (canonicalOldCouplingTwoForm_smooth_closed S hn C T F).2
    (fun z u hu ↦ (canonicalOldCoupling_radical_iff S hn C T F omega hBp ha homega R z u).mp hu)

end CannasHarness.Chapter28CanonicalAssociatedSymplecticModel
