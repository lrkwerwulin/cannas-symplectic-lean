import CannasHarness.Chapter28CanonicalAnnSymplecticPullback
import CannasHarness.Chapter28RawSameCanonicalFiberTransport
import CannasHarness.Chapter28CanonicalAnnProductQuotient

/-! Strict raw original-data existence of an ACTUAL ann(K)-product
associated canonical symplectic model. No normal-form, source form,
basicness, quotient-kernel identification, smooth H atlas or external
coupling construction is an input. Original omega comparison is OPEN. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawCanonicalAssociatedModel
open CannasHarness.Smooth
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28SameCanonicalNormalChart
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28UniformAssociatedOrbitTube
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28CanonicalAnnProductProjection
open CannasHarness.Chapter28CanonicalAssociatedSymplecticModel
open CannasHarness.Chapter28CanonicalAnnSymplecticPullback
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local instance annSourceCharts {ψ : SmoothAction D G E M} {p : M} {B : LinearMap.BilinForm ℝ E}
    (S : ActualCanonicalOrbitFiber ψ p B) (hn : B.Nondegenerate)
    (C : ActualStabilizerTransverseChart ψ p
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
    (T : ActualTopologicalAssociatedTube ψ p C) :
    ChartedSpace (D×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W)) (G×annProductOpen S hn C T) :=
  inferInstanceAs (ChartedSpace (ModelProd D ((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W))
    (G×annProductOpen S hn C T))
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

/-- From only original compact abelian Hamiltonian point data, actually
construct the SAME symplectic slice and canonical normal, original tube,
uniform products, actual ann(K) quotient projection, and a genuine
symplectic form whose FULL source pullback is the achieved signed
minimal-coupling tensor. No final original-form equality is asserted. -/
theorem exists_raw_canonical_associated_symplectic_model
    (ψ : SmoothAction D G E M) (p : M)
    (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt) (hn : (omega p).Nondegenerate)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt IE 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), omega p (mfderiv ID IE (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv IE 𝓘(ℝ,ℝ) (Hμ a) p v) :
    ∃ (S : ActualCanonicalOrbitFiber ψ p (omega p))
      (C : ActualStabilizerTransverseChart ψ p
        (mfderiv ID IE (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
      (T : ActualTopologicalAssociatedTube ψ p C) (R : UniformOrbitProduct T),
      letI := tubeChartedSpace T
      letI := tube_isManifold T
      ∃ Ω : SymplecticForm E (TubeQuotient T),
        Form.pullback (E := D×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W))
          (F := E) (annProductProjection S hn C T) Ω.form =
            fun z ↦ actualProductCouplingTwoForm S.W R.factorization (omega p) (annProductInclusion S hn C T z) := by
  obtain ⟨S⟩ := exists_raw_actual_canonical_orbit_fiber ψ p omega ha hn homega Hμ hdμ hinv hHam
  obtain ⟨C,⟨T0⟩⟩ := exists_same_canonical_normal_topological_tube S
  obtain ⟨T,_,_,⟨R⟩⟩ := exists_actual_uniform_associated_subtube ψ p C T0 rfl
  refine ⟨S,C,T,R,?_⟩
  letI := tubeChartedSpace T
  letI := tube_isManifold T
  exact ⟨canonicalAssociatedSymplecticForm S hn C T R.factorization omega rfl ha homega R,
    canonicalAssociatedSymplecticForm_ann_pullback S hn C T R.factorization omega rfl ha homega R⟩

end CannasHarness.Chapter28RawCanonicalAssociatedModel
