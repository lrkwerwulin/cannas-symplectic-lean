import CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
import CannasHarness.Chapter28RawCanonicalOrbitFiber

/-! RAW original compact abelian Hamiltonian data constructs the
canonical-patch-independent minimal-coupling POTENTIAL, actual kernel
connection and full-H native symmetry. No H atlas, W, projection,
coframe, quadratic coefficients or potential is a supplied witness.
Closed/basic/nondegenerate two-form descent remains a separate step. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawActualCouplingPotential
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualKernelConnection
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28RawCanonicalOrbitFiber
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

/-- Genuine raw original-action construction. The output is an actual
smooth native product one-form with full-H native pullback symmetry;
it is explicitly not an associated symplectic model existence theorem. -/
theorem exists_raw_actual_coupling_potential
    (ψ : SmoothAction D G E M) (p : M)
    (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt) (hn : (omega p).Nondegenerate)
    (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
      (mfderiv IE IE (ψ.action g) p u) (mfderiv IE IE (ψ.action g) p v) = omega p u v)
    (Hμ : D → M → ℝ) (hdμ : ∀ a, MDifferentiableAt IE 𝓘(ℝ,ℝ) (Hμ a) p)
    (hinv : ∀ a (g : G), Hμ a (ψ.action g p) = Hμ a p)
    (hHam : ∀ (a : D) (v : E), omega p (mfderiv ID IE (fun g : G ↦ ψ.action g p) 1 a) v =
      mfderiv IE 𝓘(ℝ,ℝ) (Hμ a) p v) :
    ∃ (F : ActualOrbitLocalFactorization ψ p) (S : ActualCanonicalOrbitFiber ψ p (omega p)),
      letI := nativeProductChartedSpace (D := D) (G := G)
        (S := (nativeKernelAnnihilator (ψ := ψ) (p := p)) × S.W)
      Form.IsSmooth (actualProductCouplingPotential F S.W (omega p)) ∧
      (∀ h : ↥(ψ.stabilizer p),
        Form.pullback (actualBalancedSourceMap S.W S.slice_invariant h)
            (actualProductCouplingPotential F S.W (omega p)) =
          actualProductCouplingPotential F S.W (omega p)) ∧
      (∀ F' : ActualOrbitLocalFactorization ψ p,
        actualProductCouplingPotential F S.W (omega p) = actualProductCouplingPotential F' S.W (omega p)) := by
  obtain ⟨F⟩ := exists_actual_original_orbit_local_factorization ψ p
  obtain ⟨S⟩ := exists_raw_actual_canonical_orbit_fiber ψ p omega ha hn homega Hμ hdμ hinv hHam
  refine ⟨F,S,actualProductCouplingPotential_smooth F S.W (omega p) S.slice_invariant,?_,?_⟩
  · intro h
    exact actualProductCouplingPotential_full_H S.W S.slice_invariant F omega homega h
  · intro F'
    exact actualProductCouplingPotential_independent F S.W F' (omega p)

end CannasHarness.Chapter28RawActualCouplingPotential
