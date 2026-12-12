import CannasHarness.Chapter28ActualCouplingRadical

/-! Strict raw-input radical construction. The native original orbit
factorization and genuine symplectic slice are constructed from the
original Hamiltonian surface/manifold data; no matching radical or
quotient-model witness is supplied. No whole Delzant claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawActualCouplingRadical
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28ActualBalancedKernelRange
open CannasHarness.Chapter28ActualCouplingRadical
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

/-- Original compact abelian Hamiltonian data constructs a source
coupling whose radical is EXACTLY the injective actual balanced K-range
at every point, of dimension dim K. No quotient or smooth H atlas premise. -/
theorem exists_raw_actual_coupling_exact_radical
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
      ∀ z : G×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W),
        Function.Injective (actualBalancedKernelLinear F S.W S.slice_invariant z) ∧
        Module.finrank ℝ (actualBalancedKernelLinear F S.W S.slice_invariant z).range =
          Module.finrank ℝ (nativeOrbitKernel (ψ := ψ) (p := p)) ∧
        (∀ u : D×((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W),
          (∀ v, actualProductCouplingTwoForm S.W F (omega p) z ![u,v] = 0) ↔
            u ∈ (actualBalancedKernelLinear F S.W S.slice_invariant z).range) := by
  obtain ⟨F⟩ := exists_actual_original_orbit_local_factorization ψ p
  obtain ⟨S⟩ := exists_raw_actual_canonical_orbit_fiber ψ p omega ha hn homega Hμ hdμ hinv hHam
  refine ⟨F,S,?_⟩
  intro z
  refine ⟨actualBalancedKernelLinear_injective F S.W S.slice_invariant z,
    actualBalancedKernelLinear_range_finrank F S.W S.slice_invariant z,?_⟩
  intro u
  exact actualProductCouplingTwoForm_radical_range F S.W S.slice_invariant omega ha homega
    S.slice_nondegenerate z u

end CannasHarness.Chapter28RawActualCouplingRadical
