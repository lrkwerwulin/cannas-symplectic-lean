import CannasHarness.Chapter28SameCanonicalNormalChart

/-! Strict original-data construction aligning the actual product
coupling fiber with the SAME canonical original transverse normal.
No quotient-projection kernel equality or descended form is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawSameCanonicalFiberTransport
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28CanonicalNormalFiberTransport
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28SameCanonicalNormalChart
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

/-- Native original pointwise Hamiltonian data constructs SAME S,
normal W+T, actual full-H chart/tube and literal ann(K)×W transport.
Its true open-domain smooth slice and exact jet are outputs. -/
theorem exists_raw_same_canonical_fiber_transport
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
        (mfderiv ID IE (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T)),
      Nonempty (ActualTopologicalAssociatedTube ψ p C) ∧
      (0 : (nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W) ∈
        canonicalTransportedSliceDomain S hn C ∧
      IsOpen (canonicalTransportedSliceDomain S hn C) ∧
      ContMDiffOn 𝓘(ℝ,(nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W) IE ∞
        (canonicalTransportedSlice S hn C) (canonicalTransportedSliceDomain S hn C) ∧
      canonicalTransportedSlice S hn C 0 = p ∧
      (mfderiv 𝓘(ℝ,(nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W) IE
        (canonicalTransportedSlice S hn C) 0 :
        ((nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W) →L[ℝ] E) =
        (S.W ⊔ S.T).subtypeL.comp (canonicalNormalFiberEquiv S hn).toContinuousLinearMap ∧
      (∀ (h : ↥(ψ.stabilizer p)) (s : (nativeKernelAnnihilator (ψ := ψ) (p := p))×S.W),
        s ∈ canonicalTransportedSliceDomain S hn C →
        (s.1,⟨stabilizerRepresentation ψ p h s.2.val,S.slice_invariant h s.2⟩) ∈
            canonicalTransportedSliceDomain S hn C ∧
          canonicalTransportedSlice S hn C
            (s.1,⟨stabilizerRepresentation ψ p h s.2.val,S.slice_invariant h s.2⟩) =
            ψ.action h.val (canonicalTransportedSlice S hn C s)) := by
  obtain ⟨S⟩ := exists_raw_actual_canonical_orbit_fiber ψ p omega ha hn homega Hμ hdμ hinv hHam
  obtain ⟨C,hTube⟩ := exists_same_canonical_normal_topological_tube S
  refine ⟨S,C,hTube,canonicalTransportedSliceDomain_zero S hn C,
    canonicalTransportedSliceDomain_open S hn C,canonicalTransportedSlice_smoothOn S hn C,
    canonicalTransportedSlice_zero S hn C,canonicalTransportedSlice_native_jet S hn C,?_⟩
  intro h s hs
  exact canonicalTransportedSlice_full_H S hn C h s hs

end CannasHarness.Chapter28RawSameCanonicalFiberTransport
