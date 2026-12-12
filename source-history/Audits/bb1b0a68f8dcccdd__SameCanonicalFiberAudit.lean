import CannasHarness.Chapter28RawSameCanonicalFiberTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeContinuousAnnihilatorTransport
open CannasHarness.Chapter28CanonicalNormalFiberTransport
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28SameCanonicalNormalChart
open CannasHarness.Chapter28RawSameCanonicalFiberTransport
section ExactNativeFiber
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  (ψ : SmoothAction D G E M) (p : M)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
omit [FiniteDimensional ℝ E] in
--1. Literal algebraic covector evaluation unchanged, continuous derivative not supplied.
example (ell : (nativeOrbitKernel (ψ := ψ) (p := p)).dualAnnihilator) (a : D) :
    (nativeAnnihilatorAlgebraicContinuous ψ p ell).val a = ell.val a :=
  nativeAnnihilatorAlgebraicContinuous_apply ψ p ell a
variable {B : LinearMap.BilinForm ℝ E} (S : ActualCanonicalOrbitFiber ψ p B) (hn : B.Nondegenerate)
--2. Exact original positive Hamiltonian pairing for inverse actual T coordinate.
example (ell : AnnK) (a : D) :
    B (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1 a)
      ((canonicalContinuousMomentum S hn).symm ell).val = ell.val a :=
  canonicalContinuousMomentum_inverse_pairing S hn ell a
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
--3. SAME S complement and disjointness, not an independent metric normal.
example : IsCompl (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T) ∧
    Disjoint S.T S.W := ⟨canonical_normal_complement S,canonical_transverse_slice_disjoint S⟩
--4. Transport is actual inverse-momentum plus actual W vector in original E.
example (ell : AnnK) (w : S.W) :
    (canonicalNormalFiberEquiv S hn (ell,w)).val =
      ((canonicalContinuousMomentum S hn).symm ell).val+w.val :=
  canonicalNormalFiberEquiv_apply S hn ell w
--5. Every actual H component, with actual original derivative unchanged.
example (h : ↥(ψ.stabilizer p)) (ell : AnnK) (w : S.W) :
    (canonicalNormalFiberEquiv S hn
      (ell,⟨stabilizerRepresentation ψ p h w.val,S.slice_invariant h w⟩)).val =
      stabilizerRepresentation ψ p h (canonicalNormalFiberEquiv S hn (ell,w)).val :=
  canonicalNormalFiberEquiv_full_H S hn h ell w
variable [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
--6. Actual transverse chart/tube are chosen at THIS SAME canonical normal.
example : ∃ C : ActualStabilizerTransverseChart ψ p
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T),
      Nonempty (ActualTopologicalAssociatedTube ψ p C) :=
  exists_same_canonical_normal_topological_tube S
variable (C : ActualStabilizerTransverseChart ψ p
  (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range (S.W ⊔ S.T))
omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
--7. True open-domain smoothness and actual original base point, not supplied chart matching.
example : IsOpen (canonicalTransportedSliceDomain S hn C) ∧
    (0 : AnnK×S.W) ∈ canonicalTransportedSliceDomain S hn C ∧
    ContMDiffOn 𝓘(ℝ,AnnK×S.W) 𝓘(ℝ,E) ∞ (canonicalTransportedSlice S hn C)
      (canonicalTransportedSliceDomain S hn C) ∧ canonicalTransportedSlice S hn C 0 = p :=
  ⟨canonicalTransportedSliceDomain_open S hn C,canonicalTransportedSliceDomain_zero S hn C,
    canonicalTransportedSlice_smoothOn S hn C,canonicalTransportedSlice_zero S hn C⟩
omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
--8. Native jet uses actual normal inclusion and constructed momentum transport.
example : (mfderiv 𝓘(ℝ,AnnK×S.W) 𝓘(ℝ,E) (canonicalTransportedSlice S hn C) 0 :
      (AnnK×S.W) →L[ℝ] E) =
      (S.W ⊔ S.T).subtypeL.comp (canonicalNormalFiberEquiv S hn).toContinuousLinearMap :=
  canonicalTransportedSlice_native_jet S hn C
end ExactNativeFiber
section OriginalRawHamiltonian
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

--9. Raw ORIGINAL geometry, SAME S,C/tube, no supplied transport/chart jet/slice/tube witnesses.
example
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
            ψ.action h.val (canonicalTransportedSlice S hn C s)) :=
  exists_raw_same_canonical_fiber_transport ψ p omega ha hn homega Hμ hdμ hinv hHam

end OriginalRawHamiltonian

#print axioms CannasHarness.Chapter28CanonicalNormalFiberTransport.canonicalNormalFiberEquiv
#print axioms CannasHarness.Chapter28CanonicalNormalFiberTransport.canonicalNormalFiberEquiv_apply
#print axioms CannasHarness.Chapter28CanonicalNormalFiberTransport.canonicalNormalFiberEquiv_full_H
#print axioms CannasHarness.Chapter28CanonicalNormalFiberTransport.canonicalNormalSum
#print axioms CannasHarness.Chapter28CanonicalNormalFiberTransport.canonicalNormalSumEquiv
#print axioms CannasHarness.Chapter28CanonicalNormalFiberTransport.canonicalNormalSum_bijective
#print axioms CannasHarness.Chapter28CanonicalNormalFiberTransport.canonical_normal_complement
#print axioms CannasHarness.Chapter28CanonicalNormalFiberTransport.canonical_normal_full_H
#print axioms CannasHarness.Chapter28CanonicalNormalFiberTransport.canonical_transverse_slice_disjoint
#print axioms CannasHarness.Chapter28NativeContinuousAnnihilatorTransport.canonicalContinuousMomentum
#print axioms CannasHarness.Chapter28NativeContinuousAnnihilatorTransport.canonicalContinuousMomentum_apply
#print axioms CannasHarness.Chapter28NativeContinuousAnnihilatorTransport.canonicalContinuousMomentum_inverse_pairing
#print axioms CannasHarness.Chapter28NativeContinuousAnnihilatorTransport.nativeAnnihilatorAlgebraicContinuous
#print axioms CannasHarness.Chapter28NativeContinuousAnnihilatorTransport.nativeAnnihilatorAlgebraicContinuous_apply
#print axioms CannasHarness.Chapter28RawSameCanonicalFiberTransport.exists_raw_same_canonical_fiber_transport
#print axioms CannasHarness.Chapter28SameCanonicalNormalChart.canonicalTransportedSlice
#print axioms CannasHarness.Chapter28SameCanonicalNormalChart.canonicalTransportedSliceDomain
#print axioms CannasHarness.Chapter28SameCanonicalNormalChart.canonicalTransportedSliceDomain_open
#print axioms CannasHarness.Chapter28SameCanonicalNormalChart.canonicalTransportedSliceDomain_zero
#print axioms CannasHarness.Chapter28SameCanonicalNormalChart.canonicalTransportedSlice_full_H
#print axioms CannasHarness.Chapter28SameCanonicalNormalChart.canonicalTransportedSlice_native_jet
#print axioms CannasHarness.Chapter28SameCanonicalNormalChart.canonicalTransportedSlice_smoothOn
#print axioms CannasHarness.Chapter28SameCanonicalNormalChart.canonicalTransportedSlice_zero
#print axioms CannasHarness.Chapter28SameCanonicalNormalChart.exists_same_canonical_normal_chart
#print axioms CannasHarness.Chapter28SameCanonicalNormalChart.exists_same_canonical_normal_topological_tube
