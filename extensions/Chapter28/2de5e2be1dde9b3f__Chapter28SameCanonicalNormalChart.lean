import CannasHarness.Chapter28CanonicalNormalFiberTransport
import CannasHarness.Chapter28ActualTopologicalAssociatedTube

/-! The native transverse-chart/tube suppliers are instantiated at the
SAME actual canonical normal W+T. The new ann(K)×W chart uses the actual
momentum inversion transport, not an arbitrary metric projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28SameCanonicalNormalChart
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeContinuousAnnihilatorTransport
open CannasHarness.Chapter28CanonicalNormalFiberTransport
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  {B : LinearMap.BilinForm ℝ E} (S : ActualCanonicalOrbitFiber ψ p B)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×S.W

omit [FiniteDimensional ℝ D] in
/-- Genuinely construct the H-equivariant native transverse chart for
THIS SAME canonical S normal, not a second independently chosen W/T. -/
theorem exists_same_canonical_normal_chart :
    Nonempty (ActualStabilizerTransverseChart ψ p ((mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range) (S.W ⊔ S.T : Submodule ℝ E)) :=
  exists_actual_stabilizer_transverse_chart ψ p ((mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range) (S.W ⊔ S.T : Submodule ℝ E)
    (canonical_normal_complement S) (canonical_normal_full_H S)

/-- The actual native topological orbit-tube supplier applies to THIS
SAME canonical normal; its relation remains the original full-H action. -/
theorem exists_same_canonical_normal_topological_tube :
    ∃ C : ActualStabilizerTransverseChart ψ p ((mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range) (S.W ⊔ S.T : Submodule ℝ E),
      Nonempty (ActualTopologicalAssociatedTube ψ p C) := by
  obtain ⟨C⟩ := exists_same_canonical_normal_chart S
  exact ⟨C,exists_actual_topological_associated_tube ψ p C rfl⟩

variable (hn : B.Nondegenerate) (C : ActualStabilizerTransverseChart ψ p ((mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1).range) (S.W ⊔ S.T : Submodule ℝ E))

/-- Exact actual transported slice map into the original M. -/
def canonicalTransportedSlice (s : Fiber) : M :=
  C.chart.symm (canonicalNormalFiberEquiv S hn s).val

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- The new native slice passes through the original point p. -/
theorem canonicalTransportedSlice_zero : canonicalTransportedSlice S hn C 0 = p := by
  change C.chart.symm (canonicalNormalFiberEquiv S hn (0 : Fiber)).val = p
  rw [map_zero]
  exact C.inverse_center

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Actual new parameter slice native derivative is precisely the
constructed original normal inclusion composed with the genuine
momentum inverse, not a supplied comparison differential. -/
theorem canonicalTransportedSlice_native_jet :
    (mfderiv 𝓘(ℝ,Fiber) 𝓘(ℝ,E) (canonicalTransportedSlice S hn C) 0 : Fiber →L[ℝ] E) =
      ((S.W ⊔ S.T : Submodule ℝ E)).subtypeL.comp (canonicalNormalFiberEquiv S hn).toContinuousLinearMap := by
  let e := (canonicalNormalFiberEquiv S hn).toContinuousLinearMap
  let sigma : (S.W ⊔ S.T : Submodule ℝ E) → M := fun v ↦ C.chart.symm v.val
  have hSigma : MDifferentiableAt 𝓘(ℝ,(S.W ⊔ S.T : Submodule ℝ E)) 𝓘(ℝ,E) sigma 0 :=
    ((C.slice_smooth 0 C.slice_domain_zero).contMDiffAt
      (C.slice_domain_open.mem_nhds C.slice_domain_zero)).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ,Fiber) 𝓘(ℝ,(S.W ⊔ S.T : Submodule ℝ E)) e 0 := by
    have h := ContinuousLinearMap.differentiableAt (𝕜 := ℝ) (E := Fiber) (F := (S.W ⊔ S.T : Submodule ℝ E)) e (x := 0)
    exact h.mdifferentiableAt
  have hE : e (0 : Fiber) = 0 := map_zero e
  have hSigAt : MDifferentiableAt 𝓘(ℝ,(S.W ⊔ S.T : Submodule ℝ E)) 𝓘(ℝ,E) sigma (e 0) := hE.symm ▸ hSigma
  have hChain := mfderiv_comp (0 : Fiber) hSigAt he
  have hSigmaJet : (mfderiv 𝓘(ℝ,(S.W ⊔ S.T : Submodule ℝ E)) 𝓘(ℝ,E) sigma (e 0) : (S.W ⊔ S.T : Submodule ℝ E) →L[ℝ] E) = ((S.W ⊔ S.T : Submodule ℝ E)).subtypeL := by
    rw [hE]
    exact C.slice_native_derivative
  have hEJet : (mfderiv 𝓘(ℝ,Fiber) 𝓘(ℝ,(S.W ⊔ S.T : Submodule ℝ E)) e 0 : Fiber →L[ℝ] (S.W ⊔ S.T : Submodule ℝ E)) = e := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := Fiber) (F := (S.W ⊔ S.T : Submodule ℝ E)) e
  change (mfderiv 𝓘(ℝ,Fiber) 𝓘(ℝ,E) (canonicalTransportedSlice S hn C) 0 : Fiber →L[ℝ] E) =
    (mfderiv 𝓘(ℝ,(S.W ⊔ S.T : Submodule ℝ E)) 𝓘(ℝ,E) sigma (e 0)).comp (mfderiv 𝓘(ℝ,Fiber) 𝓘(ℝ,(S.W ⊔ S.T : Submodule ℝ E)) e 0) at hChain
  rw [hSigmaJet,hEJet] at hChain
  exact hChain

/-- The actual transported native chart domain, not an assumed common neighborhood. -/
def canonicalTransportedSliceDomain : Set Fiber :=
  {s | (canonicalNormalFiberEquiv S hn s).val ∈ C.chart.target}

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- The transported domain is genuinely open. -/
theorem canonicalTransportedSliceDomain_open : IsOpen (canonicalTransportedSliceDomain S hn C) :=
  C.chart.open_target.preimage
    ((S.W ⊔ S.T : Submodule ℝ E).subtypeL.continuous.comp (canonicalNormalFiberEquiv S hn).continuous)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- It contains the actual zero normal coordinate. -/
theorem canonicalTransportedSliceDomain_zero : (0 : Fiber) ∈ canonicalTransportedSliceDomain S hn C := by
  change (canonicalNormalFiberEquiv S hn (0 : Fiber)).val ∈ C.chart.target
  rw [map_zero]
  exact C.slice_domain_zero

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- Actual native C-infinity on the constructed true open window. -/
theorem canonicalTransportedSlice_smoothOn :
    ContMDiffOn 𝓘(ℝ,Fiber) 𝓘(ℝ,E) ∞ (canonicalTransportedSlice S hn C)
      (canonicalTransportedSliceDomain S hn C) := by
  have hE : ContMDiff 𝓘(ℝ,Fiber) 𝓘(ℝ,(S.W ⊔ S.T : Submodule ℝ E)) ∞
      (canonicalNormalFiberEquiv S hn) := by
    have h := ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := Fiber) (F := (S.W ⊔ S.T : Submodule ℝ E))
      (n := ∞) (canonicalNormalFiberEquiv S hn)
    exact h.contMDiff
  exact C.slice_smooth.comp hE.contMDiffOn (fun _ hs ↦ hs)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- The ACTUAL original H action preserves this true chart window and
intertwines the new transported slice with the original M action. -/
theorem canonicalTransportedSlice_full_H
    (h : ↥(ψ.stabilizer p)) (s : Fiber) (hs : s ∈ canonicalTransportedSliceDomain S hn C) :
    (s.1,⟨stabilizerRepresentation ψ p h s.2.val,S.slice_invariant h s.2⟩) ∈
        canonicalTransportedSliceDomain S hn C ∧
      canonicalTransportedSlice S hn C
        (s.1,⟨stabilizerRepresentation ψ p h s.2.val,S.slice_invariant h s.2⟩) =
        ψ.action h.val (canonicalTransportedSlice S hn C s) := by
  obtain ⟨v,hv,hvt,hEq⟩ := C.slice_equivariant h (canonicalNormalFiberEquiv S hn s) hs
  have ht := canonicalNormalFiberEquiv_full_H S hn h s.1 s.2
  have he : canonicalNormalFiberEquiv S hn
      (s.1,⟨stabilizerRepresentation ψ p h s.2.val,S.slice_invariant h s.2⟩) = v :=
    Subtype.ext (ht.trans hv.symm)
  constructor
  · change (canonicalNormalFiberEquiv S hn
      (s.1,⟨stabilizerRepresentation ψ p h s.2.val,S.slice_invariant h s.2⟩)).val ∈ C.chart.target
    rw [he]
    exact hvt
  · change C.chart.symm (canonicalNormalFiberEquiv S hn
      (s.1,⟨stabilizerRepresentation ψ p h s.2.val,S.slice_invariant h s.2⟩)).val = _
    rw [he]
    exact hEq

end CannasHarness.Chapter28SameCanonicalNormalChart
