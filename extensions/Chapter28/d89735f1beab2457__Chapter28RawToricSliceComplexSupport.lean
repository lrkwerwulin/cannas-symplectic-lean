import CannasHarness.Chapter28ActualInvariantSliceComplex
import CannasHarness.Chapter28NativeToricSliceDimension
import CannasHarness.CodexAIGCToric

/-! RAW ORIGINAL book toric hypotheses produce the actual full-H
faithful symplectic slice of exact dimension 2dimK and its genuinely
constructed invariant compatible complex operator. No basis, weights,
connected stabilizer, integral lattice identification or cone is input.
This necessary 28.2 manifold-to-polytope ingredient is not the theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RawToricSliceComplexSupport
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison
open CannasHarness.Chapter28OriginalComparisonMomentDifferential
open CannasHarness.Chapter28ActualEffectiveCanonicalSlice
open CannasHarness.Chapter28NativeToricSliceDimension
open CannasHarness.Chapter28ActualInvariantSliceComplex
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (psi : SmoothAction D G E M) (eta : SymplecticForm E M)
  (mu : M→D→L[ℝ]ℝ) (ht : IsSymplecticToric psi eta mu) (p : M)

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [ConnectedSpace G] [T2Space M] in
include ht in
/-- Pointwise tensor preservation is extracted from the ACTUAL book
form-pullback hypothesis, not introduced as an extra geometric input. -/
theorem originalToric_pointPreservation (g : G) (x : M) (u v : E) :
    eta.form (psi.action g x) ![mfderiv IE IE (psi.action g) x u,mfderiv IE IE (psi.action g) x v]=eta.form x ![u,v] := by
  have h := congrArg (fun beta : Form E M 2 ↦ beta x ![u,v]) (ht.preserves_form g)
  unfold Form.pullback at h
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h
  have he : (mfderiv IE IE (psi.action g) x) ∘ (![u,v] : Fin 2→E)=
      ![mfderiv IE IE (psi.action g) x u,mfderiv IE IE (psi.action g) x v] := by
    funext j
    fin_cases j <;> rfl
  rwa [he] at h

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [ConnectedSpace G] [T2Space M] in
include ht in
/-- Native full-group moment invariance is DERIVED from the original
moment-map equivariance and actual abelian conjugation differential. -/
theorem originalToric_moment_invariant (g : G) (x : M) : mu (psi.action g x)=mu x := by
  apply ContinuousLinearMap.ext
  intro a
  have he := ht.moment_map.equivariant g x a
  have hAdj : adjointAtOne (D := D) g⁻¹ a=a := by
    have hFun : (fun h : G ↦ g⁻¹*h*(g⁻¹)⁻¹)=id := by
      funext h
      simp [mul_comm]
    unfold adjointAtOne
    rw [hFun,mfderiv_id]
    rfl
  exact he.trans (congrArg (mu x) hAdj)

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [ConnectedSpace G] [T2Space M] in
include ht in
/-- The ACTUAL all-point Hamiltonian equation, with the SAME positive
sign, follows from the book's native moment-map structure. -/
theorem originalToric_hamiltonian (a : D) (x : M) (v : E) :
    (show E [⋀^Fin 2]→L[ℝ]ℝ from eta.form x) ![actualOriginalGenerator (E := E) (ψ := psi) a x,v]=
      mfderiv IE IR (fun y : M ↦ mu y a) x v :=
  (ht.moment_map.hamiltonian a x v).symm

variable {psi eta p}
  (S : ActualCanonicalOrbitFiber psi p (originalFormBilinear eta.form p))

/-- All objects in these fields are the actually constructed native ones.
There are deliberately NO assumed/claimed weight-basis or lattice fields. -/
structure ActualToricSliceComplexSupport where
  faithful_full_H : Function.Injective (actualCanonicalSliceRepresentation eta S)
  native_dimension : Module.finrank ℝ S.W=2*Module.finrank ℝ (actualToricOrbitLinear psi p).ker
  square_neg : ∀ u : S.W,actualSliceCompatibleJ eta S (actualSliceCompatibleJ eta S u)= -u
  compatible_symmetric : ∀ u v : S.W,actualSliceForm eta S u (actualSliceCompatibleJ eta S v)=
    actualSliceForm eta S v (actualSliceCompatibleJ eta S u)
  compatible_positive : ∀ u : S.W,u≠0→0<actualSliceForm eta S u (actualSliceCompatibleJ eta S u)
  actual_full_H_commutes : ∀ h : ↥(psi.stabilizer p),∀ u : S.W,
    actualCanonicalSliceRepresentation eta S h (actualSliceCompatibleJ eta S u)=
      actualSliceCompatibleJ eta S (actualCanonicalSliceRepresentation eta S h u)

omit [T2Space G] [ConnectedSpace G] in
include ht in
/-- Original toric effectivity and dimension DISCHARGE the two key
slice inputs; actual invariant compatible J is internally constructed. -/
theorem actual_original_toric_slice_complex_support : Nonempty (ActualToricSliceComplexSupport S) := by
  exact ⟨{
    faithful_full_H := actual_effective_sliceRepresentation_injective eta (originalToric_pointPreservation psi eta mu ht) S ht.effective
    native_dimension := actual_toric_slice_twice_native_kernel eta S ht.half_dimension
    square_neg := actualSliceCompatibleJ_square eta S
    compatible_symmetric := actualSliceCompatibleJ_compatible_symmetric eta S
    compatible_positive := actualSliceCompatibleJ_compatible_positive eta S
    actual_full_H_commutes := actualSliceCompatibleJ_full_H eta (originalToric_pointPreservation psi eta mu ht) S }⟩

omit S [T2Space G] [ConnectedSpace G] in
include ht in
/-- RAW ORIGINAL toric manifold (Definition27.4 / print177 paragraph)
and ANY point: actual canonical orbit model, actual normalized
Hamiltonian comparison, and faithful true full-H symplectic slice with
exact toric dimension and invariant compatible complex operator.
NO model/chart/slice/flow/weights/basis/lattice/cone witness is supplied.
This does NOT assert global Delzant28.2 or a proved polyhedral cone. -/
theorem exists_raw_original_toric_slice_complex_support :
    ∃ (S0 : ActualCanonicalOrbitFiber psi p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart psi p
        (mfderiv ID IE (fun g : G ↦ psi.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube psi p C0),
      Nonempty (ActualHamiltonianOrbitMomentComparison eta (originalToric_pointPreservation psi eta mu ht) S0 C0 P0 mu) ∧
      Nonempty (ActualToricSliceComplexSupport S0) := by
  obtain ⟨S0,C0,P0,hK⟩ := exists_raw_original_hamiltonian_orbit_moment_comparison eta
    (originalToric_pointPreservation psi eta mu ht) mu ht.moment_map.smooth
    (originalToric_hamiltonian psi eta mu ht) (originalToric_moment_invariant psi eta mu ht)
  exact ⟨S0,C0,P0,hK,actual_original_toric_slice_complex_support mu ht S0⟩

end CannasHarness.Chapter28RawToricSliceComplexSupport
