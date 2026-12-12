import CannasHarness.Chapter28RawBookToricComplexSlice
/-! Independent literal/native/raw-input audit. No finite-order,
faithful derivative, supplied invariant J, complex module, weight basis,
connected stabilizer or lattice/cone witness is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.ToricSliceWeightBridgeRawAudit.Generic
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28CompactActionNativeJetRigidity
open CannasHarness.Chapter28ActualEffectiveCanonicalSlice
open CannasHarness.Chapter28NativeToricSliceDimension
open CannasHarness.Chapter28ActualSliceHaarMetric
open CannasHarness.Chapter28ActualInvariantSliceComplex
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28ActualNativeComplexSliceRepresentation
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))

local notation "IE" => 𝓘(ℝ,E)
variable [PreconnectedSpace M]
  (hEff : ∀ g : G,(∀ q : M,ψ.action g q=q)→g=1)
  (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E)

example (g : G) (hg : ψ.action g p=p)
    (hD : mfderiv IE IE (ψ.action g) p=ContinuousLinearMap.id ℝ E) : ψ.action g=id := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact actual_compact_element_global_identity ψ p g hg hD
example (g : G) (hg : ψ.action g p=p)
    (hD : mfderiv IE IE (ψ.action g) p=ContinuousLinearMap.id ℝ E) : g=1 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact actual_effective_compact_jet_trivial ψ hEff p g hg hD
example : Function.Injective (stabilizerRepresentation ψ p) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact actual_effective_stabilizerRepresentation_injective ψ hEff p
example : Function.Injective (actualCanonicalSliceRepresentation eta S) :=
  actual_effective_sliceRepresentation_injective eta hPres S hEff
example (h : ↥(ψ.stabilizer p)) (hh : actualCanonicalSliceRepresentation eta S h=1) : h=1 :=
  actual_effective_slice_kernel_trivial eta hPres S hEff h hh
example (h : ↥(ψ.stabilizer p)) (w : S.W) :
    (actualCanonicalSliceRepresentation eta S h w).val=mfderiv IE IE (ψ.action h.val) p w.val :=
  actualCanonicalSliceRepresentation_actual eta S h w
example : 2*Module.finrank ℝ (actualToricOrbitLinear ψ p).range+Module.finrank ℝ S.W=Module.finrank ℝ E :=
  actual_canonical_slice_dimension_balance eta S
example : Module.finrank ℝ S.T=Module.finrank ℝ (actualToricOrbitLinear ψ p).range :=
  actual_canonical_transverse_dimension eta S
example : Module.finrank ℝ S.W=2*Module.finrank ℝ (actualToricOrbitLinear ψ p).ker :=
  actual_toric_slice_twice_native_kernel eta S hHalf
example : S.W=⊥ ↔ (actualToricOrbitLinear ψ p).ker=⊥ :=
  actual_toric_slice_eq_bot_iff_native_kernel_eq_bot eta S hHalf
example (u v : S.W) : actualSliceInvariantMetric eta S u v=actualSliceInvariantMetric eta S v u :=
  actualSliceInvariantMetric_symmetric eta S u v
example (u : S.W) (hu : u≠0) : 0<actualSliceInvariantMetric eta S u u :=
  actualSliceInvariantMetric_positive eta S u hu
example (h : ↥(ψ.stabilizer p)) (u v : S.W) :
    actualSliceInvariantMetric eta S (actualCanonicalSliceRepresentation eta S h u)
      (actualCanonicalSliceRepresentation eta S h v)=actualSliceInvariantMetric eta S u v :=
  actualSliceInvariantMetric_full_H eta S h u v
example (u : S.W) : actualSliceCompatibleJ eta S (actualSliceCompatibleJ eta S u)= -u :=
  actualSliceCompatibleJ_square eta S u
example (u v : S.W) : actualSliceForm eta S u (actualSliceCompatibleJ eta S v)=
    actualSliceForm eta S v (actualSliceCompatibleJ eta S u) := actualSliceCompatibleJ_compatible_symmetric eta S u v
example (u : S.W) (hu : u≠0) : 0<actualSliceForm eta S u (actualSliceCompatibleJ eta S u) :=
  actualSliceCompatibleJ_compatible_positive eta S u hu
example (u v : S.W) : actualSliceForm eta S (actualSliceCompatibleJ eta S u) (actualSliceCompatibleJ eta S v)=
    actualSliceForm eta S u v := actualSliceCompatibleJ_preserves_form eta S u v
example (h : ↥(ψ.stabilizer p)) (u : S.W) :
    actualCanonicalSliceRepresentation eta S h (actualSliceCompatibleJ eta S u)=
      actualSliceCompatibleJ eta S (actualCanonicalSliceRepresentation eta S h u) := actualSliceCompatibleJ_full_H eta hPres S h u
example (w : S.W) : letI : Module ℂ S.W := actualSliceComplexModule eta S
    Complex.I•w=actualSliceCompatibleJ eta S w := actualSliceComplex_I_smul eta S w
example (h : ↥(ψ.stabilizer p)) (w : S.W) : letI : Module ℂ S.W := actualSliceComplexModule eta S
    (actualNativeComplexSliceRepresentation eta hPres S h w).val=mfderiv IE IE (ψ.action h.val) p w.val :=
  actualNativeComplexSliceRepresentation_actual eta hPres S h w
example : letI : Module ℂ S.W := actualSliceComplexModule eta S
    Function.Injective (actualNativeComplexSliceRepresentation eta hPres S) :=
  actual_effective_complexSliceRepresentation_injective eta hPres S hEff
example : letI : Module ℂ S.W := actualSliceComplexModule eta S
    Module.finrank ℂ S.W=Module.finrank ℝ (actualToricOrbitLinear ψ p).ker :=
  actual_toric_complexSlice_dimension eta S hHalf
-- At an ACTUAL common fixed point, complex dimension is the original
-- torus dimension, without assuming a weight list of that cardinality.
example (hFixed : ∀ g : G,ψ.action g p=p) :
    letI : Module ℂ S.W := actualSliceComplexModule eta S
    Module.finrank ℂ S.W=Module.finrank ℝ D := by
  letI : Module ℂ S.W := actualSliceComplexModule eta S
  have hFun : (fun g : G ↦ ψ.action g p)=(fun _ : G ↦ p) := funext hFixed
  have hO : actualToricOrbitLinear ψ p=0 := by
    unfold actualToricOrbitLinear
    rw [hFun,mfderiv_const]
  have h := actual_toric_complexSlice_dimension eta S hHalf
  have hTop : (actualToricOrbitLinear ψ p).ker=⊤ := by
    apply top_unique
    intro a _ha
    change actualToricOrbitLinear ψ p a=0
    rw [hO]
    rfl
  rw [hTop,finrank_top] at h
  exact h
example (hK : (actualToricOrbitLinear ψ p).ker=⊥) :
    letI : Module ℂ S.W := actualSliceComplexModule eta S
    Module.finrank ℂ S.W=0 := by
  letI : Module ℂ S.W := actualSliceComplexModule eta S
  have h := actual_toric_complexSlice_dimension eta S hHalf
  rw [hK,finrank_bot] at h
  exact h
end CannasHarness.ToricSliceWeightBridgeRawAudit.Generic

namespace CannasHarness.ToricSliceWeightBridgeRawAudit.Book
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28CompactActionNativeJetRigidity
open CannasHarness.Chapter28ActualEffectiveCanonicalSlice
open CannasHarness.Chapter28NativeToricSliceDimension
open CannasHarness.Chapter28ActualSliceHaarMetric
open CannasHarness.Chapter28ActualInvariantSliceComplex
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28ActualNativeComplexSliceRepresentation

open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualRadialOrbitTube
open CannasHarness.Chapter28RawHamiltonianOrbitMomentComparison
open CannasHarness.Chapter28RawToricSliceComplexSupport
open CannasHarness.Chapter28RawBookToricComplexSlice
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (psi : SmoothAction D G E M) (eta : SymplecticForm E M)
  (mu : M→D→L[ℝ]ℝ) (ht : IsSymplecticToric psi eta mu) (p : M)


example :
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
    ∃ (S0 : ActualCanonicalOrbitFiber psi p (originalFormBilinear eta.form p))
      (C0 : ActualStabilizerTransverseChart psi p
        (mfderiv ID IE (fun g : G ↦ psi.action g p) 1).range (S0.W ⊔ S0.T))
      (P0 : ActualRadialOrbitTube psi p C0),
      Nonempty (ActualHamiltonianOrbitMomentComparison eta (originalToric_pointPreservation psi eta mu ht) S0 C0 P0 mu) ∧
      Nonempty (ActualToricSliceComplexSupport S0) ∧
      (letI : Module ℂ S0.W := actualSliceComplexModule eta S0
       Function.Injective (actualNativeComplexSliceRepresentation eta
         (originalToric_pointPreservation psi eta mu ht) S0) ∧
       Module.finrank ℂ S0.W=Module.finrank ℝ (actualToricOrbitLinear psi p).ker) := by
  exact exists_raw_book_toric_complex_slice (psi := psi) (eta := eta) (mu := mu) (ht := ht) (p := p)
end CannasHarness.ToricSliceWeightBridgeRawAudit.Book

namespace CannasHarness.ToricSliceWeightBridgeRawAudit.Nonvacuous
open CannasHarness.Chapter28NativeComplexModuleFromJ
-- A literal nonzero REAL two-plane with no preexisting complex module.
-- The constructed i-action rotates (1,0) to the genuine nonzero (0,1).
example : ∃ (J : Module.End ℝ (ℝ×ℝ)) (hJ : ∀ v : ℝ×ℝ,J (J v)= -v),
    letI : Module ℂ (ℝ×ℝ) := nativeJComplexModule J hJ
    Complex.I•((1 : ℝ),(0 : ℝ))=((0 : ℝ),(1 : ℝ)) := by
  let J : Module.End ℝ (ℝ×ℝ) := {
    toFun := fun v ↦ (-v.2,v.1)
    map_add' := by intro x y;ext <;>simp [add_comm]
    map_smul' := by intro r v;ext <;>simp }
  have hJ (v : ℝ×ℝ) : J (J v)= -v := by
    apply Prod.ext <;>rfl
  refine ⟨J,hJ,?_⟩
  letI : Module ℂ (ℝ×ℝ) := nativeJComplexModule J hJ
  exact (nativeJComplex_I_smul J hJ ((1 : ℝ),(0 : ℝ))).trans (by simp [J])
example : ∃ (J : Module.End ℝ (ℝ×ℝ)) (hJ : ∀ v : ℝ×ℝ,J (J v)= -v),
    letI : Module ℂ (ℝ×ℝ) := nativeJComplexModule J hJ
    Module.finrank ℂ (ℝ×ℝ)=1 := by
  let J : Module.End ℝ (ℝ×ℝ) := {
    toFun := fun v ↦ (-v.2,v.1)
    map_add' := by intro x y;ext <;>simp [add_comm]
    map_smul' := by intro r v;ext <;>simp }
  have hJ (v : ℝ×ℝ) : J (J v)= -v := by
    apply Prod.ext <;>rfl
  refine ⟨J,hJ,?_⟩
  letI : Module ℂ (ℝ×ℝ) := nativeJComplexModule J hJ
  have h := nativeJComplex_finrank J hJ
  have hR : Module.finrank ℝ (ℝ×ℝ)=2 := by simp [Module.finrank_prod]
  rw [hR] at h
  omega
end CannasHarness.ToricSliceWeightBridgeRawAudit.Nonvacuous

#print axioms CannasHarness.Chapter28ActualEffectiveCanonicalSlice.actualCanonicalSliceRepresentation_actual
#print axioms CannasHarness.Chapter28ActualEffectiveCanonicalSlice.actual_slice_identity_forces_native_identity
#print axioms CannasHarness.Chapter28ActualEffectiveCanonicalSlice.actual_effective_slice_kernel_trivial
#print axioms CannasHarness.Chapter28ActualEffectiveCanonicalSlice.actual_effective_sliceRepresentation_injective
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceForm_alt
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceMetricOperator_positive
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceFormOperator_skew
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceFormOperator_injective
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceCompatibleJ_square
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceCompatibleJ_positive_pair
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceCompatibleJ_compatible_symmetric
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceCompatibleJ_compatible_positive
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceCompatibleJ_preserves_form
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceCompatibleJ_full_H
#print axioms CannasHarness.Chapter28ActualNativeComplexSliceRepresentation.actualNativeComplexSliceRepresentation_actual
#print axioms CannasHarness.Chapter28ActualNativeComplexSliceRepresentation.actualSliceComplex_I_smul
#print axioms CannasHarness.Chapter28ActualNativeComplexSliceRepresentation.actual_effective_complexSliceRepresentation_injective
#print axioms CannasHarness.Chapter28ActualNativeComplexSliceRepresentation.actual_toric_complexSlice_dimension
#print axioms CannasHarness.Chapter28ActualSliceHaarMetric.actualSliceRepresentation_orbit_continuous
#print axioms CannasHarness.Chapter28ActualSliceHaarMetric.actualSliceInvariantMetric_symmetric
#print axioms CannasHarness.Chapter28ActualSliceHaarMetric.actualSliceInvariantMetric_positive
#print axioms CannasHarness.Chapter28ActualSliceHaarMetric.actualSliceInvariantMetric_full_H
#print axioms CannasHarness.Chapter28CompactActionNativeJetRigidity.actual_compact_element_identity_germ
#print axioms CannasHarness.Chapter28CompactActionNativeJetRigidity.actual_compact_element_global_identity
#print axioms CannasHarness.Chapter28CompactActionNativeJetRigidity.actual_effective_compact_jet_trivial
#print axioms CannasHarness.Chapter28CompactActionNativeJetRigidity.actual_effective_stabilizerRepresentation_injective
#print axioms CannasHarness.Chapter28NativeComplexModuleFromJ.nativeJComplex_smul_formula
#print axioms CannasHarness.Chapter28NativeComplexModuleFromJ.nativeJComplex_I_smul
#print axioms CannasHarness.Chapter28NativeComplexModuleFromJ.nativeJComplex_finrank
#print axioms CannasHarness.Chapter28NativePolarEquivariance.native_metric_polar_conjugation
#print axioms CannasHarness.Chapter28NativeToricSliceDimension.actual_canonical_slice_dimension_balance
#print axioms CannasHarness.Chapter28NativeToricSliceDimension.actual_canonical_transverse_dimension
#print axioms CannasHarness.Chapter28NativeToricSliceDimension.actual_toric_slice_twice_native_kernel
#print axioms CannasHarness.Chapter28NativeToricSliceDimension.actual_toric_slice_eq_bot_iff_native_kernel_eq_bot
#print axioms CannasHarness.Chapter28RawBookToricComplexSlice.exists_raw_book_toric_complex_slice
#print axioms CannasHarness.Chapter28RawToricSliceComplexSupport.originalToric_pointPreservation
#print axioms CannasHarness.Chapter28RawToricSliceComplexSupport.originalToric_moment_invariant
#print axioms CannasHarness.Chapter28RawToricSliceComplexSupport.originalToric_hamiltonian
#print axioms CannasHarness.Chapter28RawToricSliceComplexSupport.actual_original_toric_slice_complex_support
#print axioms CannasHarness.Chapter28RawToricSliceComplexSupport.exists_raw_original_toric_slice_complex_support
#print axioms CannasHarness.Chapter28ActualEffectiveCanonicalSlice.actualCanonicalSliceRepresentation
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceForm
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceMetricOperator
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceFormOperator
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSliceCompatibleJ
#print axioms CannasHarness.Chapter28ActualInvariantSliceComplex.actualSlicePositiveFactor
#print axioms CannasHarness.Chapter28ActualNativeComplexSliceRepresentation.actualSliceComplexModule
#print axioms CannasHarness.Chapter28ActualNativeComplexSliceRepresentation.actualNativeComplexSliceRepresentation
#print axioms CannasHarness.Chapter28ActualSliceHaarMetric.actualCanonicalSliceLinearRepresentation
#print axioms CannasHarness.Chapter28ActualSliceHaarMetric.actualSliceInvariantMetric
#print axioms CannasHarness.Chapter28NativeComplexModuleFromJ.nativeJComplexAlgHom
#print axioms CannasHarness.Chapter28NativeComplexModuleFromJ.nativeJComplexModule
#print axioms CannasHarness.Chapter28NativeComplexModuleFromJ.nativeJComplexScalarTower
#print axioms CannasHarness.Chapter28NativeComplexModuleFromJ.nativeComplexLinearEquivOfCommutes
#print axioms CannasHarness.Chapter28NativeToricSliceDimension.actualToricOrbitLinear
#print axioms CannasHarness.Chapter28RawToricSliceComplexSupport.ActualToricSliceComplexSupport.mk
#print axioms CannasHarness.Chapter28ActualSliceHaarMetric.actualStabilizerMeasurable
#print axioms CannasHarness.Chapter28ActualSliceHaarMetric.actualStabilizerBorel
#print axioms CannasHarness.Chapter28RawToricSliceComplexSupport.ActualToricSliceComplexSupport.faithful_full_H
#print axioms CannasHarness.Chapter28RawToricSliceComplexSupport.ActualToricSliceComplexSupport.native_dimension
#print axioms CannasHarness.Chapter28RawToricSliceComplexSupport.ActualToricSliceComplexSupport.square_neg
#print axioms CannasHarness.Chapter28RawToricSliceComplexSupport.ActualToricSliceComplexSupport.compatible_symmetric
#print axioms CannasHarness.Chapter28RawToricSliceComplexSupport.ActualToricSliceComplexSupport.compatible_positive
#print axioms CannasHarness.Chapter28RawToricSliceComplexSupport.ActualToricSliceComplexSupport.actual_full_H_commutes
