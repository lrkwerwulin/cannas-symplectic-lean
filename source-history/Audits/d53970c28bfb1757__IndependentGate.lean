import CannasHarness.Chapter27ActualFixedLocusCoordinates
import CannasHarness.Chapter27NativeCriticalHessianContraction
import CannasHarness.Chapter27NativeComplexKernelParity
import CannasHarness.Chapter27ActualTangentGeneratorKernel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology Matrix
open scoped Manifold ContDiff
namespace CannasA1Raw
open CannasHarness.Smooth
open Ch27MorseFixed Ch27MorseHessian Ch27MorseLinear Ch27MorseGenerator
open CannasHarness.Chapter28CompactFixedTangentAverage

section Fixed
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

--1: the ambient coordinates are constructed from the original action.
theorem raw_fixed_neighborhood (ψ : SmoothAction D G E M) (p : M)
    (hp : ∀ g : G, ψ.action g p = p) :
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target ∧
      ∀ q ∈ e.source, (∀ g : G, ψ.action g q = q) ↔
        ∀ g : G, fixedTangentRepresentation ψ p hp g (e q) = e q := by
  obtain ⟨e,hpE,he0,hf,hi,_hInv,hl,_H,_hF,_hI⟩ := exists_actual_fixed_locus_coordinates ψ p hp
  exact ⟨e,hpE,he0,hf,hi,hl⟩

--2: genuine inherited-subtype topology, and exact maps both ways.
theorem raw_fixed_homeomorphism (ψ : SmoothAction D G E M) (p : M)
    (hp : ∀ g : G, ψ.action g p = p) :
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧
      ∃ H : {q : originalFixedSet ψ // (q : M) ∈ e.source} ≃ₜ
          {v : fixedVectorSubspace (fixedTangentRepresentation ψ p hp) // (v : E) ∈ e.target},
        (∀ q, ((H q).1 : E) = e (q.1 : M)) ∧
        (∀ v, ((H.symm v).1 : M) = e.symm (v.1 : E)) := by
  obtain ⟨e,hpE,_he0,_hf,_hi,_hInv,_hl,H,hF,hI⟩ := exists_actual_fixed_locus_coordinates ψ p hp
  exact ⟨e,hpE,H,hF,hI⟩

--3: native generator kernel, not an assumed normal-space identification.
omit [CompleteSpace E] [IsTopologicalGroup G] in
theorem raw_original_generator [PreconnectedSpace G] (ψ : SmoothAction D G E M) (p : M)
    (hp : ∀ g : G, ψ.action g p = p) (hdim : Module.finrank ℝ D = 1)
    (X : D) (hX : X ≠ 0) :
    (nativeLinearGenerator (fixedTangentRepresentation ψ p hp) X).ker =
      fixedVectorSubspace (fixedTangentRepresentation ψ p hp) :=
  original_tangent_generator_kernel ψ p hp hdim X hX

--4: starts with the ACTUAL moment component being critical, no supplied fixed locus.
theorem raw_original_critical_chart [PreconnectedSpace G] [FiniteDimensional ℝ E]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : (show E →L[ℝ] ℝ from
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p) = 0) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ∀ q ∈ e.source, (show E →L[ℝ] ℝ from
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun z => μ z X) q) = 0 ↔
        nativeLinearGenerator (fixedTangentRepresentation ψ p hpFix) X (e q) = 0 := by
  obtain ⟨hpFix,e,hpE,he0,_hf,_hi,_hInv,hl,_H,_hF,_hI⟩ :=
    exists_actual_circle_critical_locus_coordinates ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,e,hpE,he0,hl⟩

--5: the exact native chart inverse is retained on the actual critical set.
theorem raw_critical_inverse [PreconnectedSpace G] [FiniteDimensional ℝ E]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧
    ∃ H : {q : momentCriticalSet (E := E) μ X // (q : M) ∈ e.source} ≃ₜ
        {v : (nativeLinearGenerator (fixedTangentRepresentation ψ p hpFix) X).ker // (v : E) ∈ e.target},
      (∀ q, ((H q).1 : E) = e (q.1 : M)) ∧
      (∀ v, ((H.symm v).1 : M) = e.symm (v.1 : E)) := by
  obtain ⟨hpFix,e,hpE,_he0,_hf,_hi,_hInv,_hl,H,hF,hI⟩ :=
    exists_actual_circle_critical_locus_coordinates ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,e,hpE,H,hF,hI⟩
end Fixed

section Closed
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
--6: closedness of the genuine native fixed-vector subspace.
theorem raw_closed_fixed_vectors (R : G →* (E ≃L[ℝ] E)) :
    IsClosed (fixedVectorSubspace R : Set E) := fixedVectorSubspace_closed R
end Closed

section Hessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : E → ℝ) (W : E → E [⋀^Fin 2]→L[ℝ] ℝ) (Y : E → E) (p : E)
  (hW : DifferentiableAt ℝ W p) (hY : DifferentiableAt ℝ Y p) (hY0 : Y p = 0)
  (hdf : ∀ᶠ y in 𝓝 p, ∀ v : E, fderiv ℝ f y v = W y ![Y y,v])
include hW hY hY0 hdf
--7: actual native SECOND derivative, not a supplied bilinear form.
theorem raw_actual_hessian (u v : E) :
    fderiv ℝ (fderiv ℝ f) p u v = W p ![fderiv ℝ Y p u,v] :=
  actual_critical_hessian_value f W Y p hW hY hY0 hdf u v
--8: actual native kernel; explicit coordinate premises are not hidden.
theorem raw_actual_hessian_kernel
    (hND : ∀ u : E, (∀ v : E, W p ![u,v] = 0) → u = 0) (u : E) :
    fderiv ℝ (fderiv ℝ f) p u = 0 ↔ fderiv ℝ Y p u = 0 :=
  actual_critical_hessian_kernel f W Y p hW hY hY0 hdf hND u
--9: full derivative of the covector-valued differential family.
theorem raw_actual_covector_derivative : HasFDerivAt (fderiv ℝ f)
    (contractionHessianOperator (W p) (fderiv ℝ Y p)) p :=
  hasFDerivAt_actual_critical_differential f W Y p hW hY hY0 hdf
end Hessian

section Parity
variable {E : Type*} [AddCommGroup E] [Module ℂ E]
--10: true real kernel equals actual scalar-restricted complex kernel.
theorem raw_restrict_kernel (A : E →ₗ[ℂ] E) (r : ℝ) :
    realEigenKernel A r = (complexEigenKernel A r).restrictScalars ℝ :=
  realEigenKernel_eq_restrict A r
--11: no finite-dimensionality/evenness witness supplied.
theorem raw_exact_dimension (A : E →ₗ[ℂ] E) (r : ℝ) :
    Module.finrank ℝ (realEigenKernel A r) = 2 * Module.finrank ℂ (complexEigenKernel A r) :=
  realEigenKernel_finrank A r
--12,13: negative and positive finite genuine eigenspace sums.
theorem raw_negative_even (A : E →ₗ[ℂ] E) (s : Finset ℝ) :
    Even (∑ r ∈ s.filter (fun r => r < 0), Module.finrank ℝ (realEigenKernel A r)) :=
  negative_multiplicity_even A s

theorem raw_positive_even (A : E →ₗ[ℂ] E) (s : Finset ℝ) :
    Even (∑ r ∈ s.filter (fun r => 0 < r), Module.finrank ℝ (realEigenKernel A r)) :=
  positive_multiplicity_even A s
end Parity

--14,15: actual nonzero two-real-dimensional eigenspaces calibrate the parity supplier.
theorem raw_identity_eigenspace :
    Module.finrank ℝ (realEigenKernel (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1) = 2 := by
  rw [realEigenKernel_finrank]
  have hk : complexEigenKernel (LinearMap.id : ℂ →ₗ[ℂ] ℂ) 1 = ⊤ := by
    ext z
    simp [complexEigenKernel]
  rw [hk]
  norm_num

theorem raw_negative_eigenspace :
    Module.finrank ℝ (realEigenKernel ((-2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (-2)) = 2 := by
  rw [realEigenKernel_finrank]
  have hk : complexEigenKernel ((-2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (-2) = ⊤ := by
    ext z
    simp [complexEigenKernel]
  rw [hk]
  norm_num

--16: true empty sum, with no spectrum assertion.
theorem raw_empty_negative :
    (∑ r ∈ (∅ : Finset ℝ).filter (fun r => r < 0),
      Module.finrank ℝ (realEigenKernel (LinearMap.id : ℂ →ₗ[ℂ] ℂ) r)) = 0 := by simp

#print axioms raw_fixed_neighborhood
#print axioms raw_fixed_homeomorphism
#print axioms raw_original_generator
#print axioms raw_original_critical_chart
#print axioms raw_critical_inverse
#print axioms raw_closed_fixed_vectors
#print axioms raw_actual_hessian
#print axioms raw_actual_hessian_kernel
#print axioms raw_actual_covector_derivative
#print axioms raw_restrict_kernel
#print axioms raw_exact_dimension
#print axioms raw_negative_even
#print axioms raw_positive_even
#print axioms raw_identity_eigenspace
#print axioms raw_negative_eigenspace
#print axioms raw_empty_negative
end CannasA1Raw
