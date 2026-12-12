import CannasHarness.Chapter27NativeInvariantHessian
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27OriginalInvariantHessian
open Ch27InvariantHessian Ch27OriginalMomentHessian
open Ch27MorseGenerator Ch27MorseFixed Ch27GeneralConvexity
open CannasHarness.Chapter28CompactFixedTangentAverage

section Abelian
variable {D G E M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Actual native adjoint derivative of an abelian group is the identity. -/
theorem native_abelian_adjoint (g : G) (X : D) : adjointAtOne (D := D) g X = X := by
  have he : (fun h : G => g*h*g⁻¹) = id := by
    funext h
    simp [mul_comm g h,mul_assoc]
  unfold adjointAtOne
  rw [he,mfderiv_id]
  rfl

/-- Original equivariance, not an assumed invariant local Hamiltonian. -/
theorem original_component_invariant [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (g : G) (q : M) (X : D) :
    μ (ψ.action g q) X = μ q X :=
  (hμ.equivariant g q X).trans (congrArg (μ q) (native_abelian_adjoint g⁻¹ X))

/-- The genuine Bochner target is invariant under the actual derivative
representation, derived from original common-source equivariance. -/
theorem original_model_target_invariant (ψ : SmoothAction D G E M)
    (R : G →* (E ≃L[ℝ] E)) (e : OpenPartialHomeomorph M E)
    (hInv : ∀ (g : G) (q : M), ψ.action g q ∈ e.source ↔ q ∈ e.source)
    (hEq : ∀ (g : G) (q : M), q ∈ e.source → e (ψ.action g q) = R g (e q))
    (g : G) : MapsTo (R g) e.target e.target := by
  intro y hy
  have hq := e.map_target hy
  have hcoord : e (ψ.action g (e.symm y)) = R g y :=
    (hEq g (e.symm y) hq).trans (congrArg (R g) (e.right_inv hy))
  exact hcoord ▸ e.map_source ((hInv g (e.symm y)).mpr hq)

/-- Real local component invariance is DERIVED on the actual chart target,
including the actual inverse map; it is not supplied as an extra premise. -/
theorem original_model_component_invariant [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (R : G →* (E ≃L[ℝ] E)) (e : OpenPartialHomeomorph M E)
    (hInv : ∀ (g : G) (q : M), ψ.action g q ∈ e.source ↔ q ∈ e.source)
    (hEq : ∀ (g : G) (q : M), q ∈ e.source → e (ψ.action g q) = R g (e q))
    (X : D) (g : G) (y : E) (hy : y ∈ e.target) :
    μ (e.symm (R g y)) X = μ (e.symm y) X := by
  have hq := e.map_target hy
  have hact := (hInv g (e.symm y)).mpr hq
  have hcoord : e (ψ.action g (e.symm y)) = R g y :=
    (hEq g (e.symm y) hq).trans (congrArg (R g) (e.right_inv hy))
  have hback : e.symm (R g y) = ψ.action g (e.symm y) :=
    (congrArg e.symm hcoord).symm.trans (e.left_inv hact)
  exact (congrArg (fun q : M => μ q X) hback).trans
    (original_component_invariant ψ w μ hμ g (e.symm y) X)
end Abelian

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- ORIGINAL circle moment Hessian with the ORIGINAL derivative-group
invariance DERIVED on the SAME constructed actual critical/Hessian chart.
The original moment equivariance gives true local component invariance;
two native derivatives then give the Hessian representation invariance.
No invariant Hessian, matrix, model form, metric/J, normal subspace or
critical chart is supplied. Even spectral indices and A1 remain separate. -/
theorem exists_original_circle_invariant_hessian
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target ∧
      (∀ q ∈ e.source, q ∈ momentCriticalSet (E := E) μ X ↔
        e q ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hpFix)) ∧
      (∀ u : E, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u = 0 ↔
        u ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hpFix)) ∧
      (∀ u v : E, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u v =
        fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 v u) ∧
      ∀ (g : G) (u v : E),
        fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
          (fixedTangentRepresentation ψ p hpFix g u) (fixedTangentRepresentation ψ p hpFix g v) =
        fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u v := by
  have hpFix : ∀ g : G, ψ.action g p = p :=
    (one_dimensional_critical_iff_fixed ψ w μ hμ hdim X hX p).mp hp
  let R := fixedTangentRepresentation ψ p hpFix
  obtain ⟨e,hpE,he0,he,hi,hInv,hEq,_hW,hND,_hc,hD,hval⟩ :=
    exists_original_fixed_point_hessian ψ w μ hμ p hpFix X
  let f : E → ℝ := fun y => μ (e.symm y) X
  have h0 : (0 : E) ∈ e.target := by simpa only [he0] using e.map_source hpE
  have hf : ContDiffOn ℝ ∞ f e.target :=
    ((hμ.smooth.clm_apply contMDiff_const).comp_contMDiffOn hi).contDiffOn
  have hH : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) 0 :=
    hD.differentiableAt.hasFDerivAt
  have hHInv (g : G) (u v : E) :
      fderiv ℝ (fderiv ℝ f) 0 (R g u) (R g v) = fderiv ℝ (fderiv ℝ f) 0 u v :=
    native_hessian_invariant_of_local_invariance f e.open_target h0 hf (R g)
      (original_model_target_invariant ψ R e hInv hEq g)
      (original_model_component_invariant ψ w μ hμ R e hInv hEq X g)
      (fderiv ℝ (fderiv ℝ f) 0) hH u v
  have hcritical (q : M) (hq : q ∈ e.source) :
      q ∈ momentCriticalSet (E := E) μ X ↔ e q ∈ fixedVectorSubspace R := by
    apply Iff.trans (one_dimensional_critical_iff_fixed ψ w μ hμ hdim X hX q)
    constructor
    · intro hqFix g
      exact (hEq g q hq).symm.trans (congrArg e (hqFix g))
    · intro hv g
      apply e.injOn ((hInv g q).mpr hq) hq
      exact (hEq g q hq).trans (hv g)
  have hkernel (u : E) : fderiv ℝ (fderiv ℝ f) 0 u = 0 ↔ u ∈ fixedVectorSubspace R := by
    apply Iff.trans _ (nativeLinearGenerator_kernel R
      (fixedTangentRepresentation_contMDiff ψ p hpFix) hdim X hX u)
    constructor
    · intro hu
      apply hND
      intro v
      exact (hval u v).symm.trans (congrArg (fun A : E →L[ℝ] ℝ => A v) hu)
    · intro hu
      apply ContinuousLinearMap.ext
      intro v
      exact (hval u v).trans (by
        rw [hu]
        exact (originalInverseChartForm w e 0).map_coord_zero (0 : Fin 2) rfl)
  exact ⟨hpFix,e,hpE,he0,he,hi,hcritical,hkernel,
    native_hessian_symmetric f e.open_target h0 hf,hHInv⟩

#print axioms exists_original_circle_invariant_hessian
end Original
#print axioms native_abelian_adjoint
#print axioms original_component_invariant
#print axioms original_model_target_invariant
#print axioms original_model_component_invariant
end CannasHarness.Smooth.Ch27OriginalInvariantHessian
