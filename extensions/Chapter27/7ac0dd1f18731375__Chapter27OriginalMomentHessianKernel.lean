import CannasHarness.Chapter27ActualEquivariantMomentCoordinates
import CannasHarness.Chapter27NativeCriticalHessianContraction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology Matrix
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27OriginalMomentHessian
open Ch27MorseGenerator Ch27MorseFixed Ch27MorseHessian
open Ch27ActualPullback Ch27ActualMomentCoordinates Ch27GeneralConvexity
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28CompactFixedBochnerChart

section Coefficients
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
/-- Actual native inverse-chart pullback of the ORIGINAL symplectic form.
This is not a freely chosen local model form. -/
def originalInverseChartForm (w : SymplecticForm E M) (e : OpenPartialHomeomorph M E) :
    E → E [⋀^Fin 2]→L[ℝ] ℝ :=
  fun y => Form.pullback (E := E) (M := E) (F := E) (N := M) e.symm w.form y
end Coefficients

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- ORIGINAL fixed-point Hessian theorem for a genuine native Hamiltonian
compact-group action. The ambient chart is CONSTRUCTED from the original
action. The actual inverse-chart pullback of omega is proved smooth and
nondegenerate. The actual local moment differential is DERIVED, not
assumed. Its genuine Frechet Hessian is exactly omega_0(L-,-), where L
is the native derivative of the ORIGINAL tangent representation.

No smooth coefficient, coordinate moment equation, infinitesimal-field
formula, Hessian or kernel witness is a premise. The form at0is the real
inverse-chart pullback, not silently identified with a raw omega_p under
an unproved tangent normalization. -/
theorem exists_original_fixed_point_hessian (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (p : M) (hp : ∀ g : G, ψ.action g p = p) (X : D) :
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target ∧
      (∀ (g : G) (q : M), ψ.action g q ∈ e.source ↔ q ∈ e.source) ∧
      (∀ (g : G) (q : M), q ∈ e.source →
        e (ψ.action g q) = fixedTangentRepresentation ψ p hp g (e q)) ∧
      ContDiffAt ℝ ∞ (originalInverseChartForm w e) 0 ∧
      (∀ u : E, (∀ v : E, originalInverseChartForm w e 0 ![u,v] = 0) → u = 0) ∧
      fderiv ℝ (fun y => μ (e.symm y) X) 0 = 0 ∧
      HasFDerivAt (fderiv ℝ (fun y => μ (e.symm y) X))
        (contractionHessianOperator (originalInverseChartForm w e 0)
          (nativeLinearGenerator (fixedTangentRepresentation ψ p hp) X)) 0 ∧
      ∀ (u v : E), fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u v =
        originalInverseChartForm w e 0 ![nativeLinearGenerator (fixedTangentRepresentation ψ p hp) X u,v] := by
  let R := fixedTangentRepresentation ψ p hp
  let L := nativeLinearGenerator R X
  obtain ⟨e,hpE,_hsub,he0,he,hi,hInv,hEq,_hCoord,_hJet⟩ :=
    exists_original_smooth_equivariant_chart ψ p hp
  have hR := fixedTangentRepresentation_contMDiff ψ p hp
  have h0 : (0 : E) ∈ e.target := by simpa only [he0] using e.map_source hpE
  let W := originalInverseChartForm w e
  let f : E → ℝ := fun y => μ (e.symm y) X
  have hW : ContDiffAt ℝ ∞ W 0 :=
    actual_local_pullback_contDiffAt w.form w.isSymplectic.1 e.symm e.open_target hi 0 h0
  have hND (u : E) (hu : ∀ v : E, W 0 ![u,v] = 0) : u = 0 :=
    actual_inverse_pullback_nondegenerate w e he hi 0 h0 u hu
  have hdf : ∀ᶠ y in 𝓝 (0 : E), ∀ v : E, fderiv ℝ f y v = W y ![L y,v] := by
    filter_upwards [e.open_target.mem_nhds h0] with y hy
    intro v
    exact actual_model_moment_differential ψ w μ hμ R hR e he hi hEq X y hy v
  have hcritical : fderiv ℝ f 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have h := actual_model_moment_differential ψ w μ hμ R hR e he hi hEq X 0 h0 v
    change fderiv ℝ f 0 v = _ at h
    exact h.trans (by
      change W 0 ![L 0,v] = 0
      rw [L.map_zero]
      exact (W 0).map_coord_zero (0 : Fin 2) rfl)
  have hWp : DifferentiableAt ℝ W 0 := hW.differentiableAt (by simp)
  have hDY : fderiv ℝ (fun y : E => L y) 0 = L := L.hasFDerivAt.fderiv
  have hD := hasFDerivAt_actual_critical_differential f W (fun y => L y) 0
    hWp L.differentiableAt L.map_zero hdf
  have hD' : HasFDerivAt (fderiv ℝ f) (contractionHessianOperator (W 0) L) 0 := by
    simpa only [hDY] using hD
  refine ⟨e,hpE,he0,he,hi,hInv,hEq,hW,hND,hcritical,hD',?_⟩
  intro u v
  exact (congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B u v) hD'.fderiv).trans
    (contractionHessianOperator_apply (W 0) L u v)

/-- Every ORIGINAL critical point of a nonzero Hamiltonian circle
component has an actual constructed coordinate Hessian whose kernel is
EXACTLY the true common fixed tangent subspace. The native derivative,
true pullback omega, and kernel are not supplied as assumptions.

This closes the local native HESSIAN-KERNEL component of the Morse-Bott
argument. A global fixed-submanifold atlas, even geometric index/coindex,
and the compact connected-level theorem remain separate. -/
theorem exists_original_circle_hessian_kernel [PreconnectedSpace G]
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
      (∀ u v : E, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u v =
        originalInverseChartForm w e 0 ![nativeLinearGenerator (fixedTangentRepresentation ψ p hpFix) X u,v]) ∧
      ∀ u : E, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u = 0 ↔
        u ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hpFix) := by
  have hpFix : ∀ g : G, ψ.action g p = p :=
    (one_dimensional_critical_iff_fixed ψ w μ hμ hdim X hX p).mp hp
  obtain ⟨e,hpE,he0,he,hi,hInv,hEq,_hW,hND,_hc,_hD,hval⟩ :=
    exists_original_fixed_point_hessian ψ w μ hμ p hpFix X
  have hcritical (q : M) (hq : q ∈ e.source) :
      q ∈ momentCriticalSet (E := E) μ X ↔
        e q ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hpFix) := by
    apply Iff.trans (one_dimensional_critical_iff_fixed ψ w μ hμ hdim X hX q)
    constructor
    · intro hqFix g
      exact (hEq g q hq).symm.trans (congrArg e (hqFix g))
    · intro hv g
      apply e.injOn ((hInv g q).mpr hq) hq
      exact (hEq g q hq).trans (hv g)
  refine ⟨hpFix,e,hpE,he0,he,hi,hcritical,hval,?_⟩
  intro u
  apply Iff.trans _ (nativeLinearGenerator_kernel
    (fixedTangentRepresentation ψ p hpFix) (fixedTangentRepresentation_contMDiff ψ p hpFix) hdim X hX u)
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

#print axioms originalInverseChartForm
#print axioms exists_original_fixed_point_hessian
#print axioms exists_original_circle_hessian_kernel
end Original
end CannasHarness.Smooth.Ch27OriginalMomentHessian
