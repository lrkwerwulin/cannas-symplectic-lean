import CannasHarness.Chapter27CriticalSliceActualGenerator
import CannasHarness.Chapter27OriginalHessianRepresentationInvariant

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section
open Set Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch27ActualRealMorse
open Ch27MorseGenerator Ch27MorseFixed Ch27OriginalMomentHessian Ch27InvariantHessian
open Ch27OriginalInvariantHessian
open CannasHarness.Chapter28CompactFixedTangentAverage

variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A single model from the actual fixed action carries the critical slice,
the true chart Hessian kernel, and all invariance of that same Hessian.
This does not prescribe a metric, a normal subspace or a Hessian. -/
structure ActualFixedHessianChart (ψ : SmoothAction D G E M) (μ : M → D →L[ℝ] ℝ)
    (X : D) (p : M) (hp : ∀ g : G, ψ.action g p = p) (e : OpenPartialHomeomorph M E) : Prop where
  mem_source : p ∈ e.source
  center : e p = 0
  smooth_forward : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source
  smooth_inverse : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target
  source_invariant : ∀ (g : G) (q : M), ψ.action g q ∈ e.source ↔ q ∈ e.source
  equivariant : ∀ (g : G) (q : M), q ∈ e.source →
    e (ψ.action g q) = fixedTangentRepresentation ψ p hp g (e q)
  critical_slice : ∀ q ∈ e.source, q ∈ momentCriticalSet (E := E) μ X ↔
    e q ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hp)
  hessian_kernel : ∀ u : E, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u = 0 ↔
    u ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hp)
  hessian_symmetric : ∀ u v : E, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u v =
    fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 v u
  hessian_invariant : ∀ (g : G) (u v : E),
    fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
        (fixedTangentRepresentation ψ p hp g u) (fixedTangentRepresentation ψ p hp g v) =
      fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u v

/-- The only global bridge needed is that critical points coincide with the
fixed points for this compact abelian action. The chart, the infinitesimal
kernel, symmetry, and invariance all follow as actual conclusions. In the
arbitrary real torus application the bridge is already proved by the
literal one-parameter closure; it is not an additional original hypothesis. -/
theorem actual_fixed_hessian_chart_of_critical_fixed
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (X : D)
    (hCrit : ∀ q : M, q ∈ momentCriticalSet (E := E) μ X ↔ ∀ g : G, ψ.action g q = q)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ (e : OpenPartialHomeomorph M E), ActualFixedHessianChart ψ μ X p ((hCrit p).mp hp) e := by
  let hpFix := (hCrit p).mp hp
  let R := fixedTangentRepresentation ψ p hpFix
  obtain ⟨e,hpE,he0,he,hi,hInv,hEq,_hW,hND,_hc,hD,hval⟩ :=
    exists_original_fixed_point_hessian ψ w μ hμ p hpFix X
  let f : E → ℝ := fun y => μ (e.symm y) X
  let H := fderiv ℝ (fderiv ℝ f) 0
  have h0 : (0 : E) ∈ e.target := by simpa only [he0] using e.map_source hpE
  have hf : ContDiffOn ℝ ∞ f e.target :=
    ((hμ.smooth.clm_apply contMDiff_const).comp_contMDiffOn hi).contDiffOn
  have hH : HasFDerivAt (fderiv ℝ f) H 0 := hD.differentiableAt.hasFDerivAt
  have hl (q : M) (hq : q ∈ e.source) :
      q ∈ momentCriticalSet (E := E) μ X ↔ e q ∈ fixedVectorSubspace R := by
    apply Iff.trans (hCrit q)
    constructor
    · intro hqFix g
      exact (hEq g q hq).symm.trans (congrArg e (hqFix g))
    · intro hv g
      apply e.injOn ((hInv g q).mpr hq) hq
      exact (hEq g q hq).trans (hv g)
  have hL := actual_generator_kernel_of_critical_slice ψ w μ hμ X R
    (fixedTangentRepresentation_contMDiff ψ p hpFix) e h0 he hi hEq hl
  have hKernel (u : E) : H u = 0 ↔ u ∈ fixedVectorSubspace R := by
    apply Iff.trans _ (hL u)
    constructor
    · intro hz
      apply hND
      intro v
      exact (hval u v).symm.trans (congrArg (fun A : E →L[ℝ] ℝ => A v) hz)
    · intro hz
      apply ContinuousLinearMap.ext
      intro v
      exact (hval u v).trans (by
        rw [hz]
        exact (originalInverseChartForm w e 0).map_coord_zero (0 : Fin 2) rfl)
  have hInvar (g : G) (u v : E) : H (R g u) (R g v) = H u v :=
    native_hessian_invariant_of_local_invariance f e.open_target h0 hf (R g)
      (original_model_target_invariant ψ R e hInv hEq g)
      (original_model_component_invariant ψ w μ hμ R e hInv hEq X g) H hH u v
  exact ⟨e,⟨hpE,he0,he,hi,hInv,hEq,hl,hKernel,native_hessian_symmetric f e.open_target h0 hf,hInvar⟩⟩

#print axioms actual_fixed_hessian_chart_of_critical_fixed
end CannasHarness.Smooth.Ch27ActualRealMorse
