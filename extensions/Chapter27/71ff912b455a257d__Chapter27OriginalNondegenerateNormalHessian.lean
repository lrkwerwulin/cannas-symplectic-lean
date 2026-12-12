import CannasHarness.Chapter27HaarNormalHessian
import CannasHarness.Chapter27NativeInvariantHessian
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27OriginalNormalHessian
open Ch27HaarNormal Ch27MorseFixed Ch27MorseGenerator Ch27OriginalMomentHessian Ch27InvariantHessian
open CannasHarness.Chapter28CompactFixedTangentAverage
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- From the ORIGINAL native Hamiltonian circle data alone, construct an
actual critical-locus chart and the ACTUAL Haar normal complement with
nondegenerate genuine native Hessian. Its continuous normal flat inverse
is constructed, not supplied. No commutativity, normal model, transverse
Hessian, critical chart, metric, congruence or Morse normal form premise.
The original tangent norm/topology and inherited normal norm are unchanged.

This is an actual nondegenerate NORMAL HESSIAN, not yet the constant
quadratic Morse-Bott normal form or a global connected-level theorem. -/
theorem exists_original_circle_nondegenerate_normal_hessian
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ (fun y => μ (e.symm y) X) e.target ∧
      (∀ q ∈ e.source, q ∈ momentCriticalSet (E := E) μ X ↔
        e q ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hpFix)) ∧
      let R := fixedTangentRepresentation ψ p hpFix
      let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
      let B := fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
      (∀ u v : E, B u v = B v u) ∧
      (∀ u : E, B u = 0 ↔ u ∈ fixedVectorSubspace R) ∧
      (∀ u : actualHaarNormal R hR,
        (∀ v : actualHaarNormal R hR, actualNormalHessian R hR B u v = 0) → u = 0) ∧
      ∃ L : actualHaarNormal R hR ≃L[ℝ] (actualHaarNormal R hR →L[ℝ] ℝ),
        ∀ u v : actualHaarNormal R hR, L u v = B (u : E) (v : E) := by
  obtain ⟨hpFix,e,hpE,he0,he,hi,hcrit,_hval,hker⟩ :=
    exists_original_circle_hessian_kernel ψ w μ hμ hdim X hX p hp
  have h0 : (0 : E) ∈ e.target := by simpa only [he0] using e.map_source hpE
  have hf : ContDiffOn ℝ ∞ (fun y => μ (e.symm y) X) e.target :=
    ((hμ.smooth.clm_apply contMDiff_const).comp_contMDiffOn hi).contDiffOn
  have hsym := native_hessian_symmetric (fun y => μ (e.symm y) X) e.open_target h0 hf
  let R := fixedTangentRepresentation ψ p hpFix
  let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
  let B := fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
  have hND := actualNormalHessian_nondegenerate R hR B hsym hker
  refine ⟨hpFix,e,hpE,he0,he,hi,hf,hcrit,hsym,hker,hND,?_⟩
  exact ⟨actualBilinearFlatEquiv (actualNormalHessian R hR B) hND,
    actualBilinearFlatEquiv_apply (actualNormalHessian R hR B) hND⟩

#print axioms exists_original_circle_nondegenerate_normal_hessian
end CannasHarness.Smooth.Ch27OriginalNormalHessian
