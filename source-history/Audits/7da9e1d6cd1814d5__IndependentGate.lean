import CannasHarness.Chapter27OriginalNondegenerateNormalHessian
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Smooth CannasHarness.Smooth.Ch27MorseFixed
open CannasHarness.Smooth.Ch27HaarFixedTangent CannasHarness.Smooth.Ch27HaarNormal
open CannasHarness.Smooth.Ch27OriginalNormalHessian CannasHarness.Smooth.Ch27MorseGenerator
namespace RawNormal
variable {G : Type} {E : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

theorem raw_split_inverse (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap)) (v : E) :
    (actualHaarSplitting R hR).symm
      (haarFixedProjectionCLM R hR v,actualNormalPart R hR v) = v :=
  (actualHaarSplitting R hR).symm_apply_apply v

theorem raw_literal_inverse (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (q : fixedVectorSubspace R × actualHaarNormal R hR) :
    (actualHaarSplitting R hR).symm q = (q.1 : E) + (q.2 : E) :=
  actualHaarSplitting_symm_apply R hR q

theorem raw_normal_zero (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap)) (v : E) :
    actualNormalPart R hR v = 0 ↔ v ∈ fixedVectorSubspace R :=
  actualNormalPart_eq_zero_iff R hR v

omit [CompleteSpace E] in
theorem raw_literal_hessian (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (u v : actualHaarNormal R hR) :
    actualNormalHessian R hR B u v = B (u : E) (v : E) :=
  actualNormalHessian_apply R hR B u v

theorem raw_no_nd_input (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)
    (hker : ∀ u : E, B u = 0 ↔ u ∈ fixedVectorSubspace R)
    (u : actualHaarNormal R hR)
    (hu : ∀ v : actualHaarNormal R hR, B (u : E) (v : E) = 0) : u = 0 :=
  actualNormalHessian_nondegenerate R hR B hB hker u hu

section Flat
variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
theorem raw_flat_literal (B : N →L[ℝ] N →L[ℝ] ℝ)
    (hND : ∀ u : N, (∀ v : N, B u v = 0) → u = 0) (u v : N) :
    actualBilinearFlatEquiv B hND u v = B u v :=
  actualBilinearFlatEquiv_apply B hND u v

theorem raw_true_flat_inverse (B : N →L[ℝ] N →L[ℝ] ℝ)
    (hND : ∀ u : N, (∀ v : N, B u v = 0) → u = 0) (a : N →L[ℝ] ℝ) :
    B ((actualBilinearFlatEquiv B hND).symm a) = a :=
  (actualBilinearFlatEquiv B hND).apply_symm_apply a
end Flat

section Original
variable {D V H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [Group H] [TopologicalSpace H] [ChartedSpace D H]
  [LieGroup 𝓘(ℝ,D) ∞ H] [IsTopologicalGroup H] [CompactSpace H] [PreconnectedSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

theorem raw_original_circle_no_normal_input
    (ψ : SmoothAction D H V M) (w : SymplecticForm V M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := V) μ X) :
    ∃ hpFix : ∀ g : H, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M V, p ∈ e.source ∧ e p = 0 ∧
      ContDiffOn ℝ ∞ (fun y => μ (e.symm y) X) e.target ∧
      (∀ q ∈ e.source, q ∈ momentCriticalSet (E := V) μ X ↔
        e q ∈ fixedVectorSubspace
          (CannasHarness.Chapter28CompactFixedTangentAverage.fixedTangentRepresentation ψ p hpFix)) ∧
      let R := CannasHarness.Chapter28CompactFixedTangentAverage.fixedTangentRepresentation ψ p hpFix
      let hR := (CannasHarness.Chapter28CompactFixedTangentAverage.fixedTangentRepresentation_contMDiff
        ψ p hpFix).continuous
      let B := fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
      ∃ L : actualHaarNormal R hR ≃L[ℝ] (actualHaarNormal R hR →L[ℝ] ℝ),
        ∀ u v : actualHaarNormal R hR, L u v = B (u : V) (v : V) := by
  obtain ⟨hpFix,e,hs,h0,_he,_hi,hf,hc,_hsy,_hk,_hND,hL⟩ :=
    exists_original_circle_nondegenerate_normal_hessian ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,e,hs,h0,hf,hc,hL⟩
end Original
#print axioms raw_split_inverse
#print axioms raw_literal_inverse
#print axioms raw_normal_zero
#print axioms raw_literal_hessian
#print axioms raw_no_nd_input
#print axioms raw_flat_literal
#print axioms raw_true_flat_inverse
#print axioms raw_original_circle_no_normal_input
end RawNormal
