import CannasHarness.Chapter27OriginalNormalHessianSmoothCongruence
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch27Congruence
open CannasHarness.Smooth.Ch27MorseGenerator CannasHarness.Smooth.Ch27HaarNormal
open CannasHarness.Smooth.Ch27MorseFixed
open CannasHarness.Chapter28CompactFixedTangentAverage
namespace RawCongruence
local instance rawBilinearNormedGroup {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedAddCommGroup (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance rawBilinearNormedSpace {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] :
    NormedSpace ℝ (N →L[ℝ] N →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem raw_actual_polynomial_identity (B : symmetricBilinears (E := E))
    (hND : ∀ u : E, (∀ v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) u v = 0) → u = 0)
    (K : symmetricBilinears (E := E)) (u v : E) :
    (congruencePolynomial B hND K : E →L[ℝ] E →L[ℝ] ℝ) u v =
      (B : E →L[ℝ] E →L[ℝ] ℝ) (u + halfCongruenceGenerator B hND K u)
        (v + halfCongruenceGenerator B hND K v) :=
  congruencePolynomial_identity B hND K u v

theorem raw_actual_derivative_identity (B : symmetricBilinears (E := E))
    (hND : ∀ u : E, (∀ v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) u v = 0) → u = 0) :
    HasFDerivAt (congruencePolynomial B hND)
      (ContinuousLinearMap.id ℝ (symmetricBilinears (E := E)))
      (0 : symmetricBilinears (E := E)) :=
  congruencePolynomial_hasFDerivAt_zero B hND

theorem raw_true_inverse_exists (B : symmetricBilinears (E := E))
    (hND : ∀ u : E, (∀ v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) u v = 0) → u = 0) :
    ∃ e : OpenPartialHomeomorph (symmetricBilinears (E := E)) (symmetricBilinears (E := E)),
      0 ∈ e.source ∧ e 0 = B ∧
      EqOn e (congruencePolynomial B hND) e.source ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      B ∈ e.target ∧ e.symm B = 0 := exists_actual_congruence_inverse B hND

theorem raw_actual_normalized_selector (B : symmetricBilinears (E := E))
    (hND : ∀ u : E, (∀ v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) u v = 0) → u = 0) :
    ∃ U : Set (symmetricBilinears (E := E)), IsOpen U ∧ B ∈ U ∧
      ∃ S : symmetricBilinears (E := E) → E →L[ℝ] E,
        ContDiffOn ℝ ∞ S U ∧ S B = ContinuousLinearMap.id ℝ E := by
  obtain ⟨U,hU,hB,S,hs,h0,_hInv,_hval⟩ := exists_actual_local_smooth_congruence B hND
  exact ⟨U,hU,hB,S,hs,h0⟩

theorem raw_actual_invertibility (B : symmetricBilinears (E := E))
    (hND : ∀ u : E, (∀ v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) u v = 0) → u = 0) :
    ∃ U : Set (symmetricBilinears (E := E)), IsOpen U ∧ B ∈ U ∧
      ∃ S : symmetricBilinears (E := E) → E →L[ℝ] E,
        ∀ A ∈ U, ∃ T : E ≃L[ℝ] E, T.toContinuousLinearMap = S A := by
  obtain ⟨U,hU,hB,S,_hs,_h0,hInv,_hval⟩ := exists_actual_local_smooth_congruence B hND
  exact ⟨U,hU,hB,S,hInv⟩

theorem raw_actual_values (B : symmetricBilinears (E := E))
    (hND : ∀ u : E, (∀ v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) u v = 0) → u = 0) :
    ∃ U : Set (symmetricBilinears (E := E)), IsOpen U ∧ B ∈ U ∧
      ∃ S : symmetricBilinears (E := E) → E →L[ℝ] E,
        ∀ A ∈ U, ∀ u v : E, (B : E →L[ℝ] E →L[ℝ] ℝ) (S A u) (S A v) =
          (A : E →L[ℝ] E →L[ℝ] ℝ) u v := by
  obtain ⟨U,hU,hB,S,_hs,_h0,_hInv,hval⟩ := exists_actual_local_smooth_congruence B hND
  exact ⟨U,hU,hB,S,hval⟩

section Original
variable {D V G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

theorem raw_original_circle_no_selector_or_nd_input
    (ψ : SmoothAction D G V M) (w : SymplecticForm V M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (hdim : Module.finrank ℝ D = 1) (X : D) (hX : X ≠ 0)
    (p : M) (hp : p ∈ momentCriticalSet (E := V) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M V, p ∈ e.source ∧ e p = 0 ∧
      let R := fixedTangentRepresentation ψ p hpFix
      let hR := (fixedTangentRepresentation_contMDiff ψ p hpFix).continuous
      let B := fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
      ∃ hB : ∀ u v : V, B u v = B v u,
      ∃ U : Set (symmetricBilinears (E := actualHaarNormal R hR)), IsOpen U ∧
        actualHalfNormalHessian R hR B hB ∈ U ∧
        ∃ S : symmetricBilinears (E := actualHaarNormal R hR) →
            actualHaarNormal R hR →L[ℝ] actualHaarNormal R hR,
          ContDiffOn ℝ ∞ S U ∧
          S (actualHalfNormalHessian R hR B hB) = ContinuousLinearMap.id ℝ (actualHaarNormal R hR) ∧
          (∀ A ∈ U, ∃ T : actualHaarNormal R hR ≃L[ℝ] actualHaarNormal R hR,
            T.toContinuousLinearMap = S A) ∧
          ∀ A ∈ U, ∀ u v : actualHaarNormal R hR,
            (1/2 : ℝ) * B (S A u : V) (S A v : V) =
              (A : actualHaarNormal R hR →L[ℝ] actualHaarNormal R hR →L[ℝ] ℝ) u v := by
  obtain ⟨hpFix,e,he0,heZ,_he,_hi,_hf,_hc,hB,U,hU,hH,S,hs,h0,hInv,hval⟩ :=
    exists_original_circle_normal_smooth_congruence ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,e,he0,heZ,hB,U,hU,hH,S,hs,h0,hInv,hval⟩
end Original

theorem raw_half_normal_literal {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [CompleteSpace E]
    (R : G →* (E ≃L[ℝ] E)) (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v : E, B u v = B v u)
    (u v : actualHaarNormal R hR) :
    (actualHalfNormalHessian R hR B hB :
      actualHaarNormal R hR →L[ℝ] actualHaarNormal R hR →L[ℝ] ℝ) u v =
      (1/2 : ℝ) * B (u : E) (v : E) := rfl

#print axioms raw_actual_polynomial_identity
#print axioms raw_actual_derivative_identity
#print axioms raw_true_inverse_exists
#print axioms raw_actual_normalized_selector
#print axioms raw_actual_invertibility
#print axioms raw_actual_values
#print axioms raw_original_circle_no_selector_or_nd_input
#print axioms raw_half_normal_literal
end RawCongruence
