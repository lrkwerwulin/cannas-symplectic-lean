import CannasHarness.Chapter27NoInvariantDefiniteLine
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasInvariantHessianRaw
open CannasHarness.Smooth
open Ch27InvariantHessian Ch27OriginalInvariantHessian Ch27NoDefiniteLine
open Ch27MorseFixed Ch27MorseGenerator
open CannasHarness.Chapter28CompactFixedTangentAverage

section Original
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [PreconnectedSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

--1: actual original moment data, actual Hessian, original native representation.
theorem raw_original_same_chart_hessian (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (hdim : Module.finrank ℝ D = 1)
    (X : D) (hX : X ≠ 0) (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      (∀ u, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u = 0 ↔
        u ∈ fixedVectorSubspace (fixedTangentRepresentation ψ p hpFix)) ∧
      (∀ u v, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u v =
        fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 v u) ∧
      ∀ g u v, fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0
          (fixedTangentRepresentation ψ p hpFix g u) (fixedTangentRepresentation ψ p hpFix g v) =
        fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u v := by
  obtain ⟨hpFix,e,hpE,he0,_he,_hi,_hl,hker,hsym,hH⟩ :=
    exists_original_circle_invariant_hessian ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,e,hpE,he0,hker,hsym,hH⟩

--2,3: actual native invariant submodules, negative OR positive. No index is supplied/claimed.
theorem raw_original_negative_submodule (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (hdim : Module.finrank ℝ D = 1)
    (X : D) (hX : X ≠ 0) (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ∀ S : Submodule ℝ E,
        (∀ g : G, ∀ u ∈ S, fixedTangentRepresentation ψ p hpFix g u ∈ S) →
        (∀ u ∈ S, u ≠ 0 → fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u u < 0) →
        Module.finrank ℝ S ≠ 1 := by
  obtain ⟨hpFix,e,hpE,he0,_he,_hi,h⟩ :=
    exists_original_circle_no_invariant_definite_line ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,e,hpE,he0,fun S hInv hNeg => h S hInv (Or.inl hNeg)⟩

theorem raw_original_positive_submodule (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (hdim : Module.finrank ℝ D = 1)
    (X : D) (hX : X ≠ 0) (p : M) (hp : p ∈ momentCriticalSet (E := E) μ X) :
    ∃ hpFix : ∀ g : G, ψ.action g p = p,
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧ e p = 0 ∧
      ∀ S : Submodule ℝ E,
        (∀ g : G, ∀ u ∈ S, fixedTangentRepresentation ψ p hpFix g u ∈ S) →
        (∀ u ∈ S, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (fun y => μ (e.symm y) X)) 0 u u) →
        Module.finrank ℝ S ≠ 1 := by
  obtain ⟨hpFix,e,hpE,he0,_he,_hi,h⟩ :=
    exists_original_circle_no_invariant_definite_line ψ w μ hμ hdim X hX p hp
  exact ⟨hpFix,e,hpE,he0,fun S hInv hPos => h S hInv (Or.inr hPos)⟩
end Original

section Linear
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [PreconnectedSpace G]
--4: line fixation actually follows from continuous original representation and quadratic preservation.
theorem raw_line_fixation (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hH : ∀ g u v, H (R g u) (R g v) = H u v)
    (S : Submodule ℝ E) (hS : Module.finrank ℝ S = 1)
    (hInv : ∀ g : G, ∀ u ∈ S, R g u ∈ S)
    (hSq : ∀ u : S, u ≠ 0 → H (u : E) (u : E) ≠ 0) :
    ∀ g : G, ∀ u ∈ S, R g u = u :=
  invariant_nondegenerate_line_fixed R hR H hH S hS hInv hSq
--5: no line-dimension/evenness/zero-field premise is smuggled into the conclusion.
theorem raw_no_definite_line (R : G →* (E ≃L[ℝ] E))
    (hR : Continuous (fun g => (R g).toContinuousLinearMap))
    (H : E →L[ℝ] E →L[ℝ] ℝ) (hH : ∀ g u v, H (R g u) (R g v) = H u v)
    (hKer : ∀ u ∈ fixedVectorSubspace R, H u = 0)
    (S : Submodule ℝ E) (hInv : ∀ g : G, ∀ u ∈ S, R g u ∈ S)
    (hSq : ∀ u : S, u ≠ 0 → H (u : E) (u : E) ≠ 0) : Module.finrank ℝ S ≠ 1 :=
  no_invariant_nondegenerate_line R hR H hH hKer S hInv hSq
end Linear

section Native
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
--6: native Schwarz symmetry, not an assumed symmetric Hessian.
theorem raw_native_hessian_symmetric (f : E → ℝ) {U : Set E} (hU : IsOpen U)
    (h0 : (0 : E) ∈ U) (hf : ContDiffOn ℝ ∞ f U) (u v : E) :
    fderiv ℝ (fderiv ℝ f) 0 u v = fderiv ℝ (fderiv ℝ f) 0 v u :=
  native_hessian_symmetric f hU h0 hf u v
end Native

#print axioms raw_original_same_chart_hessian
#print axioms raw_original_negative_submodule
#print axioms raw_original_positive_submodule
#print axioms raw_line_fixation
#print axioms raw_no_definite_line
#print axioms raw_native_hessian_symmetric
end CannasInvariantHessianRaw
