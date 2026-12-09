import CannasHarness.CodexAIGCUnnumbered09
import CannasHarness.CodexAIGCUnnumbered09Isotopy
import CannasHarness.CodexAIGCCohomology
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card

/-!
Source: Cannas da Silva, January 2006, §9.4, printed p. 55
(physical PDF p. 63, blocks b009–b013). The fixed-point estimates are
typed propositions, not proofs of the Arnold conjecture or Morse inequalities.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold BigOperators
open Set

namespace CannasHarness.Smooth.Ch09Arnold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Actual vanishing of the manifold differential of a real function. Its
smoothness is separately required in the function classes below. -/
def criticalSet (h : M → ℝ) : Set M :=
  {p | mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h p = 0}

/-- The second Fréchet derivative in the chart at the critical point. In
the identity model the chart target is open. The continuous linear map to
the continuous dual is the linear map represented by the chart Hessian. -/
def chartHessian (h : M → ℝ) (p : M) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  fderiv ℝ (fderiv ℝ (h ∘ (chartAt E p).symm)) (chartAt E p p)

/-- Footnote 8: smooth with an invertible Hessian at every critical point. -/
def IsMorse (h : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h ∧
    ∀ p ∈ criticalSet (E := E) h, Function.Bijective (chartHessian (E := E) h p)

/-- The minimum of the critical-point counts over honest smooth functions.
Counts are extended naturals, so an infinite critical set does not count as zero. -/
def minSmoothCriticalCount (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] : ℕ∞ :=
  ⨅ h : {h : M → ℝ // ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h},
    (criticalSet (E := E) h.1).encard

/-- Because constants are smooth and extended naturals are well ordered,
the minimum is actually attained (not merely a formal infimum). -/
theorem exists_smooth_minCriticalCount :
    ∃ h : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h ∧
      (criticalSet (E := E) h).encard = minSmoothCriticalCount E M := by
  letI : Nonempty {h : M → ℝ // ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h} :=
    ⟨⟨fun _ => 0, contMDiff_const⟩⟩
  obtain ⟨h, he⟩ := ENat.exists_eq_iInf (fun h :
      {h : M → ℝ // ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h} =>
      (criticalSet (E := E) h.1).encard)
  exact ⟨h.1, h.2, he⟩

/-- The separate minimum over Morse functions; if their existence has
not yet been proved, the empty infimum remains conventionally infinite. -/
def minMorseCriticalCount (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] : ℕ∞ :=
  ⨅ h : {h : M → ℝ // IsMorse (E := E) h}, (criticalSet (E := E) h.1).encard

theorem exists_morse_minCriticalCount (hm : ∃ h : M → ℝ, IsMorse (E := E) h) :
    ∃ h : M → ℝ, IsMorse (E := E) h ∧
      (criticalSet (E := E) h).encard = minMorseCriticalCount E M := by
  obtain ⟨h₀, hM⟩ := hm
  letI : Nonempty {h : M → ℝ // IsMorse (E := E) h} := ⟨⟨h₀, hM⟩⟩
  obtain ⟨h, he⟩ := ENat.exists_eq_iInf (fun h : {h : M → ℝ // IsMorse (E := E) h} =>
    (criticalSet (E := E) h.1).encard)
  exact ⟨h.1, h.2, he⟩

/-- Restricting to Morse functions cannot lower the minimum. -/
theorem minSmoothCriticalCount_le_minMorseCriticalCount :
    minSmoothCriticalCount E M ≤ minMorseCriticalCount E M := by
  refine le_iInf fun h => ?_
  exact iInf_le
    (fun g : {h : M → ℝ // ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h} =>
      (criticalSet (E := E) g.1).encard) ⟨h.1, h.2.1⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- If all fixed points are nondegenerate, counting exactly the
nondegenerate ones counts the entire fixed-point set. -/
theorem nondegenerateFixedSet_eq_fixedPoints (f : M → M)
    (hf : ∀ p ∈ Function.fixedPoints f,
      IsNondegenerateSymplecticFixedPoint (E := E) f p) :
    ({p : M | IsNondegenerateSymplecticFixedPoint (E := E) f p} : Set M) =
      Function.fixedPoints f := by
  ext p
  exact ⟨fun hp => hp.1, hf p⟩

/-- Blocks b009–b010: the weak Arnold fixed-point bound. -/
def arnoldWeakFixedPointBoundStatement [CompactSpace M] [T2Space M]
    (w : SymplecticForm E M) : Prop :=
  ∀ f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
    IsSymplectomorphism w w f → IsExactlyHomotopicToIdentity w f →
      minSmoothCriticalCount E M ≤ (Function.fixedPoints (f : M → M)).encard

/-- b012, fixed-point half. Nondegeneracy is required at every fixed point;
the estimate does not assert that a map with degenerate fixed points must
have many *nondegenerate* ones. Reuses the corrected Id−df criterion. -/
def arnoldNondegenerateFixedPointBoundStatement [CompactSpace M] [T2Space M]
    (w : SymplecticForm E M) : Prop :=
  ∀ f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
    IsSymplectomorphism w w f → IsExactlyHomotopicToIdentity w f →
    (∀ p ∈ Function.fixedPoints (f : M → M),
      IsNondegenerateSymplecticFixedPoint (E := E) f p) →
      minMorseCriticalCount E M ≤
        ({p : M | IsNondegenerateSymplecticFixedPoint (E := E) f p} : Set M).encard

/-- The actual sum of real de Rham dimensions, through the full real
manifold dimension (the book's 2n). Finiteness is required in the statement
below, so `finrank` is never read as zero in an infinite-dimensional term. -/
def totalRealBetti (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] : ℕ :=
  ∑ i ∈ Finset.range (Module.finrank ℝ E + 1),
    Module.finrank ℝ (DeRhamCohomology E M univ i)

/-- b012, the separate Morse-theoretic inequality, using actual de Rham
groups. Finite-dimensionality of these groups is explicit, rather than
buried in the interpretation of a natural-valued dimension. -/
def morseCriticalCountBettiBoundStatement [CompactSpace M] [T2Space M] : Prop :=
  (∀ i ≤ Module.finrank ℝ E, FiniteDimensional ℝ (DeRhamCohomology E M univ i)) →
    (totalRealBetti E M : ℕ∞) ≤ minMorseCriticalCount E M

#print axioms criticalSet
#print axioms chartHessian
#print axioms IsMorse
#print axioms exists_smooth_minCriticalCount
#print axioms exists_morse_minCriticalCount
#print axioms minSmoothCriticalCount_le_minMorseCriticalCount
#print axioms nondegenerateFixedSet_eq_fixedPoints
#print axioms arnoldWeakFixedPointBoundStatement
#print axioms arnoldNondegenerateFixedPointBoundStatement
#print axioms totalRealBetti
#print axioms morseCriticalCountBettiBoundStatement

end CannasHarness.Smooth.Ch09Arnold
