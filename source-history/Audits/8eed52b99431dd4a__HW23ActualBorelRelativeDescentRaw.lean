import CannasHarness.HW23ActualBorelRelativeDescent
import Mathlib.Data.Complex.Basic

/-! Literal complex coefficient audit, on the original Borel quotient,
ordinary orbit space and identical continuous simplex carriers. -/
set_option autoImplicit false
set_option warningAsError true

open Set
open scoped unitInterval
open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelRelativeEdge
open CannasHarness.Smooth.HW23ActualBorelRelativeDescent
open CannasHarness.Ch17ActualKodairaThurston

theorem actualBorelRelativeNormalizedDescentComplex_RAW
    (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousVAdd G P] [ContinuousVAdd G E]
    {ι : Type*} (opens : ι → Set (OrbitSpace G P))
    (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
    (covers : ∀ b, ∃ i, b ∈ opens i)
    (D : C(I × E,E)) (e₀ : E) (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = e₀)
    (A : Set (OrbitSpace G P))
    (c : KTSingularSimplex (BorelSpace G P E) 1 → ℂ)
    (hc : ∀ S : KTSingularSimplex (BorelSpace G P E) 2,
      c (ktSingularFace S 0) - c (ktSingularFace S 1) + c (ktSingularFace S 2) = 0)
    (hA : ∀ e : KTSingularSimplex (BorelSpace G P E) 1,
      (∀ t, borelProjection G P E (e t) ∈ A) → c e = 0)
    (hv : ∀ (e : KTSingularSimplex (BorelSpace G P E) 1) (b : OrbitSpace G P),
      (∀ t, borelProjection G P E (e t) = b) → c e = 0) :
    ∃ d : KTSingularSimplex (OrbitSpace G P) 1 → ℂ,
      (∀ S : KTSingularSimplex (OrbitSpace G P) 2,
        d (ktSingularFace S 0) - d (ktSingularFace S 1) + d (ktSingularFace S 2) = 0) ∧
      (∀ a : KTSingularSimplex (OrbitSpace G P) 1, (∀ t, a t ∈ A) → d a = 0) ∧
      ∀ e : KTSingularSimplex (BorelSpace G P E) 1,
        d (⟨fun t ↦ borelProjection G P E (e t),
          (borelProjection_continuous G P E).comp e.continuous⟩) = c e := by
  obtain ⟨d,hd,hdA,he⟩ :=
    actualBorelNormalizedRelativeEdge_descends G P E opens charts covers D e₀ h₀ h₁ A c hc hA hv
  exact ⟨d,hd,hdA,fun e ↦ congrFun he e⟩

#print axioms actualBorelRelativeNormalizedDescentComplex_RAW
