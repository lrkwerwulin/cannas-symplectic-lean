import CannasHarness.HW23ActualBorelLiftChoice
import Mathlib.Data.Complex.Basic

/-! RAW: arbitrary actual singular edges above the very same base edge,
without matching upstairs endpoints or a global chart choice. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelLiftChoice.Raw

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Ch17ActualKodairaThurston

theorem raw_actual_borel_complex_normalized_lift_choice
    (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousVAdd G P] [ContinuousVAdd G E] {ι : Type*}
    (opens : ι → Set (OrbitSpace G P)) (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
    (covers : ∀ b, ∃ i, b ∈ opens i)
    (D : C(I × E,E)) (e₀ : E) (h₀ : ∀ t, D (0,t) = t) (h₁ : ∀ t, D (1,t) = e₀)
    (e f : KTSingularSimplex (BorelSpace G P E) 1)
    (hSame : ∀ s, borelProjection G P E (e s) = borelProjection G P E (f s))
    (c : KTSingularSimplex (BorelSpace G P E) 1 → ℂ)
    (hc : ∀ T : KTSingularSimplex (BorelSpace G P E) 2,
      c (ktSingularFace T 0) - c (ktSingularFace T 1) + c (ktSingularFace T 2) = 0)
    (hv : ∀ (s : KTSingularSimplex (BorelSpace G P E) 1) (b : OrbitSpace G P),
      (∀ u, borelProjection G P E (s u) = b) → c s = 0) :
    c e = c f :=
  actualBorelNormalizedEdge_lift_choice_independent G P E opens charts covers
    D e₀ h₀ h₁ e f (ContinuousMap.ext hSame) c hc hv

#print axioms raw_actual_borel_complex_normalized_lift_choice
end CannasHarness.Smooth.HW23ActualBorelLiftChoice.Raw
