import CannasHarness.HW23ActualBorelVerticalNormalization
import Mathlib.Data.Complex.Basic

/-! RAW: true contraction, actual relative primitive, and the exact literal
complex-valued signed subtraction on every vertical singular edge. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelVerticalNormalization.Raw

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelRelativeEdge
open CannasHarness.Ch17ActualKodairaThurston

theorem raw_actual_borel_complex_relative_vertical_normalization
    (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousVAdd G P] [ContinuousVAdd G E] {ι : Type*} (opens : ι → Set (OrbitSpace G P))
    (charts : ∀ i, PrincipalOpenCoordinates G P (opens i)) (covers : ∀ b, ∃ i, b ∈ opens i)
    (D : C(I × E,E)) (e₀ : E) (h₀ : ∀ x, D (0,x) = x) (h₁ : ∀ x, D (1,x) = e₀)
    (A : Set (OrbitSpace G P)) (c : KTSingularSimplex (BorelSpace G P E) 1 → ℂ)
    (hc : ∀ T : KTSingularSimplex (BorelSpace G P E) 2,
      c (ktSingularFace T 0) - c (ktSingularFace T 1) + c (ktSingularFace T 2) = 0)
    (hrel : ∀ e : KTSingularSimplex (BorelSpace G P E) 1,
      (∀ s, borelProjection G P E (e s) ∈ A) → c e = 0) :
    ∃ u : BorelSpace G P E → ℂ, (∀ q, borelProjection G P E q ∈ A → u q = 0) ∧
      let c' (e : KTSingularSimplex (BorelSpace G P E) 1) :=
        c e - (u (e (ktSingularVertex 1 1)) - u (e (ktSingularVertex 1 0)))
      (∀ T : KTSingularSimplex (BorelSpace G P E) 2,
        c' (ktSingularFace T 0) - c' (ktSingularFace T 1) + c' (ktSingularFace T 2) = 0) ∧
      (∀ e : KTSingularSimplex (BorelSpace G P E) 1,
        (∀ s, borelProjection G P E (e s) ∈ A) → c' e = 0) ∧
      ∀ (e : KTSingularSimplex (BorelSpace G P E) 1) (b : OrbitSpace G P),
        (∀ s, borelProjection G P E (e s) = b) → c' e = 0 :=
  actualBorelVerticalContraction_relativeNormalize G P E opens charts covers D e₀ h₀ h₁ A c hc hrel

#print axioms raw_actual_borel_complex_relative_vertical_normalization
end CannasHarness.Smooth.HW23ActualBorelVerticalNormalization.Raw
