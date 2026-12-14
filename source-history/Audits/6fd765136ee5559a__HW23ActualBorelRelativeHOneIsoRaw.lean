import CannasHarness.HW23ActualBorelRelativeHOneIso
import Mathlib.Data.Complex.Basic

/-! Literal complex coefficients on the actual singular H¹ quotients of the
original orbit pair and Borel inverse-image pair; the map on every class of
an actual relative cocycle is the original projection pullback. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped unitInterval
open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelRelativeEdge
open CannasHarness.Smooth.HW23ActualBorelRelativeHOne
open CannasHarness.Smooth.HW23ActualBorelRelativeHOneIso

theorem actualBorelRelativeHOneComplexPullbackIso_RAW
    (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
    [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousVAdd G P] [ContinuousVAdd G E]
    {ι : Type*} (opens : ι → Set (OrbitSpace G P))
    (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
    (covers : ∀ b, ∃ i, b ∈ opens i)
    (D : C(I × E,E)) (e₀ : E) (h₀ : ∀ v, D (0,v) = v) (h₁ : ∀ v, D (1,v) = e₀)
    (A : Set (OrbitSpace G P)) :
    let W := borelProjection G P E ⁻¹' A
    let p : C(BorelSpace G P E,OrbitSpace G P) :=
      ⟨borelProjection G P E,borelProjection_continuous G P E⟩
    ∃ F : (ActualRelativeCocyclesOne (K := ℂ) A ⧸
        (actualRelativeDeltaIntoCocycles (K := ℂ) A).range) ≃+
      (ActualRelativeCocyclesOne (K := ℂ) W ⧸
        (actualRelativeDeltaIntoCocycles (K := ℂ) W).range),
      ∀ c : ActualRelativeCocyclesOne (K := ℂ) A,
        F (actualRelativeHOneClass A c) =
          actualRelativeHOneClass W (actualRelativeCocyclesPullback W A p (fun _ h ↦ h) c) := by
  exact ⟨actualBorelRelativeHOneAddEquiv G P E opens charts covers D e₀ h₀ h₁ ℂ A,fun _ ↦ rfl⟩

#print axioms actualBorelRelativeHOneComplexPullbackIso_RAW
