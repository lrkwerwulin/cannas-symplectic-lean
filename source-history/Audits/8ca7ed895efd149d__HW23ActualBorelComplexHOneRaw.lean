import CannasHarness.HW23ActualBorelComplexHOne

/-! Literal complex scalar action on the existing additive kernel/range
quotients, and actual pullback of every original cocycle class. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped unitInterval
open scoped CannasHarness.Smooth.HW23ActualBorelComplexHOne
open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualBorelRelativeEdge
open CannasHarness.Smooth.HW23ActualBorelRelativeHOne
open CannasHarness.Smooth.HW23ActualBorelComplexHOne

theorem actualBorelRelativeComplexHOneLinearIso_RAW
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
        (actualRelativeDeltaIntoCocycles (K := ℂ) A).range) ≃ₗ[ℂ]
      (ActualRelativeCocyclesOne (K := ℂ) W ⧸
        (actualRelativeDeltaIntoCocycles (K := ℂ) W).range),
      (∀ c : ActualRelativeCocyclesOne (K := ℂ) A,
        F (actualRelativeHOneClass A c) =
          actualRelativeHOneClass W (actualRelativeCocyclesPullback W A p (fun _ h ↦ h) c)) ∧
      (∀ (r : ℂ) (c : ActualRelativeCocyclesOne (K := ℂ) A),
        F (actualRelativeHOneClass A (r • c)) =
          r • actualRelativeHOneClass W (actualRelativeCocyclesPullback W A p (fun _ h ↦ h) c)) := by
  let F := actualBorelRelativeComplexHOneEquiv G P E opens charts covers D e₀ h₀ h₁ A
  refine ⟨F,fun _ ↦ rfl,?_⟩
  intro r c
  rw [actualRelativeComplexHOneClass_smul,map_smul]
  rfl

#print axioms actualBorelRelativeComplexHOneLinearIso_RAW
