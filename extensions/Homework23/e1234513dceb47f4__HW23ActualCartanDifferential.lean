import CannasHarness.HW23ActualCartanOrdinaryTensor

/-! Actual textbook Cartan differentiation and its two HW23 1(b) laws. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 45000
noncomputable section
open ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)


def actualCartanOrdinary (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) :
    invariantForms IM M →ₗ[ℝ] invariantForms IM M :=
  nativeOrdinaryD M (circleRotation_C2_of_nativeTime M h)

def actualCartanContraction (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) :
    invariantForms IM M →ₗ[ℝ] invariantForms IM M :=
  invariantInsert IM M (circleOrbitField IM M) (circleOrbitField_smooth IM M h)
    (circleOrbitField_related IM M h (circleRotation_MDifferentiable_of_nativeTime M h))

def actualCartanDifferential (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) :
    equivariant IM M →ₗ[ℝ] equivariant IM M :=
  ordinaryTimesOne (actualCartanOrdinary M h) - insertTimesX (actualCartanContraction M h)

theorem actualCartanDifferential_tmul
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M))
    (a : invariantForms IM M) (p : Polynomial ℂ) :
    actualCartanDifferential M h (a ⊗ₜ[ℝ] p) =
      actualCartanOrdinary M h a ⊗ₜ[ℝ] p - actualCartanContraction M h a ⊗ₜ[ℝ] (X*p) := by
  let d : invariantForms IM M →ₗ[ℝ] invariantForms IM M := actualCartanOrdinary M h
  let c : invariantForms IM M →ₗ[ℝ] invariantForms IM M := actualCartanContraction M h
  change ordinaryTimesOne d (a ⊗ₜ[ℝ] p) - insertTimesX c (a ⊗ₜ[ℝ] p) =
    d a ⊗ₜ[ℝ] p - c a ⊗ₜ[ℝ] (X*p)
  exact congrArg₂ (fun x y : equivariant IM M => x-y) (ordinaryTimesOne_tmul d a p)
    (insertTimesX_tmul c a p)

#print axioms actualCartanDifferential_tmul

theorem actualCartanDifferential_laws
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M))
    {m n : ℕ} {a b : equivariant IM M}
    (ha : a ∈ totalDegree IM M m) (hb : b ∈ totalDegree IM M n) :
    actualCartanDifferential M h a ∈ totalDegree IM M (m+1) ∧
      actualCartanDifferential M h (a*b) =
        actualCartanDifferential M h a * b +
          (-1:ℝ)^m • (a * actualCartanDifferential M h b) := by
  let G : ℕ → Submodule ℝ (invariantForms IM M) := formDegree IM M (invariantForms IM M)
  let d : equivariant IM M →ₗ[ℝ] equivariant IM M :=
    ordinaryTimesOne (actualCartanOrdinary M h)
  let c : equivariant IM M →ₗ[ℝ] equivariant IM M :=
    insertTimesX (actualCartanContraction M h)
  have hd {k l : ℕ} {s t : equivariant IM M}
      (hs : s ∈ pure G k) (ht : t ∈ pure G l) :
      d (s*t) = d s * t + (-1:ℝ)^k • (s * d t) :=
    ordinaryTimesOne_super G _ (nativeOrdinaryD_super M (circleRotation_C2_of_nativeTime M h)) hs ht
  have hc {k l : ℕ} {s t : equivariant IM M}
      (hs : s ∈ pure G k) (ht : t ∈ pure G l) :
      c (s*t) = c s * t + (-1:ℝ)^k • (s * c t) :=
    actualOrbitInsertion_super IM M h (circleRotation_MDifferentiable_of_nativeTime M h) hs ht
  have hr (t : equivariant IM M) (k : ℕ) (ht : t ∈ pure G k) :
      d t ∈ pure G (k+1) ∧ c t ∈ pure G (k+1) :=
    ⟨ordinaryTimesOne_degree G _ (nativeOrdinaryD_degree M (circleRotation_C2_of_nativeTime M h)) ht,
       actualOrbitInsertion_degree IM M h (circleRotation_MDifferentiable_of_nativeTime M h) ht⟩
  exact cartan_subtraction_super G d c hr hd hc ha hb

theorem actualCartanDifferential_degree
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M))
    {m : ℕ} {a : equivariant IM M} (ha : a ∈ totalDegree IM M m) :
    actualCartanDifferential M h a ∈ totalDegree IM M (m+1) :=
  (actualCartanDifferential_laws M h ha ((totalDegree IM M 0).zero_mem)).1

theorem actualCartanDifferential_super
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M))
    {m n : ℕ} {a b : equivariant IM M}
    (ha : a ∈ totalDegree IM M m) (hb : b ∈ totalDegree IM M n) :
    actualCartanDifferential M h (a*b) =
      actualCartanDifferential M h a * b + (-1:ℝ)^m • (a * actualCartanDifferential M h b) :=
  (actualCartanDifferential_laws M h ha hb).2

#print axioms actualCartanDifferential_laws
#print axioms actualCartanDifferential_degree
#print axioms actualCartanDifferential_super

end CannasHarness.HW23
