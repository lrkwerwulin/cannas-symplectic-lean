import CannasHarness.HW23NativeCartanComponentsSquare
import CannasHarness.HW23CircleCartanMixedNative

/-! Cannas da Silva, HW23 1(c), printed p.197. The actual original
polynomial Cartan differential squares to zero on every element.
The nontrivial mixed term is supplied by actual circle-time pullback,
with one real time vector. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 80000
noncomputable section
open ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23

private theorem cancelSameSub {A : Type*} [AddCommGroup A] (w : A) :
    (0 - w) - ((-w) - 0) = 0 := by simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IM

theorem actualCartanDifferential_square_zero
    (h : ContMDiff IP IM ∞ (circleTime M)) (x : equivariant IM M) :
    actualCartanDifferential M h (actualCartanDifferential M h x) = 0 := by
  let Q := actualCartanDifferential M h
  let d := actualCartanOrdinary M h
  let c := actualCartanContraction M h
  have hQ (a : invariantForms IM M) (p : Polynomial ℂ) :
      Q (a ⊗ₜ[ℝ] p) = d a ⊗ₜ[ℝ] p - c a ⊗ₜ[ℝ] (X*p) :=
    actualCartanDifferential_tmul M h a p
  change Q (Q x) = 0
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · rw [map_zero,map_zero]
  · intro a p
    have hD : d (d a) = 0 := actualCartanOrdinary_square_full M h a
    have hC : c (c a) = 0 := actualCartanContraction_square_full M h a
    have hMix : d (c a) = -c (d a) := actualCartanMixed_anticommute M h a
    have hSub (z w : equivariant IM M) : Q (z-w) = Q z-Q w := map_sub Q z w
    have hQQ : Q (Q (a ⊗ₜ[ℝ] p)) =
        Q (d a ⊗ₜ[ℝ] p) - Q (c a ⊗ₜ[ℝ] (X*p)) := by rw [hQ a p, hSub]
    rw [hQQ,hQ (d a) p,hQ (c a) (X*p),hD,hC,TensorProduct.zero_tmul,
      TensorProduct.zero_tmul,hMix,TensorProduct.neg_tmul]
    let z : equivariant IM M := c (d a) ⊗ₜ[ℝ] (X*p)
    exact cancelSameSub z
  · intro a b ha hb
    rw [map_add,map_add,ha,hb,zero_add]

theorem actualCartanDifferential_comp_self
    (h : ContMDiff IP IM ∞ (circleTime M)) :
    (actualCartanDifferential M h).comp (actualCartanDifferential M h) = 0 := by
  apply LinearMap.ext
  intro x
  exact actualCartanDifferential_square_zero M h x

#print axioms actualCartanDifferential_square_zero
#print axioms actualCartanDifferential_comp_self

end CannasHarness.HW23
