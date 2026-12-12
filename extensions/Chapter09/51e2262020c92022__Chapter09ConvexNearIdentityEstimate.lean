import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
namespace CannasHarness.Smooth.Ch09ConvexNearIdentityEstimate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The genuine segment/mean-value estimate for a map whose ACTUAL derivative
is uniformly close to identity on a convex set. -/
theorem convex_lower_bound (f : E → E) (L : E → E →L[ℝ] E)
    (s : Set E) (hs : Convex ℝ s) (c : ℝ)
    (hD : ∀ x ∈ s, HasFDerivWithinAt f (L x) s x)
    (hBound : ∀ x ∈ s, ‖L x - ContinuousLinearMap.id ℝ E‖ ≤ c)
    (x : E) (hx : x ∈ s) (y : E) (hy : y ∈ s) :
    (1-c) * ‖y-x‖ ≤ ‖f y-f x‖ := by
  have hSub : ∀ z ∈ s, HasFDerivWithinAt (fun u => f u-u)
      (L z-ContinuousLinearMap.id ℝ E) s z := by
    intro z hz
    exact (hD z hz).sub (hasFDerivWithinAt_id z s)
  have hM := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hSub hBound hx hy
  have hT : ‖y-x‖ ≤ ‖f y-f x‖ + ‖(f y-y)-(f x-x)‖ := by
    calc
      ‖y-x‖ = ‖(f y-f x)-((f y-y)-(f x-x))‖ := by congr 1; abel
      _ ≤ ‖f y-f x‖ + ‖(f y-y)-(f x-x)‖ := norm_sub_le _ _
  nlinarith

/-- Local injectivity is DERIVED, not assumed, from the true derivative
bound on the actual convex coordinate ball. -/
theorem convex_injOn (f : E → E) (L : E → E →L[ℝ] E)
    (s : Set E) (hs : Convex ℝ s) (c : ℝ) (hc : c < 1)
    (hD : ∀ x ∈ s, HasFDerivWithinAt f (L x) s x)
    (hBound : ∀ x ∈ s, ‖L x - ContinuousLinearMap.id ℝ E‖ ≤ c) : InjOn f s := by
  intro x hx y hy hxy
  have h := convex_lower_bound f L s hs c hD hBound x hx y hy
  rw [hxy,sub_self,norm_zero] at h
  have hz : ‖y-x‖ = 0 := by nlinarith [norm_nonneg (y-x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

/-- The same estimate on a single ACTUAL linear derivative gives its
injectivity, without an invertibility/linear-equivalence witness. -/
theorem linear_injective (L : E →L[ℝ] E) (c : ℝ) (hc : c < 1)
    (hBound : ‖L-ContinuousLinearMap.id ℝ E‖ ≤ c) : Function.Injective L := by
  have h := convex_injOn (L : E → E) (fun _ => L) univ convex_univ c hc
    (fun x _ => L.hasFDerivAt.hasFDerivWithinAt) (fun _ _ => hBound)
  intro x y hxy
  exact h (mem_univ x) (mem_univ y) hxy

#print axioms convex_lower_bound
#print axioms convex_injOn
#print axioms linear_injective
end CannasHarness.Smooth.Ch09ConvexNearIdentityEstimate
