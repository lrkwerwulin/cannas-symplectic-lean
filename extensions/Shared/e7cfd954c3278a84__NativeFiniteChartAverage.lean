import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

open Filter
open scoped Topology BigOperators
noncomputable section

namespace CannasHarness.NativeDelzant

variable {G E : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite averaging of local coordinate actions. Values outside the
neighborhood of definition are immaterial to the germ statements. -/
def finiteChartAverage (f : G → E → E) (x : E) : E :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g, f g x

/-- Right multiplication permutes the orbit average, so the averaged chart
is invariant whenever the coordinate group law holds at the given point. -/
theorem finiteChartAverage_apply (f : G → E → E) (h : G) (x : E)
    (hmul : ∀ g : G, f g (f h x) = f (g * h) x) :
    finiteChartAverage f (f h x) = finiteChartAverage f x := by
  unfold finiteChartAverage
  simp_rw [hmul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight h) (fun g => f g x)

/-- In a tangent-trivial finite-action germ the orbit average has the exact
identity derivative; no rescaling of the derivative is left. -/
theorem finiteChartAverage_hasStrictFDerivAt (f : G → E → E) (p : E)
    (hf : ∀ g, HasStrictFDerivAt (f g) (ContinuousLinearMap.id ℝ E) p) :
    HasStrictFDerivAt (finiteChartAverage f) (ContinuousLinearMap.id ℝ E) p := by
  classical
  have hsum : HasStrictFDerivAt (fun x => ∑ g : G, f g x)
      (∑ _g : G, ContinuousLinearMap.id ℝ E) p :=
    by
      have hs := HasStrictFDerivAt.sum (u := Finset.univ) (fun g _ => hf g)
      have he : (∑ g : G, f g) = fun x => ∑ g : G, f g x := by
        funext x
        exact Finset.sum_apply _ _ _
      rwa [he] at hs
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd : (Fintype.card G : ℝ)⁻¹ • (∑ _g : G, ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ E := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  have h := hsum.const_smul (Fintype.card G : ℝ)⁻¹
  rw [hd] at h
  exact h

/-- At a common fixed point where every derivative is the identity,
the local group law suffices for the action germ of each element to
be the identity. The chart is the actual inverse-function-theorem chart
of the finite orbit average. -/
theorem finiteChartAction_eventuallyEq_id [CompleteSpace E] (f : G → E → E) (p : E)
    (hfix : ∀ g, f g p = p)
    (hder : ∀ g, HasStrictFDerivAt (f g) (ContinuousLinearMap.id ℝ E) p)
    (hmul : ∀ h, ∀ᶠ x in 𝓝 p, ∀ g, f g (f h x) = f (g * h) x)
    (h : G) : f h =ᶠ[𝓝 p] id := by
  let φ := finiteChartAverage f
  have hd : HasStrictFDerivAt φ
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) p :=
    finiteChartAverage_hasStrictFDerivAt f p hder
  let e := hd.toOpenPartialHomeomorph φ
  have hp : p ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have hn : ∀ᶠ x in 𝓝 p, x ∈ e.source := e.open_source.mem_nhds hp
  have hc : Tendsto (f h) (𝓝 p) (𝓝 p) := by
    have hcon := (hder h).continuousAt
    rwa [ContinuousAt, hfix h] at hcon
  have hn' : ∀ᶠ x in 𝓝 p, f h x ∈ e.source := hc hn
  filter_upwards [hn, hn', hmul h] with x hx hx' hm
  apply e.injOn hx' hx
  exact finiteChartAverage_apply f h x hm

end CannasHarness.NativeDelzant
