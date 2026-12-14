import CannasHarness.Chapter19ActualMixedChristoffelCore
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-! Two different actual coordinate models for an isometry. Its exact
metric equation is differentiated as a germ, and its true second
Fréchet derivative supplies the inhomogeneous Christoffel term. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter Function ContinuousLinearMap
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch19MixedChristoffel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → Gram E} {k : F → Gram F} {f : E → F}

/-- The actual smooth pullback Gram equation in a neighborhood of a point,
using intrinsic ambient derivatives of the coordinate representation. -/
def MetricPullbackGerm (g : E → Gram E) (k : F → Gram F) (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ u v,
    g y u v = k (f y) (fderiv ℝ f y u) (fderiv ℝ f y v)

theorem metricPullbackGerm_derivative {x : E} (hg : DifferentiableAt ℝ g x)
    (hk : DifferentiableAt ℝ k (f x)) (hf : ContDiffAt ℝ 2 f x)
    (hp : MetricPullbackGerm g k f x) (d u v : E) :
    fderiv ℝ g x d u v =
      fderiv ℝ k (f x) (fderiv ℝ f x d) (fderiv ℝ f x u) (fderiv ℝ f x v) +
      k (f x) (fderiv ℝ (fderiv ℝ f) x d u) (fderiv ℝ f x v) +
      k (f x) (fderiv ℝ f x u) (fderiv ℝ (fderiv ℝ f) x d v) := by
  let A := fderiv ℝ f
  let B := fderiv ℝ A x
  let T : E → Gram F := k ∘ f
  have hf' := hf.differentiableAt (by decide)
  have hD : HasFDerivAt A B x := ((hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have hFk : HasFDerivAt k (fderiv ℝ k (f x)) (f x) := hk.hasFDerivAt
  have hFf : HasFDerivAt f (A x) x := hf'.hasFDerivAt
  let L : ℝ → E := fun t => x + t • d
  have hld : HasDerivAt (fun t : ℝ => t • d) d 0 := by
    simpa only [one_smul,id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const d
  have hL : HasDerivAt L d 0 := hld.const_add x
  have h0 : L 0 = x := by simp [L]
  have hG : HasFDerivAt g (fderiv ℝ g x) x := hg.hasFDerivAt
  have hi : HasDerivAt (g ∘ L) (fderiv ℝ g x d) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := g) (f := L) 0 hG hL h0.symm
  have hfL : HasDerivAt (f ∘ L) (A x d) 0 :=
    hFf.comp_hasDerivAt_of_eq 0 hL h0.symm
  have hf0 : f x = (f ∘ L) 0 := congrArg f h0.symm
  have hj : HasDerivAt (k ∘ (f ∘ L)) (fderiv ℝ k (f x) (A x d)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := k) (f := f ∘ L) 0 hFk hfL hf0
  have hB : HasDerivAt (A ∘ L) (B d) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := A) (f := L) 0 hD hL h0.symm
  have hleft : HasDerivAt (fun t => g (L t) u v) (fderiv ℝ g x d u v) 0 := by
    simpa only [map_zero,add_zero,Function.comp_apply] using
      ((hi.clm_apply (hasDerivAt_const 0 u)).clm_apply (hasDerivAt_const 0 v))
  have he (w : E) : HasDerivAt (fun t => A (L t) w) (B d w) 0 := by
    simpa only [map_zero,add_zero,Function.comp_apply] using
      (hB.clm_apply (hasDerivAt_const 0 w))
  have hJ1 : HasDerivAt (fun t => T (L t) (A (L t) u))
      (fderiv ℝ k (f x) (A x d) (A x u) + k (f x) (B d u)) 0 := by
    simpa only [Function.comp_apply,h0,ContinuousLinearMap.comp_apply,T] using
      (hj.clm_apply (he u))
  have hJ2 : HasDerivAt (fun t => T (L t) (A (L t) u) (A (L t) v))
      ((fderiv ℝ k (f x) (A x d) (A x u) + k (f x) (B d u)) (A x v) +
        k (f x) (A x u) (B d v)) 0 := by
    simpa only [Function.comp_apply,h0,T] using (hJ1.clm_apply (he v))
  have heq : (fun t => g (L t) u v) =ᶠ[𝓝 (0:ℝ)] (fun t => T (L t) (A (L t) u) (A (L t) v)) := by
    have hfilt : Tendsto L (𝓝 (0:ℝ)) (𝓝 x) := h0 ▸ hL.continuousAt
    filter_upwards [hfilt.eventually hp] with t ht
    exact ht u v
  simpa only [add_apply] using (hleft.congr_of_eventuallyEq heq.symm).unique hJ2

theorem mixed_christoffel_germ [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {U : Set E} {V : Set F} (hg : ChartMetric U g) (hk : ChartMetric V k)
    {x : E} (hx : x ∈ U) (hfx : f x ∈ V) (hf : ContDiffAt ℝ 2 f x)
    (hp : MetricPullbackGerm g k f x) (hs : Surjective (fderiv ℝ f x))
    (u v : E) :
    fderiv ℝ f x (christoffel g x u v) =
      christoffel k (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) +
        fderiv ℝ (fderiv ℝ f) x u v := by
  let A := fderiv ℝ f x
  let B := fderiv ℝ (fderiv ℝ f) x
  have hB : ∀ b c, B b c = B c b := (hf.isSymmSndFDerivAt (by simp)).eq
  have hP : ∀ a b, g x a b = k (f x) (A a) (A b) := hp.self_of_nhds
  have hgd : DifferentiableAt ℝ g x :=
    (hg.smooth.contDiffAt (hg.open_domain.mem_nhds hx)).differentiableAt one_ne_zero
  have hkd : DifferentiableAt ℝ k (f x) :=
    (hk.smooth.contDiffAt (hk.open_domain.mem_nhds hfx)).differentiableAt one_ne_zero
  apply gram_injective (hk.positive _ hfx)
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨z,rfl⟩ := hs w
  change k (f x) (A (christoffel g x u v)) (A z) =
    k (f x) (christoffel k (f x) (A u) (A v) + B u v) (A z)
  rw [← hP (christoffel g x u v) z,christoffel_metric_pair hg hx u v z,map_add,add_apply,
    christoffel_metric_pair hk hfx (A u) (A v) (A z)]
  have hdu := metricPullbackGerm_derivative hgd hkd hf hp u v z
  have hdv := metricPullbackGerm_derivative hgd hkd hf hp v u z
  have hdz := metricPullbackGerm_derivative hgd hkd hf hp z u v
  change fderiv ℝ g x u v z =
    fderiv ℝ k (f x) (A u) (A v) (A z) + k (f x) (B u v) (A z) + k (f x) (A v) (B u z) at hdu
  change fderiv ℝ g x v u z =
    fderiv ℝ k (f x) (A v) (A u) (A z) + k (f x) (B v u) (A z) + k (f x) (A u) (B v z) at hdv
  change fderiv ℝ g x z u v =
    fderiv ℝ k (f x) (A z) (A u) (A v) + k (f x) (B z u) (A v) + k (f x) (A u) (B z v) at hdz
  rw [hdu,hdv,hdz,hB v u,hB z u,hB z v,hk.symmetric _ hfx (B u z) (A v)]
  ring

#print axioms metricPullbackGerm_derivative
#print axioms mixed_christoffel_germ

end CannasHarness.Smooth.Ch19MixedChristoffel
