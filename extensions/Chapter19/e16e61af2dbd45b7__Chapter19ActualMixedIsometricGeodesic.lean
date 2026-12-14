import CannasHarness.Chapter19ActualMixedMetricPullback
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! A true coordinate isometry between different model spaces. The
actual smooth inverse gives inverse derivative maps. The geodesic
equation is then compared on actual parametrized curves, whose
velocities and accelerations are not assumed as scalar inputs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 470000
noncomputable section

open Set Filter Function ContinuousLinearMap
open scoped ContDiff Topology Manifold

namespace CannasHarness.Smooth.Ch19MixedChristoffel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {V : Set F}
    {g : E → Gram E} {k : F → Gram F}
    {f : E → F} {r : F → E}

structure CoordinateIsometry (U : Set E) (V : Set F) (g : E → Gram E) (k : F → Gram F)
    (f : E → F) (r : F → E) : Prop where
  source_metric : ChartMetric U g
  target_metric : ChartMetric V k
  smooth : ContDiffOn ℝ 2 f U
  smooth_inv : ContDiffOn ℝ 2 r V
  forward : MapsTo f U V
  backward : MapsTo r V U
  left_inv : ∀ x ∈ U, r (f x) = x
  right_inv : ∀ y ∈ V, f (r y) = y
  preserves : ∀ x ∈ U, ∀ u v,
    g x u v = k (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)


set_option backward.isDefEq.respectTransparency false in
theorem CoordinateIsometry.of_native_model_diffeomorph
    (e : E ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,F)⟯ F)
    (hg : ChartMetric U g) (hk : ChartMetric V k)
    (he : MapsTo e U V) (hi : MapsTo e.symm V U)
    (hm : ∀ x ∈ U, ∀ u v, g x u v =
      k (e x) ((show E →L[ℝ] F from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (e : E → F) x) u)
        ((show E →L[ℝ] F from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (e : E → F) x) v)) :
    CoordinateIsometry U V g k e e.symm := by
  have hn : (2 : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl 2
  refine ⟨hg,hk,(e.contMDiff.contDiff.of_le hn).contDiffOn,
    (e.symm.contMDiff.contDiff.of_le hn).contDiffOn,he,hi,
    (fun x _ => e.symm_apply_apply x),(fun y _ => e.apply_symm_apply y),?_⟩
  intro x hx u v
  have hd : (show E →L[ℝ] F from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) (e : E → F) x) =
      fderiv ℝ (e : E → F) x := mfderiv_eq_fderiv
  have hh := hm x hx u v
  rw [hd] at hh
  exact hh

theorem CoordinateIsometry.fderiv_inverse (h : CoordinateIsometry U V g k f r)
    {x : E} (hx : x ∈ U) :
    (fderiv ℝ r (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ f x).comp (fderiv ℝ r (f x)) = ContinuousLinearMap.id ℝ F := by
  have hU := h.source_metric.open_domain.mem_nhds hx
  have hV := h.target_metric.open_domain.mem_nhds (h.forward hx)
  have hf := (h.smooth.contDiffAt hU).differentiableAt (by decide)
  have hr := (h.smooth_inv.contDiffAt hV).differentiableAt (by decide)
  have hL : (r ∘ f) =ᶠ[𝓝 x] id :=
    Filter.Eventually.mono hU (fun y hy => h.left_inv y hy)
  have hR : (f ∘ r) =ᶠ[𝓝 (f x)] id :=
    Filter.Eventually.mono hV (fun y hy => h.right_inv y hy)
  have hc : HasFDerivAt f (fderiv ℝ f x) (r (f x)) := by
    rw [h.left_inv x hx]
    exact hf.hasFDerivAt
  refine ⟨?_,?_⟩
  · have q := (HasFDerivAt.comp (f := f) (g := r) x hr.hasFDerivAt hf.hasFDerivAt).fderiv
    rw [hL.fderiv_eq,fderiv_id] at q
    exact q.symm
  · have q := (HasFDerivAt.comp (f := r) (g := f) (f x) hc hr.hasFDerivAt).fderiv
    rw [hR.fderiv_eq,fderiv_id] at q
    exact q.symm

theorem CoordinateIsometry.fderiv_bijective (h : CoordinateIsometry U V g k f r)
    {x : E} (hx : x ∈ U) : Bijective (fderiv ℝ f x) := by
  obtain ⟨hL,hR⟩ := h.fderiv_inverse hx
  have hl (v : E) : fderiv ℝ r (f x) (fderiv ℝ f x v) = v :=
    congrArg (fun T : E →L[ℝ] E => T v) hL
  have hr (w : F) : fderiv ℝ f x (fderiv ℝ r (f x) w) = w :=
    congrArg (fun T : F →L[ℝ] F => T w) hR
  exact ⟨(show LeftInverse (fderiv ℝ r (f x)) (fderiv ℝ f x) from hl).injective,
    (show RightInverse (fderiv ℝ r (f x)) (fderiv ℝ f x) from hr).surjective⟩

theorem CoordinateIsometry.christoffel_change [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : CoordinateIsometry U V g k f r) {x : E} (hx : x ∈ U) (u v : E) :
    fderiv ℝ f x (christoffel g x u v) =
      christoffel k (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) +
        fderiv ℝ (fderiv ℝ f) x u v := by
  have hU := h.source_metric.open_domain.mem_nhds hx
  exact mixed_christoffel_germ h.source_metric h.target_metric hx (h.forward hx)
    (h.smooth.contDiffAt hU) (Filter.Eventually.mono hU h.preserves)
    (h.fderiv_bijective hx).2 u v

theorem coordinate_path_velocity {W : Set ℝ} {γ : ℝ → E} (ho : IsOpen U) (hw : IsOpen W)
    (hm : MapsTo γ W U) (hf : ContDiffOn ℝ 2 f U) (hγ : ContDiffOn ℝ 2 γ W)
    {t : ℝ} (ht : t ∈ W) :
    deriv (f ∘ γ) t = fderiv ℝ f (γ t) (deriv γ t) := by
  have hdf := (hf.contDiffAt (ho.mem_nhds (hm ht))).differentiableAt (by decide)
  have hdγ := (hγ.contDiffAt (hw.mem_nhds ht)).differentiableAt (by decide)
  exact (HasFDerivAt.comp_hasDerivAt (l := f) (f := γ) t hdf.hasFDerivAt hdγ.hasDerivAt).deriv

theorem coordinate_path_acceleration {W : Set ℝ} {γ : ℝ → E} (ho : IsOpen U) (hw : IsOpen W)
    (hm : MapsTo γ W U) (hf : ContDiffOn ℝ 2 f U) (hγ : ContDiffOn ℝ 2 γ W)
    {t : ℝ} (ht : t ∈ W) :
    deriv (deriv (f ∘ γ)) t =
      fderiv ℝ (fderiv ℝ f) (γ t) (deriv γ t) (deriv γ t) +
        fderiv ℝ f (γ t) (deriv (deriv γ) t) := by
  have hft := hf.contDiffAt (ho.mem_nhds (hm ht))
  have hd := ((hft.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have hγ' := (hγ.contDiffAt (hw.mem_nhds ht)).differentiableAt (by decide)
  have hγ'' := ((hγ.deriv_of_isOpen (m := 1) hw (by decide)).contDiffAt
      (hw.mem_nhds ht)).differentiableAt one_ne_zero
  have hCd := HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ f) (f := γ)
    t hd hγ'.hasDerivAt
  have hC := hCd.clm_apply hγ''.hasDerivAt
  have hEq : deriv (f ∘ γ) =ᶠ[𝓝 t] (fun s => fderiv ℝ f (γ s) (deriv γ s)) :=
    Filter.Eventually.mono (hw.mem_nhds ht)
      (fun _ hs => coordinate_path_velocity ho hw hm hf hγ hs)
  exact (hC.congr_of_eventuallyEq hEq).deriv

def residual (g : E → Gram E) (γ : ℝ → E) (t : ℝ) : E :=
  deriv (deriv γ) t + christoffel g (γ t) (deriv γ t) (deriv γ t)

theorem CoordinateIsometry.actual_residual_change [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (h : CoordinateIsometry U V g k f r)
    {W : Set ℝ} {γ : ℝ → E} (hw : IsOpen W) (hm : MapsTo γ W U)
    (hγ : ContDiffOn ℝ 2 γ W) {t : ℝ} (ht : t ∈ W) :
    residual k (f ∘ γ) t = fderiv ℝ f (γ t) (residual g γ t) := by
  have h1 := coordinate_path_velocity h.source_metric.open_domain hw hm h.smooth hγ ht
  have h2 := coordinate_path_acceleration h.source_metric.open_domain hw hm h.smooth hγ ht
  have hΓ := h.christoffel_change (hm ht) (deriv γ t) (deriv γ t)
  unfold residual
  rw [h1,h2,map_add,hΓ]
  simp only [Function.comp_apply]
  let b : F := fderiv ℝ (fderiv ℝ f) (γ t) (deriv γ t) (deriv γ t)
  let a : F := fderiv ℝ f (γ t) (deriv (deriv γ) t)
  let c : F := christoffel k (f (γ t)) (fderiv ℝ f (γ t) (deriv γ t))
    (fderiv ℝ f (γ t) (deriv γ t))
  change b + a + c = a + (c + b)
  calc
    b + a + c = b + (a + c) := add_assoc b a c
    _ = a + (b + c) := add_left_comm b a c
    _ = a + (c + b) := congrArg (fun z : F => a + z) (add_comm b c)

theorem CoordinateIsometry.actual_geodesic_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : CoordinateIsometry U V g k f r)
    {W : Set ℝ} {γ : ℝ → E} (hw : IsOpen W) (hm : MapsTo γ W U)
    (hγ : ContDiffOn ℝ 2 γ W) :
    ContDiffOn ℝ 2 (f ∘ γ) W ∧
    ((∀ t ∈ W, residual g γ t = 0) ↔ ∀ t ∈ W, residual k (f ∘ γ) t = 0) := by
  refine ⟨h.smooth.comp hγ hm, ?_⟩
  constructor
  · intro h0 t ht
    rw [h.actual_residual_change hw hm hγ ht,h0 t ht,map_zero]
  · intro h0 t ht
    apply (h.fderiv_bijective (hm ht)).1
    rw [← h.actual_residual_change hw hm hγ ht,h0 t ht,map_zero]

#print axioms CoordinateIsometry.of_native_model_diffeomorph
#print axioms CoordinateIsometry.fderiv_inverse
#print axioms CoordinateIsometry.fderiv_bijective
#print axioms CoordinateIsometry.christoffel_change
#print axioms coordinate_path_acceleration
#print axioms CoordinateIsometry.actual_residual_change
#print axioms CoordinateIsometry.actual_geodesic_iff

end CannasHarness.Smooth.Ch19MixedChristoffel
