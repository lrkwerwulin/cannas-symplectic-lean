import CannasHarness.CodexAIGCChapter27QuadraticCoordinates
import CannasHarness.CodexAIGCChapter27SmoothNormalCoefficient
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace
  ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup

namespace CannasHarness.Smooth.Ch27FlatMorseLemma

open Filter Set Metric
open scoped Topology ContDiff
open Ch27SmoothNormalCoefficient Ch27NormalCoefficient Ch27FlatNormalRays
open CannasHarness.Chapter27QuadraticCoordinates

universe u
variable {K N : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

local notation "Point" => K × N
local notation "Dual" => N →L[ℝ] ℝ
local notation "Forms" => N →L[ℝ] N →L[ℝ] ℝ

/-- A real finite-dimensional bilinear form with zero left radical defines
an equivalence to the continuous dual. -/
def normalDualEquiv (a : Forms) (h : ∀ x, (∀ y, a x y = 0) → x = 0) : N ≃L[ℝ] Dual := by
  let F : Module.Dual ℝ N ≃ₗ[ℝ] Dual := LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ Dual := Module.Finite.equiv F
  have dim : Module.finrank ℝ N = Module.finrank ℝ Dual :=
    Subspace.dual_finrank_eq.symm.trans F.finrank_eq
  have hi : Function.Injective a.toLinearMap :=
    a.toLinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦
      h x fun y ↦ DFunLike.congr_fun hx y)
  exact (a.toLinearMap.linearEquivOfInjective hi dim).toContinuousLinearEquiv

/-- The local Morse–Bott normal form on a flattened chart, using the
actual normal Hessian, not an externally supplied quadratic form. -/
theorem flat_morse_lemma (f : Point → ℝ) (s : Set Point) (hs : IsOpen s) (hz : (0 : Point) ∈ s)
    (hf : ContDiffOn ℝ ∞ f s)
    (hcrit : ∀ b : K, (b, (0 : N)) ∈ s → fderiv ℝ f (b, 0) = 0)
    (hnondeg : ∀ u : N, (∀ v : N, fderiv ℝ (fderiv ℝ f) 0 (0, u) (0, v) = 0) → u = 0) :
    ∃ e : OpenPartialHomeomorph Point Point, (0 : Point) ∈ e.source ∧ e 0 = 0 ∧
      ContDiffAt ℝ ∞ e 0 ∧ ContDiffAt ℝ ∞ e.symm 0 ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ Point) 0 ∧
      ∀ p ∈ e.source, (e p).1 = p.1 ∧ f p - f 0 =
        (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ f) 0 (0, (e p).2) (0, (e p).2)) := by
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hs 0 hz
  let U : Set K := Metric.ball 0 r
  let V : Set Point := U ×ˢ Metric.ball (0 : N) r
  have hVs : V ⊆ s := by
    change Metric.ball (0 : K) r ×ˢ Metric.ball (0 : N) r ⊆ s
    rw [ball_prod_same]
    exact hrs
  have hU0 : (0 : K) ∈ U := Metric.mem_ball_self hr
  have hV0 : (0 : Point) ∈ V := ⟨hU0, Metric.mem_ball_self hr⟩
  have hVo : IsOpen V := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hmap : ∀ b ∈ U, (b, (0 : N)) ∈ s := fun b hb ↦
    hVs ⟨hb, Metric.mem_ball_self hr⟩
  have hseg : ∀ p ∈ V, MapsTo (normalRay p.1 p.2) (uIcc (0 : ℝ) 1) s := by
    intro p hp t ht
    have hti : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
    apply hVs
    refine ⟨hp.1, ?_⟩
    change t • p.2 ∈ Metric.ball (0 : N) r
    have hnorm : ‖p.2‖ < r := by simpa [mem_ball, dist_zero_right] using hp.2
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hti.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hti.2) (norm_nonneg p.2)]
  let a : Point → Forms := fun p => normalBilinearCoefficient f p.1 p.2
  have ha0 (u v : N) : a 0 u v =
      (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ f) 0 (0, u) (0, v)) :=
    normalBilinearCoefficient_at_center f s hs hf hz u v
  have hzero : ∀ u, (∀ v, a 0 u v = 0) → u = 0 := by
    intro u hu
    apply hnondeg u
    intro v
    have h := hu v
    rw [ha0] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  let D := normalDualEquiv (a 0) hzero
  have hD : ∀ x y, D x y = D y x := normalBilinearCoefficient_symmetric f s hs hf 0 0 (hseg 0 hV0)
  have hDa : a 0 = D.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    rfl
  have hcont : ContDiffAt ℝ ∞ a 0 :=
    (normalBilinearCoefficient_contDiffOn f s V hs hVo hf hseg).contDiffAt (hVo.mem_nhds hV0)
  have hnear : ∀ᶠ p in 𝓝 (0 : Point), (∀ x y, a p x y = a p y x) ∧
      f p - f 0 = a p p.2 p.2 := by
    filter_upwards [hVo.mem_nhds hV0] with p hp
    exact ⟨normalBilinearCoefficient_symmetric f s hs hf p.1 p.2 (hseg p hp),
      normalBilinearCoefficient_recovers_scalar f s hs hf U Metric.isOpen_ball
        (convex_ball _ _) hmap (fun b hb ↦ hcrit b (hmap b hb)) hU0 p.1 hp.1 p.2 (hseg p hp)⟩
  obtain ⟨e, he0, he00, he, hei, hd, hform⟩ :=
    quadratic_coordinates_of_coefficient f a D hD hDa hcont hnear
  refine ⟨e, he0, he00, he, hei, hd, fun p hp ↦ ⟨(hform p hp).1, ?_⟩⟩
  exact (hform p hp).2.trans (ha0 (e p).2 (e p).2)

end CannasHarness.Smooth.Ch27FlatMorseLemma
