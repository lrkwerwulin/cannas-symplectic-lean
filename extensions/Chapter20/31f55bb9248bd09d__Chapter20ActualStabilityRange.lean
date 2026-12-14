import CannasHarness.Chapter20ActualAffineStabilitySet
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
Cannas da Silva Proposition 20.7 and Homework 15 #4(b,c): the genuine
gradient covectors are exactly the stable affine tilts, and each is
realized at the unique minimizer. No quadratic growth is assumed.
This module proves the range and uniqueness, not the smooth inverse.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CannasHarness.Chapter20ActualStabilityRange

open CannasHarness.Chapter20ActualAffineStabilitySet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => (V →L[ℝ] ℝ)

/-- The tilted function remains convex on the same original vector
space; the linear part cancels in the two-point inequality. -/
theorem tilt_convex_actual (F : V → ℝ) (hF : ConvexOn ℝ univ F) (l : D) :
    ConvexOn ℝ univ (tilt F l) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  have hFv := hF.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hFv
  change F (a • x + b • y) - l (a • x + b • y) ≤
    a * (F x - l x) + b * (F y - l y)
  simp only [map_add,map_smul,smul_eq_mul]
  nlinarith only [hFv]

/-- At its own gradient covector the original point is the unique
strict minimum of the tilted function. The directional derivative is
zero at that point and increases strictly along every nonconstant ray. -/
theorem actual_gradient_tilt_strictly_minimizes (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v)
    (p x : V) (hxp : x ≠ p) :
    tilt F (fderiv ℝ F p) p < tilt F (fderiv ℝ F p) x := by
  let l := fderiv ℝ F p
  let v := x - p
  have hv : v ≠ 0 := sub_ne_zero.mpr hxp
  let line := fun t : ℝ => p + t • v
  let g : ℝ → ℝ := (tilt F l) ∘ line
  let dg := fun t : ℝ => (fderiv ℝ F (line t)) v - l v
  have hL (t : ℝ) : HasDerivAt line v t := by
    simpa only [line,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add p
  have hd (t : ℝ) : HasDerivAt g (dg t) t := by
    have h : HasFDerivAt (tilt F l) (fderiv ℝ F (line t) - l) (line t) :=
      (hF.differentiable (by simp) (line t)).hasFDerivAt.sub l.hasFDerivAt
    exact h.comp_hasDerivAt t (hL t)
  have hSmooth : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hd₂ (t : ℝ) : HasDerivAt dg (fderiv ℝ (fderiv ℝ F) (line t) v v) t := by
    have h := (hSmooth.differentiable (by simp) (line t)).hasFDerivAt.comp_hasDerivAt t (hL t)
    have h' := (h.clm_apply (hasDerivAt_const t v)).sub_const (l v)
    simpa only [dg,Function.comp_apply,map_zero,add_zero] using h'
  have hmono : StrictMono dg := strictMono_of_deriv_pos fun t => by
    rw [(hd₂ t).deriv]
    exact hpos (line t) v hv
  have hz : dg 0 = 0 := by simp [dg,line,l]
  have hg : Differentiable ℝ g := fun t => (hd t).differentiableAt
  obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_slope g zero_lt_one hg.continuous.continuousOn
    hg.differentiableOn
  have hs := hmono ht.1
  rw [hz,← (hd t).deriv,ht',sub_zero,div_one,sub_pos] at hs
  have ha : g 0 = tilt F l p := by simp [g,line,Function.comp_apply]
  have hb : g 1 = tilt F l x := by simp [g,line,v,Function.comp_apply]
  rwa [ha,hb] at hs

variable [FiniteDimensional ℝ V]

/-- Compactness produces a positive uniform separation on the whole
unit sphere about a strict minimum. This includes the empty sphere. -/
theorem strict_minimum_actual_sphere_gap (G : V → ℝ) (hG : Continuous G) (p : V)
    (hp : ∀ x : V, x ≠ p → G p < G x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Metric.sphere p 1, G p + δ ≤ G y := by
  by_cases hne : (Metric.sphere p 1).Nonempty
  · obtain ⟨q,hq,hmin⟩ := (isCompact_sphere p 1).exists_isMinOn hne hG.continuousOn
    have hqp : q ≠ p := by
      intro he
      subst q
      simp at hq
    refine ⟨G q - G p,sub_pos.mpr (hp q hqp),?_⟩
    intro y hy
    have hh : G q ≤ G y := hmin hy
    linarith only [hh]
  · exact ⟨1,zero_lt_one,fun y hy => (hne ⟨y,hy⟩).elim⟩

/-- The genuine centered convex secant sends the compact-sphere gap to
a positive radial linear lower bound on every outward ray. -/
theorem strict_minimum_actual_radial_margin (G : V → ℝ) (hG : Continuous G)
    (hconv : ConvexOn ℝ univ G) (p : V) (hp : ∀ x : V, x ≠ p → G p < G x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : V, 1 ≤ ‖x - p‖ → G p + δ * ‖x - p‖ ≤ G x := by
  obtain ⟨δ,hδ,hgap⟩ := strict_minimum_actual_sphere_gap G hG p hp
  refine ⟨δ,hδ,?_⟩
  intro x hx
  have hn : 0 < ‖x - p‖ := (zero_lt_one' ℝ).trans_le hx
  let t := 1 / ‖x - p‖
  have ht : 0 < t := one_div_pos.mpr hn
  have ht1 : t ≤ 1 := (div_le_one hn).mpr hx
  let y := p + t • (x - p)
  have hy_sub : y - p = t • (x - p) := by
    dsimp [y]
    abel
  have hy : y ∈ Metric.sphere p 1 := by
    rw [Metric.mem_sphere,dist_eq_norm,hy_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact div_mul_cancel₀ 1 hn.ne'
  have hyChord : y = (1 - t) • p + t • x := by
    dsimp [y]
    rw [smul_sub,sub_smul,one_smul]
    abel
  have hcv := hconv.2 (mem_univ p) (mem_univ x) (sub_nonneg.mpr ht1) ht.le
    (show 1 - t + t = 1 by ring)
  simp only [← hyChord,smul_eq_mul] at hcv
  have hY := hgap y hy
  have hprod : δ ≤ t * (G x - G p) := by nlinarith only [hcv,hY]
  change δ ≤ (1 / ‖x - p‖) * (G x - G p) at hprod
  rw [one_div_mul_eq_div] at hprod
  have hM := (le_div_iff₀ hn).mp hprod
  linarith only [hM]

/-- Every actual gradient covector is a stable tilt in the original
norm-to-infinity criterion, with no quadratic growth hypothesis. -/
theorem actual_gradient_is_stable (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) (p : V) :
    fderiv ℝ F p ∈ stableSet F := by
  let l := fderiv ℝ F p
  let G := tilt F l
  have hGc : Continuous G := hF.continuous.sub l.continuous
  have hconv := tilt_convex_actual F (convexOn_of_book_hessian F hF hpos) l
  have hm : ∀ x : V, x ≠ p → G p < G x :=
    actual_gradient_tilt_strictly_minimizes F hF hpos p
  obtain ⟨δ,hδ,hl⟩ := strict_minimum_actual_radial_margin G hGc hconv p hm
  intro A
  let R := max 1 ((A - G p)/δ)
  refine ⟨‖p‖ + R,?_⟩
  intro x hx
  have htri : ‖x‖ ≤ ‖x - p‖ + ‖p‖ := by
    simpa only [sub_add_cancel] using (norm_add_le (x - p) p)
  have hR : R ≤ ‖x - p‖ := by linarith only [htri,hx]
  have h1 : 1 ≤ ‖x - p‖ := (le_max_left _ _).trans hR
  have h2 : (A - G p)/δ ≤ ‖x - p‖ := (le_max_right _ _).trans hR
  have hA := (div_le_iff₀ hδ).mp h2
  have hL := hl x h1
  change A ≤ G x
  nlinarith only [hA,hL]

/-- Conversely coercivity of the original tilt makes its infimum a
true attained minimum, using compactness of one sufficiently big ball. -/
theorem stableTilt_attains_actual_minimum (F : V → ℝ) (hF : Continuous F)
    (l : D) (hl : l ∈ stableSet F) :
    ∃ p : V, ∀ x : V, tilt F l p ≤ tilt F l x := by
  obtain ⟨r,hr⟩ := hl (tilt F l 0)
  let R := max 1 r
  have h0 : (0 : V) ∈ Metric.closedBall 0 R :=
    Metric.mem_closedBall_self ((zero_le_one' ℝ).trans (le_max_left 1 r))
  have hc : Continuous (tilt F l) := hF.sub l.continuous
  obtain ⟨p,_,hmin⟩ := (isCompact_closedBall (0 : V) R).exists_isMinOn ⟨0,h0⟩ hc.continuousOn
  refine ⟨p,?_⟩
  intro x
  by_cases hx : x ∈ Metric.closedBall (0 : V) R
  · exact hmin hx
  · have hn : R < ‖x‖ := lt_of_not_ge fun hn => hx (by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hn)
    have hZero : tilt F l p ≤ tilt F l 0 := hmin h0
    exact hZero.trans (hr x ((le_max_right 1 r).trans hn.le))

omit [FiniteDimensional ℝ V] in
theorem actual_minimum_has_momentum (F : V → ℝ) (hF : Differentiable ℝ F)
    (l : D) (p : V) (hp : ∀ x : V, tilt F l p ≤ tilt F l x) :
    fderiv ℝ F p = l := by
  have hMin : IsMinOn (tilt F l) univ p := isMinOn_univ_iff.mpr hp
  have hLoc : IsLocalMin (tilt F l) p := hMin.isLocalMin univ_mem
  have hd : HasFDerivAt (tilt F l) (fderiv ℝ F p - l) p :=
    ((hF p).hasFDerivAt.sub l.hasFDerivAt)
  exact sub_eq_zero.mp (hLoc.hasFDerivAt_eq_zero hd)

/-- The literal covector image of the original derivative is exactly the
stable set, as in Proposition 20.7. -/
theorem actual_momentum_image_eq_stableSet (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) :
    Set.range (fderiv ℝ F) = stableSet F := by
  ext l
  constructor
  · rintro ⟨p,rfl⟩
    exact actual_gradient_is_stable F hF hpos p
  · intro h
    obtain ⟨p,hp⟩ := stableTilt_attains_actual_minimum F hF.continuous l h
    exact ⟨p,actual_minimum_has_momentum F (hF.differentiable (by simp)) l p hp⟩

/-- Each stable covector has exactly one original point with that
momentum, and exactly that point is its global tilted minimum. -/
theorem actual_stable_covector_unique_momentum_and_minimum (F : V → ℝ)
    (hF : ContDiff ℝ ∞ F)
    (hpos : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v)
    (l : D) (hl : l ∈ stableSet F) :
    ∃ p : V, fderiv ℝ F p = l ∧
      (∀ x : V, x ≠ p → tilt F l p < tilt F l x) ∧
      ∀ q : V, fderiv ℝ F q = l ↔ q = p := by
  obtain ⟨p,hp⟩ := stableTilt_attains_actual_minimum F hF.continuous l hl
  have he := actual_minimum_has_momentum F (hF.differentiable (by simp)) l p hp
  have hm (x : V) (hx : x ≠ p) : tilt F l p < tilt F l x := by
    rw [← he]
    exact actual_gradient_tilt_strictly_minimizes F hF hpos p x hx
  refine ⟨p,he,hm,?_⟩
  intro q
  constructor
  · intro hq
    by_contra hne
    have hbad := actual_gradient_tilt_strictly_minimizes F hF hpos q p (Ne.symm hne)
    rw [hq] at hbad
    exact (lt_asymm (hm q hne) hbad)
  · rintro rfl
    exact he

#print axioms actual_gradient_tilt_strictly_minimizes
#print axioms strict_minimum_actual_sphere_gap
#print axioms strict_minimum_actual_radial_margin
#print axioms actual_gradient_is_stable
#print axioms stableTilt_attains_actual_minimum
#print axioms actual_minimum_has_momentum
#print axioms actual_momentum_image_eq_stableSet
#print axioms actual_stable_covector_unique_momentum_and_minimum

end CannasHarness.Chapter20ActualStabilityRange
