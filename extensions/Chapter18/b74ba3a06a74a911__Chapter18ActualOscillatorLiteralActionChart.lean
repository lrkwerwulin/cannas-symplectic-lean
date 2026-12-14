import CannasHarness.Chapter18ActualOscillatorActionAngle
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Literal oscillator phase coordinates (θ,H/ω), on the actual local polar windows.
The action inverse uses only the positive real square root; smoothness is
proved by the ordinary inverse function theorem on this very inverse. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section
open Set Function Filter
open scoped ContDiff Topology
namespace CannasHarness.Chapter18ActualOscillatorLiteralActionChart
open Chapter18ActualOscillatorFlow Chapter18ActualOscillatorEnergyOrbit
  Chapter18ActualOscillatorActionAngle

private def rightHalfPlane : Set Phase := {z | 0 < z.2}
private theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_Ioi.preimage continuous_snd

/-- Keep the angle and use the actual H/ω of the original polar state. -/
def toLiteralAction (m k : ℝ) (z : Phase) : Phase := (z.1, polarAction m k z)

/-- The inverse radius formula on the positive action half-plane. -/
def fromLiteralAction (m k : ℝ) (z : Phase) : Phase :=
  (z.1, Real.sqrt (2 * springScale m k * z.2))

theorem toLiteralAction_smooth {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    ContDiff ℝ ∞ (toLiteralAction m k) := by
  have hh : toLiteralAction m k =
      fun a : Phase ↦ (a.1, a.2 ^ 2 / (2 * springScale m k)) := by
    funext a
    unfold toLiteralAction
    rw [actualPolarAction_eq hm hk]
  rw [hh]
  fun_prop

/-- This is an honest open partial equivalence of two positive half-planes. -/
def literalActionHalfPlane {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    OpenPartialHomeomorph Phase Phase where
  toFun := toLiteralAction m k
  invFun := fromLiteralAction m k
  source := rightHalfPlane
  target := rightHalfPlane
  map_source' z hz := by
    change 0 < z.2 at hz
    change 0 < polarAction m k z
    rw [actualPolarAction_eq hm hk]
    have hb := springScale_pos hm hk
    positivity
  map_target' z hz := by
    change 0 < z.2 at hz
    change 0 < Real.sqrt (2 * springScale m k * z.2)
    have hb := springScale_pos hm hk
    positivity
  left_inv' z hz := by
    change 0 < z.2 at hz
    apply Prod.ext
    · rfl
    · change Real.sqrt (2 * springScale m k * polarAction m k z) = z.2
      rw [actualPolarAction_eq hm hk]
      have he : 2 * springScale m k * (z.2 ^ 2 / (2 * springScale m k)) = z.2 ^ 2 := by
        field_simp [(springScale_pos hm hk).ne']
      rw [he, Real.sqrt_sq_eq_abs, abs_of_pos hz]
  right_inv' z hz := by
    change 0 < z.2 at hz
    apply Prod.ext
    · rfl
    · change polarAction m k (fromLiteralAction m k z) = z.2
      rw [actualPolarAction_eq hm hk]
      change Real.sqrt (2 * springScale m k * z.2) ^ 2 / (2 * springScale m k) = z.2
      have hb := springScale_pos hm hk
      rw [Real.sq_sqrt (by positivity)]
      field_simp [hb.ne']
  open_source := isOpen_rightHalfPlane
  open_target := isOpen_rightHalfPlane
  continuousOn_toFun := (toLiteralAction_smooth hm hk).continuous.continuousOn
  continuousOn_invFun := (show Continuous (fromLiteralAction m k) from by
    unfold fromLiteralAction
    exact continuous_fst.prodMk (Real.continuous_sqrt.comp (continuous_const.mul continuous_snd))).continuousOn

private def literalActionDerivative (m k : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((z.2 / springScale m k) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem toLiteralAction_hasFDerivAt {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (z : Phase) : HasFDerivAt (toLiteralAction m k) (literalActionDerivative m k z) z :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk (actualPolarAction_hasFDerivAt hm hk z)

private theorem literalActionDerivative_inj {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {z : Phase} (hz : 0 < z.2) : Injective (literalActionDerivative m k z) := by
  intro u v huv
  apply Prod.ext
  · have h' := congrArg (fun x : Phase ↦ x.1) huv
    exact h'
  · have h : (z.2 / springScale m k) * u.2 = (z.2 / springScale m k) * v.2 :=
      congrArg Prod.snd huv
    exact mul_left_cancel₀ (div_ne_zero hz.ne' (springScale_pos hm hk).ne') h

private def literalActionDerivativeEquiv {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (z : Phase) (hz : 0 < z.2) : Phase ≃L[ℝ] Phase :=
  (LinearEquiv.ofInjectiveEndo (literalActionDerivative m k z).toLinearMap
    (literalActionDerivative_inj hm hk hz)).toContinuousLinearEquiv

theorem fromLiteralAction_smoothAt {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {y : Phase} (hy : 0 < y.2) : ContDiffAt ℝ ∞ (fromLiteralAction m k) y := by
  let e := literalActionHalfPlane hm hk
  have hr : 0 < (fromLiteralAction m k y).2 := e.map_target hy
  have hD : HasFDerivAt (e : Phase → Phase)
      (literalActionDerivativeEquiv hm hk (fromLiteralAction m k y) hr : Phase →L[ℝ] Phase)
      (e.symm y) := toLiteralAction_hasFDerivAt hm hk _
  exact e.contDiffAt_symm hy hD (toLiteralAction_smooth hm hk).contDiffAt

/-- The actual original phase-space chart to angle and literal action. -/
def oscillatorLiteralActionChart {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) : OpenPartialHomeomorph Phase Phase :=
  (oscillatorPolarWindow hm hk a ha).symm.trans (literalActionHalfPlane hm hk)

private theorem original_window_positiveRadius {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) {r : Phase}
    (hr : r ∈ (oscillatorPolarWindow hm hk a ha).source) : 0 < r.2 := by
  exact hr.2

theorem literal_chart_source_eq {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) :
    (oscillatorLiteralActionChart hm hk a ha).source =
      (oscillatorPolarWindow hm hk a ha).target := by
  let p := oscillatorPolarWindow hm hk a ha
  change (p.symm.trans (literalActionHalfPlane hm hk)).source = p.target
  rw [OpenPartialHomeomorph.trans_source]
  exact inter_eq_left.mpr fun x hx ↦ original_window_positiveRadius hm hk a ha (p.map_target hx)

/-- No original positive-energy phase point is omitted by the genuine action windows. -/
theorem literal_charts_cover_positive_energy {m k E : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hE : 0 < E) (x : EnergyLevel m k E) :
    ∃ (a : Phase) (ha : 0 < a.2),
      x.val ∈ (oscillatorLiteralActionChart hm hk a ha).source := by
  obtain ⟨a,ha,hx⟩ := oscillatorPolarWindow_covers_positive_energy hm hk hE x
  refine ⟨a,ha,?_⟩
  rwa [literal_chart_source_eq hm hk a ha]

theorem literal_chart_actual_action {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) {x : Phase}
    (hx : x ∈ (oscillatorLiteralActionChart hm hk a ha).source) :
    (oscillatorLiteralActionChart hm hk a ha x).2 = energy m k x / frequency m k := by
  rw [literal_chart_source_eq hm hk a ha] at hx
  let p := oscillatorPolarWindow hm hk a ha
  have h : polarPhase m k (p.symm x) = x := p.right_inv hx
  change energy m k (polarPhase m k (p.symm x)) / frequency m k = _
  rw [h]

theorem literal_chart_smooth {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) :
    ContDiffOn ℝ ∞ (oscillatorLiteralActionChart hm hk a ha : Phase → Phase)
      (oscillatorLiteralActionChart hm hk a ha).source := by
  rw [literal_chart_source_eq hm hk a ha]
  exact (toLiteralAction_smooth hm hk).comp_contDiffOn (oscillatorPolarWindow_inverse_smooth hm hk a ha)

theorem literal_chart_inverse_smooth {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) :
    ContDiffOn ℝ ∞ ((oscillatorLiteralActionChart hm hk a ha).symm : Phase → Phase)
      (oscillatorLiteralActionChart hm hk a ha).target := by
  intro y hy
  have hpos : 0 < y.2 := hy.1
  exact ((polarPhase_smooth m k).contDiffAt.comp y
    (fromLiteralAction_smoothAt hm hk hpos)).contDiffWithinAt

/-- Exact Darboux pairing on the literal positive-action chart, using the
actual derivative of this chart's inverse on its entire target. -/
theorem literal_chart_inverse_signed_pairing {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) {y : Phase}
    (hy : y ∈ (oscillatorLiteralActionChart hm hk a ha).target) (u v : Phase) :
    canonicalPair
      (fderiv ℝ ((oscillatorLiteralActionChart hm hk a ha).symm : Phase → Phase) y u)
      (fderiv ℝ ((oscillatorLiteralActionChart hm hk a ha).symm : Phase → Phase) y v) =
      u.1*v.2-v.1*u.2 := by
  let R := literalActionHalfPlane hm hk
  have hy' : y ∈ R.target := hy.1
  let z := fromLiteralAction m k y
  let G := fderiv ℝ (fromLiteralAction m k) y
  have hG : HasFDerivAt (fromLiteralAction m k) G y :=
    (fromLiteralAction_smoothAt hm hk hy.1).differentiableAt (by simp) |>.hasFDerivAt
  have hleft := (toLiteralAction_hasFDerivAt hm hk z).comp y hG
  have hId : (toLiteralAction m k ∘ fromLiteralAction m k) =ᶠ[𝓝 y] id := by
    filter_upwards [R.open_target.mem_nhds hy'] with x hx
    exact R.right_inv hx
  have hLin : (literalActionDerivative m k z).comp G = ContinuousLinearMap.id ℝ Phase := by
    rw [← hleft.fderiv, hId.fderiv_eq, fderiv_id]
  have hpair (w : Phase) : (G w).1 = w.1 ∧
      fderiv ℝ (polarAction m k) z (G w) = w.2 := by
    have hv := DFunLike.congr_fun hLin w
    constructor
    · have h' := congrArg (fun x : Phase ↦ x.1) hv
      exact h'
    · rw [(actualPolarAction_hasFDerivAt hm hk z).fderiv]
      exact congrArg Prod.snd hv
  have hInv : HasFDerivAt ((oscillatorLiteralActionChart hm hk a ha).symm : Phase → Phase)
      ((polarDifferential m k z).comp G) y := by
    change HasFDerivAt (polarPhase m k ∘ fromLiteralAction m k) _ y
    exact (polarPhase_hasFDerivAt m k z).comp y hG
  rw [hInv.fderiv]
  change canonicalPair (polarDifferential m k z (G u)) (polarDifferential m k z (G v)) = _
  rw [← (polarPhase_hasFDerivAt m k z).fderiv,
    signed_native_pullback_dtheta_dAction hm hk, (hpair u).1, (hpair u).2,
    (hpair v).1, (hpair v).2]

/-- No global lifted real angle is asserted: the exact forward and
translated coordinates must lie in the same real chart target. -/
theorem literal_chart_translates_original_flow {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) {y : Phase} (t : ℝ)
    (hy : y ∈ (oscillatorLiteralActionChart hm hk a ha).target)
    (ht : (y.1+frequency m k*t,y.2) ∈ (oscillatorLiteralActionChart hm hk a ha).target) :
    let C := oscillatorLiteralActionChart hm hk a ha
    C.symm y ∈ C.source ∧
    flow m k t (C.symm y) ∈ C.source ∧
    C (flow m k t (C.symm y)) = (y.1+frequency m k*t,y.2) := by
  let C := oscillatorLiteralActionChart hm hk a ha
  have h : flow m k t (C.symm y) = C.symm (y.1+frequency m k*t,y.2) :=
    polarPhase_actual_angle_translation hm hk t (fromLiteralAction m k y)
  exact ⟨C.map_target hy, h.symm ▸ C.map_target ht, h.symm ▸ C.right_inv ht⟩

theorem literal_chart_translates_original_flow_locally {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) {y : Phase}
    (hy : y ∈ (oscillatorLiteralActionChart hm hk a ha).target) :
    let C := oscillatorLiteralActionChart hm hk a ha
    ∀ᶠ t : ℝ in 𝓝 0,
      flow m k t (C.symm y) ∈ C.source ∧
      C (flow m k t (C.symm y)) = (y.1+frequency m k*t,y.2) := by
  let C := oscillatorLiteralActionChart hm hk a ha
  have hopen : IsOpen ((fun t : ℝ ↦ (y.1 + frequency m k * t,y.2)) ⁻¹' C.target) :=
    C.open_target.preimage (by fun_prop)
  have hzero : (0:ℝ) ∈ (fun t : ℝ ↦ (y.1+frequency m k*t,y.2)) ⁻¹' C.target := by
    simpa using hy
  filter_upwards [hopen.mem_nhds hzero] with t ht
  exact (literal_chart_translates_original_flow hm hk a ha t hy ht).2

#print axioms literalActionHalfPlane
#print axioms literal_chart_source_eq
#print axioms literal_charts_cover_positive_energy
#print axioms literal_chart_actual_action
#print axioms literal_chart_smooth
#print axioms literal_chart_inverse_smooth
#print axioms literal_chart_inverse_signed_pairing
#print axioms literal_chart_translates_original_flow_locally
end CannasHarness.Chapter18ActualOscillatorLiteralActionChart
