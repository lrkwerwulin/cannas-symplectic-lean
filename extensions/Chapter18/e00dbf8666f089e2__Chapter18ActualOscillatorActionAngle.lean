import CannasHarness.Chapter18ActualOscillatorEnergyOrbit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Explicit signed oscillator action-angle geometry. The actual
positive-radius map uses rotating complex position/momentum;
its determinant gives dθ∧d(H/ω) in the original real phase plane. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open Set Function Complex
open scoped ContDiff Topology
namespace CannasHarness.Chapter18ActualOscillatorActionAngle

open Chapter18ActualOscillatorFlow Chapter18ActualOscillatorEnergyOrbit

private def angleInput : Phase →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Complex.I

private def radiusInput : Phase →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem angleInput_eq (a : Phase) : angleInput a = (a.1:ℂ)*Complex.I := by
  change a.1 • Complex.I = _
  rw [Complex.real_smul]

private theorem radiusInput_eq (a : Phase) : radiusInput a = (a.2:ℂ) := rfl

theorem polarPhase_smooth (m k : ℝ) : ContDiff ℝ ∞ (polarPhase m k) := by
  have h : polarPhase m k = decode (springScale m k) ∘
      (fun a : Phase ↦ radiusInput a * Complex.exp (angleInput a)) := by
    funext a
    simp only [Function.comp_apply,radiusInput_eq,angleInput_eq,polarPhase]
  rw [h]
  exact (decode _).contDiff.comp (radiusInput.contDiff.mul angleInput.contDiff.cexp)

private def phaseAtAngle (a : Phase) : ℂ := Complex.exp ((a.1:ℂ)*Complex.I)

/-- Actual derivative of the signed polar map, before scalar readout. -/
def polarDifferential (m k : ℝ) (a : Phase) : Phase →L[ℝ] Phase :=
  (decode (springScale m k)).comp
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((a.2:ℂ)*phaseAtAngle a*Complex.I)) +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (phaseAtAngle a)))

theorem polarPhase_hasFDerivAt (m k : ℝ) (a : Phase) :
    HasFDerivAt (polarPhase m k) (polarDifferential m k a) a := by
  have hr := radiusInput.hasFDerivAt (x := a)
  have hθ := (angleInput.hasFDerivAt (x := a)).cexp
  have h := (decode (springScale m k)).hasFDerivAt.comp a (hr.mul hθ)
  have hi : (decode (springScale m k) ∘
      (fun y : Phase ↦ radiusInput y * Complex.exp (angleInput y))) = polarPhase m k := by
    funext s
    simp only [Function.comp_apply,radiusInput_eq,angleInput_eq,polarPhase]
  change HasFDerivAt (decode (springScale m k) ∘
    (fun y : Phase ↦ radiusInput y * Complex.exp (angleInput y))) _ a at h
  rw [hi] at h
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp only [polarDifferential,ContinuousLinearMap.comp_apply,add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',radiusInput_eq,
    angleInput_eq,phaseAtAngle]
  congr 1
  rw [Complex.real_smul,Complex.real_smul]
  ring

theorem polarDifferential_coordinates (m k : ℝ) (a u : Phase) :
    polarDifferential m k a u =
      ((springScale m k)⁻¹ * (Real.cos a.1*u.2 - a.2*Real.sin a.1*u.1),
        -Real.sin a.1*u.2-a.2*Real.cos a.1*u.1) := by
  change decode (springScale m k)
      (u.1 • ((a.2:ℂ)*phaseAtAngle a*Complex.I)+u.2 • phaseAtAngle a) = _
  rw [decode_components]
  apply Prod.ext <;>
    simp [phaseAtAngle,Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im]
  all_goals ring_nf
  all_goals simp

/-- The literal usual canonical pair dq∧dp in the original real plane. -/
def canonicalPair (u v : Phase) : ℝ := u.1*v.2-v.1*u.2

theorem signed_polar_pullback (m k : ℝ) (a u v : Phase) :
    canonicalPair (polarDifferential m k a u) (polarDifferential m k a v) =
      (a.2/springScale m k)*(u.1*v.2-v.1*u.2) := by
  rw [polarDifferential_coordinates,polarDifferential_coordinates]
  unfold canonicalPair
  dsimp only [Prod.fst,Prod.snd]
  calc
    _ = (a.2/springScale m k)*(Real.sin a.1^2+Real.cos a.1^2)*(u.1*v.2-v.1*u.2) := by
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

def polarAction (m k : ℝ) (a : Phase) : ℝ :=
  energy m k (polarPhase m k a) / frequency m k

theorem actualPolarAction_eq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (a : Phase) :
    polarAction m k a = a.2^2/(2*springScale m k) := by
  rw [polarAction,polarPhase_energy hm hk,frequency]
  field_simp [hm.ne',(springScale_pos hm hk).ne']

theorem actualPolarAction_hasFDerivAt {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (a : Phase) :
    HasFDerivAt (polarAction m k)
      ((a.2/springScale m k) • ContinuousLinearMap.snd ℝ ℝ ℝ) a := by
  have h := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := a)).pow 2).const_mul
    (1/(2*springScale m k))
  have he : (fun q : Phase ↦ (1/(2*springScale m k))*q.2^2) = polarAction m k := by
    funext q
    rw [actualPolarAction_eq hm hk]
    ring
  change HasFDerivAt (fun q : Phase ↦ (1/(2*springScale m k))*q.2^2) _ a at h
  rw [he] at h
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  norm_num [nsmul_eq_mul,smul_eq_mul]
  field_simp [(springScale_pos hm hk).ne']

/-- Signed action-angle identity on real tangent vectors with the
actual derivative of the original H/ω, rather than a stipulated I. -/
theorem signed_native_pullback_dtheta_dAction {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a u v : Phase) :
    canonicalPair ((fderiv ℝ (polarPhase m k) a) u) ((fderiv ℝ (polarPhase m k) a) v) =
      u.1*(fderiv ℝ (polarAction m k) a v)-v.1*(fderiv ℝ (polarAction m k) a u) := by
  rw [(polarPhase_hasFDerivAt m k a).fderiv,signed_polar_pullback,
    (actualPolarAction_hasFDerivAt hm hk a).fderiv]
  change (a.2/springScale m k)*(u.1*v.2-v.1*u.2) =
    u.1*((a.2/springScale m k)*v.2)-v.1*((a.2/springScale m k)*u.2)
  ring

private theorem polarDifferential_injective {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {a : Phase} (ha : 0 < a.2) : Injective (polarDifferential m k a) := by
  have hc : a.2/springScale m k ≠ 0 := div_ne_zero ha.ne' (springScale_pos hm hk).ne'
  intro u v huv
  let w := u-v
  have hw : polarDifferential m k a w = 0 := by
    rw [show w = u-v from rfl,map_sub,huv,sub_self]
  have hθ := signed_polar_pullback m k a w (0,1)
  have hr := signed_polar_pullback m k a w (1,0)
  rw [hw] at hθ hr
  have hθ' : (a.2/springScale m k)*w.1 = 0 := by
    simpa [canonicalPair] using hθ.symm
  have hr' : (a.2/springScale m k)*(-w.2) = 0 := by
    simpa [canonicalPair] using hr.symm
  have w0 : w = 0 := by
    apply Prod.ext
    · exact (mul_eq_zero.mp hθ').resolve_left hc
    · exact neg_eq_zero.mp ((mul_eq_zero.mp hr').resolve_left hc)
  exact sub_eq_zero.mp w0

private def polarDerivativeEquiv {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) : Phase ≃L[ℝ] Phase :=
  (LinearEquiv.ofInjectiveEndo (polarDifferential m k a).toLinearMap
    (polarDifferential_injective hm hk ha)).toContinuousLinearEquiv

private theorem polarPhase_hasFDerivAt_equiv {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) :
    HasFDerivAt (polarPhase m k) (polarDerivativeEquiv hm hk a ha : Phase →L[ℝ] Phase) a :=
  polarPhase_hasFDerivAt m k a

private def positiveRadius : Set Phase := {a | 0 < a.2}
private theorem positiveRadius_isOpen : IsOpen positiveRadius :=
  isOpen_Ioi.preimage continuous_snd

/-- Actual local angular-radius chart, restricted to genuine positive radii. -/
def oscillatorPolarWindow {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) : OpenPartialHomeomorph Phase Phase :=
  (((polarPhase_smooth m k).contDiffAt.toOpenPartialHomeomorph (polarPhase m k)
    (polarPhase_hasFDerivAt_equiv hm hk a ha) (by simp))).restrOpen positiveRadius positiveRadius_isOpen

theorem oscillatorPolarWindow_apply {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) :
    (oscillatorPolarWindow hm hk a ha : Phase → Phase) = polarPhase m k := rfl

theorem oscillatorPolarWindow_source_center {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) : a ∈ (oscillatorPolarWindow hm hk a ha).source :=
  ⟨(polarPhase_smooth m k).contDiffAt.mem_toOpenPartialHomeomorph_source
    (polarPhase_hasFDerivAt_equiv hm hk a ha) (by simp), ha⟩

theorem oscillatorPolarWindow_inverse_smooth {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) :
    ContDiffOn ℝ ∞ ((oscillatorPolarWindow hm hk a ha).symm : Phase → Phase)
      (oscillatorPolarWindow hm hk a ha).target := by
  intro q hq
  let e := oscillatorPolarWindow hm hk a ha
  have hh : 0 < (e.symm q).2 := (e.map_target hq).2
  have hD : HasFDerivAt (e : Phase → Phase)
      (polarDerivativeEquiv hm hk (e.symm q) hh : Phase →L[ℝ] Phase) (e.symm q) :=
    polarPhase_hasFDerivAt_equiv hm hk (e.symm q) hh
  exact (e.contDiffAt_symm hq hD (polarPhase_smooth m k).contDiffAt).contDiffWithinAt

theorem oscillatorPolarWindow_target_positive_energy {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (a : Phase) (ha : 0 < a.2) {q : Phase}
    (hq : q ∈ (oscillatorPolarWindow hm hk a ha).target) : 0 < energy m k q := by
  let e := oscillatorPolarWindow hm hk a ha
  have hr : 0 < (e.symm q).2 := (e.map_target hq).2
  have he : polarPhase m k (e.symm q) = q := e.right_inv hq
  rw [← he,polarPhase_energy hm hk]
  positivity

/-- The actual local smooth angular-radius charts cover every original
positive-energy point, not just phase points of a chosen ray. -/
theorem oscillatorPolarWindow_covers_positive_energy {m k E : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hE : 0 < E) (x : EnergyLevel m k E) :
    ∃ (a : Phase) (ha : 0 < a.2),
      x.val ∈ (oscillatorPolarWindow hm hk a ha).target := by
  obtain ⟨θ,hθ⟩ := positive_energy_has_literal_angle hm hk hE x
  let a : Phase := (θ,energyRadius m E)
  have ha : 0 < a.2 := energyRadius_pos hm hE
  refine ⟨a,ha,?_⟩
  have he := (oscillatorPolarWindow hm hk a ha).map_source
      (oscillatorPolarWindow_source_center hm hk a ha)
  change polarPhase m k (θ,energyRadius m E) ∈ _ at he
  rwa [hθ] at he

#print axioms polarPhase_hasFDerivAt
#print axioms signed_native_pullback_dtheta_dAction
#print axioms oscillatorPolarWindow_source_center
#print axioms oscillatorPolarWindow_inverse_smooth
#print axioms oscillatorPolarWindow_target_positive_energy
#print axioms oscillatorPolarWindow_covers_positive_energy
end CannasHarness.Chapter18ActualOscillatorActionAngle
