import CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology MeasureTheory
namespace CannasHarness.Chapter28ActualCirclePhaseIntervalTransport

/-- The true real derivative of a circle-valued curve is tangential.
Its actual complex velocity is reconstructed from the imaginary
component of the logarithmic derivative, no angle choice. -/
theorem actualCircleCurve_tangent (z : ℝ→Circle) (t : ℝ) (v : ℂ)
    (hD : HasDerivAt (fun y=>(z y:ℂ)) v t) :
    v=((((z t:ℂ)⁻¹*v).im:ℂ)*Complex.I)*(z t:ℂ) := by
  have hR : HasDerivAt (fun y=>(z y:ℂ).re) v.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hD
  have hI : HasDerivAt (fun y=>(z y:ℂ).im) v.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hD
  have hN := (hR.mul hR).add (hI.mul hI)
  have hFn : (fun y => (z y:ℂ).re*(z y:ℂ).re+(z y:ℂ).im*(z y:ℂ).im)=(fun _ => (1:ℝ)) := by
    funext y
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,Circle.norm_coe,one_pow]
  change HasDerivAt (fun y => (z y:ℂ).re*(z y:ℂ).re+(z y:ℂ).im*(z y:ℂ).im) _ t at hN
  rw [hFn] at hN
  have hz := hN.unique (hasDerivAt_const t (1:ℝ))
  have hR0 : (((z t:ℂ)⁻¹)*v).re=0 := by
    rw [←Circle.coe_inv,Circle.coe_inv_eq_conj,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    linarith only [hz]
  have hUnit : (z t:ℂ)⁻¹*v=((((z t:ℂ)⁻¹*v).im:ℂ)*Complex.I) := by
    apply Complex.ext
    · simp [Complex.mul_re,hR0]
    · simp [Complex.mul_im]
  rw [←hUnit,mul_comm ((z t:ℂ)⁻¹*v),←mul_assoc,
    mul_inv_cancel₀ (Circle.coe_ne_zero _),one_mul]

/-- Actual single interval phase transport in its original Circle,
for continuous angular velocity and interior real derivative only.
Keeping the closed endpoints needs genuine continuity (not an
extension of the derivative outside the given interval). -/
theorem actualCirclePhase_interval_transport
    (z : ℝ→Circle) (w : ℝ→ℝ) {a b : ℝ} (hab : a≤b)
    (hz : ContinuousOn z (Icc a b))
    (hw : ContinuousOn w (Icc a b))
    (hD : ∀ t∈Ioo a b,HasDerivAt (fun y=>(z y:ℂ)) ((w t:ℂ)*Complex.I*(z t:ℂ)) t) :
    z b=z a*Circle.exp (∫ t in a..b,w t) := by
  rcases hab.eq_or_lt with rfl | hab'
  · rw [intervalIntegral.integral_same,Circle.exp_zero,mul_one]
  let P (t:ℝ) := ∫ u in a..t,w u
  let Q (t:ℝ) := ((-(P t):ℝ):ℂ)*Complex.I
  let F (t:ℝ) := (z t:ℂ)*Complex.exp (Q t)
  have hP : ContinuousOn P (Icc a b) := by
    have hW : ContinuousOn w (uIcc a b) := by simpa only [uIcc_of_le hab] using hw
    have hI : IntegrableOn w (uIcc a b) volume := hW.integrableOn_compact isCompact_uIcc
    simpa only [P,uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hI
  have hQ : ContinuousOn Q (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hP.neg).mul continuousOn_const
  have hF : ContinuousOn F (Icc a b) :=
    (continuous_subtype_val.comp_continuousOn hz).mul (Complex.continuous_exp.comp_continuousOn hQ)
  have hFD (t:ℝ) (ht:t∈Ioo a b) : HasDerivAt F 0 t := by
    have hwC : ContinuousAt w t :=
      hw.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)
    have hW : ContinuousOn w (uIcc a t) := by
      rw [uIcc_of_le ht.1.le]
      exact hw.mono (Icc_subset_Icc_right ht.2.le)
    have hI : IntervalIntegrable w volume a t := hW.intervalIntegrable
    have hPd : HasDerivAt P (w t) t :=
      intervalIntegral.integral_hasDerivAt_right hI
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hw.mono Ioo_subset_Icc_self) t ht) hwC
    have hQd : HasDerivAt Q (((-(w t):ℝ):ℂ)*Complex.I) t :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hPd.neg).mul_const _
    apply ((hD t ht).mul hQd.cexp).congr_deriv
    rw [Complex.ofReal_neg]
    ring
  obtain ⟨r,hr⟩ := isOpen_Ioo.exists_is_const_of_fderiv_eq_zero
    (convex_Ioo a b).isPreconnected (fun t ht=>(hFD t ht).differentiableAt.differentiableWithinAt)
    (by intro t ht; simpa using (hFD t ht).hasFDerivAt.fderiv)
  let A := Icc a b
  let B : Set A := (fun t : A=>F t) ⁻¹' {r}
  have hB : IsClosed B := isClosed_singleton.preimage (continuousOn_iff_continuous_restrict.mp hF)
  have hR : IsClosed ((Subtype.val : A→ℝ) '' B) := isClosed_Icc.isClosedMap_subtype_val B hB
  have hSub : Ioo a b⊆(Subtype.val : A→ℝ) '' B := by
    intro t ht
    exact ⟨⟨t,Ioo_subset_Icc_self ht⟩,mem_singleton_iff.mpr (hr t ht),rfl⟩
  have hWhole := closure_minimal hSub hR
  rw [closure_Ioo hab'.ne] at hWhole
  have he (t:ℝ) (ht:t∈A) : F t=r := by
    obtain ⟨s,hs,hs'⟩ := hWhole ht
    have hmem : F (s:ℝ)=r := mem_singleton_iff.mp hs
    exact hs' ▸ hmem
  have heq := (he b (right_mem_Icc.mpr hab)).trans (he a (left_mem_Icc.mpr hab)).symm
  have heq' : (z b:ℂ)*Complex.exp (Q b)=(z a:ℂ) := by
    change (z b:ℂ)*Complex.exp (Q b)=(z a:ℂ)*Complex.exp (Q a) at heq
    have h0 : Q a=0 := by simp [Q,P]
    simpa only [h0,Complex.exp_zero,mul_one] using heq
  apply Circle.ext
  rw [Circle.coe_mul,Circle.coe_exp]
  change (z b:ℂ)=(z a:ℂ)*Complex.exp ((P b:ℂ)*Complex.I)
  have hExp : Complex.exp (Q b)*Complex.exp ((P b:ℂ)*Complex.I)=1 := by
    rw [←Complex.exp_add]
    have h0 : Q b+(P b:ℂ)*Complex.I=0 := by simp [Q,neg_mul]
    rw [h0,Complex.exp_zero]
  have hh := congrArg (fun q : ℂ=>q*Complex.exp ((P b:ℂ)*Complex.I)) heq'
  simpa only [mul_assoc,hExp,mul_one] using hh

end CannasHarness.Chapter28ActualCirclePhaseIntervalTransport
