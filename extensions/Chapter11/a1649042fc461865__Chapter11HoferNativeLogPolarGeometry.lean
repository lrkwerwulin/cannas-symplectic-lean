import CannasHarness.Chapter11HoferNativeCutoffEnergy
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Positive conformal logarithmic polar coordinates. The t=0,1
seam is the nonpositive real ray. The literal scale is 2π in both
s and t, so the Jacobian is strictly positive, not just nonzero. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4900000
noncomputable section
open scoped ContDiff Topology
open Set Function Filter
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel

def nativeHoferTurn : ℝ := 2*Real.pi

theorem native_hofer_turn_pos : 0<nativeHoferTurn :=
  mul_pos (by norm_num) Real.pi_pos

def nativeHoferCircle (r t : ℝ) : P :=
  polarCoord.symm (r,nativeHoferTurn*t-Real.pi)

def nativeHoferLogPolar (z : P) : P :=
  nativeHoferCircle (Real.exp (nativeHoferTurn*z.1)) z.2

def nativeHoferQuarterTurn (v : P) : P := (-v.2,v.1)

def nativeHoferLogScale (z : P) : P :=
  (Real.exp (nativeHoferTurn*z.1),nativeHoferTurn*z.2-Real.pi)

def nativeHoferLogScaleDerivative (z : P) : P→L[ℝ]P :=
  (Real.exp (nativeHoferTurn*z.1) • (nativeHoferTurn • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
    (nativeHoferTurn • ContinuousLinearMap.snd ℝ ℝ ℝ)

def nativeHoferLogPolarDerivative (z : P) : P→L[ℝ]P :=
  (fderivPolarCoordSymm (nativeHoferLogScale z)).comp (nativeHoferLogScaleDerivative z)

def nativeHoferLogJacobian (z : P) : ℝ :=
  (nativeHoferTurn*Real.exp (nativeHoferTurn*z.1))^2

theorem native_hofer_log_Jacobian_pos (z : P) : 0<nativeHoferLogJacobian z :=
  sq_pos_of_pos (mul_pos native_hofer_turn_pos (Real.exp_pos _))

theorem native_hofer_circle_smooth : ContDiff ℝ ∞ (fun z : P=>nativeHoferCircle z.1 z.2) := by
  change ContDiff ℝ ∞ (fun z : P=>
    (z.1*Real.cos (nativeHoferTurn*z.2-Real.pi),z.1*Real.sin (nativeHoferTurn*z.2-Real.pi)))
  fun_prop

theorem native_hofer_log_polar_smooth : ContDiff ℝ ∞ nativeHoferLogPolar := by
  have h : ContDiff ℝ ∞ nativeHoferLogScale := by
    unfold nativeHoferLogScale
    fun_prop
  have hP : ContDiff ℝ ∞ (polarCoord.symm : P→P) := by
    change ContDiff ℝ ∞ (fun z : P=>(z.1*Real.cos z.2,z.1*Real.sin z.2))
    fun_prop
  exact hP.comp h

theorem native_hofer_log_polar_periodic (s : ℝ) :
    Function.Periodic (fun t : ℝ=>nativeHoferLogPolar (s,t)) 1 := by
  intro t
  have hA : nativeHoferTurn*(t+1)-Real.pi=(nativeHoferTurn*t-Real.pi)+2*Real.pi := by
    unfold nativeHoferTurn
    ring
  change (Real.exp (nativeHoferTurn*s)*Real.cos (nativeHoferTurn*(t+1)-Real.pi),
    Real.exp (nativeHoferTurn*s)*Real.sin (nativeHoferTurn*(t+1)-Real.pi))=_
  rw [hA,Real.cos_add_two_pi,Real.sin_add_two_pi]
  rfl

theorem native_hofer_log_scale_hasFDerivAt (z : P) :
    HasFDerivAt nativeHoferLogScale (nativeHoferLogScaleDerivative z) z := by
  have hS := (hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).const_mul nativeHoferTurn
  have hT := ((hasFDerivAt_snd (𝕜:=ℝ) (p:=z)).const_mul nativeHoferTurn).sub_const Real.pi
  exact hS.exp.prodMk hT

theorem native_hofer_log_polar_hasFDerivAt (z : P) :
    HasFDerivAt nativeHoferLogPolar (nativeHoferLogPolarDerivative z) z :=
  (hasFDerivAt_polarCoord_symm (nativeHoferLogScale z)).comp z (native_hofer_log_scale_hasFDerivAt z)

theorem native_hofer_log_polar_det (z : P) :
    (nativeHoferLogPolarDerivative z).det=nativeHoferLogJacobian z := by
  change LinearMap.det ((fderivPolarCoordSymm (nativeHoferLogScale z)).toLinearMap.comp
    (nativeHoferLogScaleDerivative z).toLinearMap)=_
  rw [LinearMap.det_comp,← ContinuousLinearMap.det,det_fderivPolarCoordSymm]
  have hD : nativeHoferLogScaleDerivative z=
      ((Real.exp (nativeHoferTurn*z.1)*nativeHoferTurn) • (1 : ℝ→L[ℝ]ℝ)).prodMap
        (nativeHoferTurn • (1 : ℝ→L[ℝ]ℝ)) := by
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext <;>
      simp [nativeHoferLogScaleDerivative,ContinuousLinearMap.prodMap,smul_eq_mul,mul_assoc]
  rw [hD,show (((Real.exp (nativeHoferTurn*z.1)*nativeHoferTurn) • (1 : ℝ→L[ℝ]ℝ)).prodMap
       (nativeHoferTurn • (1 : ℝ→L[ℝ]ℝ))).toLinearMap=
      LinearMap.prodMap (((Real.exp (nativeHoferTurn*z.1)*nativeHoferTurn) • (1 : ℝ→L[ℝ]ℝ)).toLinearMap)
       ((nativeHoferTurn • (1 : ℝ→L[ℝ]ℝ)).toLinearMap) from rfl,
      LinearMap.det_prodMap,LinearMap.det_ring,LinearMap.det_ring]
  simp [nativeHoferLogScale,nativeHoferLogJacobian,smul_eq_mul]; ring

private theorem native_fderiv_polar_symm_apply (z v : P) :
    fderivPolarCoordSymm z v=
      (Real.cos z.2*v.1+(-z.1*Real.sin z.2)*v.2,
      Real.sin z.2*v.1+(z.1*Real.cos z.2)*v.2) := by
  unfold fderivPolarCoordSymm
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp [smul_eq_mul,mul_comm,add_comm]

/-- The outward and counterclockwise velocities are an ordered
quarter-turn pair, including the exact common conformal scale. -/
theorem native_hofer_log_polar_columns (z : P) :
    nativeHoferLogPolarDerivative z domainS=nativeHoferTurn • nativeHoferLogPolar z ∧
    nativeHoferLogPolarDerivative z domainT=
      nativeHoferQuarterTurn (nativeHoferLogPolarDerivative z domainS) := by
  have hS : nativeHoferLogScaleDerivative z domainS=(Real.exp (nativeHoferTurn*z.1)*nativeHoferTurn,0) := by
    ext <;> simp [nativeHoferLogScaleDerivative,domainS,smul_eq_mul]
  have hT : nativeHoferLogScaleDerivative z domainT=(0,nativeHoferTurn) := by
    ext <;> simp [nativeHoferLogScaleDerivative,domainT,smul_eq_mul]
  constructor
  · simp only [nativeHoferLogPolarDerivative,ContinuousLinearMap.comp_apply,hS,native_fderiv_polar_symm_apply]
    ext <;> simp [nativeHoferLogScale,nativeHoferLogPolar,nativeHoferCircle,smul_eq_mul] <;> ring
  · simp only [nativeHoferLogPolarDerivative,ContinuousLinearMap.comp_apply,hS,hT,native_fderiv_polar_symm_apply]
    ext <;> simp [nativeHoferLogScale,nativeHoferQuarterTurn] <;> ring

def nativeHoferLogSlitStrip : Set P := univ×ˢ Ioo (0:ℝ) 1

theorem native_hofer_log_scale_mem_polar_target {z : P} (hz : z∈nativeHoferLogSlitStrip) :
    nativeHoferLogScale z∈polarCoord.target := by
  have hzT : z.2∈Ioo (0:ℝ) 1 := hz.2
  change 0<Real.exp (nativeHoferTurn*z.1) ∧
    -Real.pi<nativeHoferTurn*z.2-Real.pi ∧ nativeHoferTurn*z.2-Real.pi<Real.pi
  have hp := mul_pos native_hofer_turn_pos hzT.1
  have h1 := mul_lt_mul_of_pos_left hzT.2 native_hofer_turn_pos
  rw [mul_one] at h1
  exact ⟨Real.exp_pos _,by linarith,by unfold nativeHoferTurn at h1 ⊢; linarith⟩

theorem native_hofer_log_polar_injOn : InjOn nativeHoferLogPolar nativeHoferLogSlitStrip := by
  intro x hx y hy h
  have hs := polarCoord.symm.injOn (native_hofer_log_scale_mem_polar_target hx)
    (native_hofer_log_scale_mem_polar_target hy) h
  have hx₁ := Real.exp_injective (congrArg Prod.fst hs)
  have hx₂ := congrArg Prod.snd hs
  change nativeHoferTurn*x.1=nativeHoferTurn*y.1 at hx₁
  change nativeHoferTurn*x.2-Real.pi=nativeHoferTurn*y.2-Real.pi at hx₂
  exact Prod.ext (mul_left_cancel₀ native_hofer_turn_pos.ne' hx₁)
    (mul_left_cancel₀ native_hofer_turn_pos.ne' (sub_left_inj.mp hx₂))

/-- The true open slit domain, exactly one angular turn, has the
usual deleted nonpositive ray as its only missing plane points. -/
theorem native_hofer_log_polar_image : nativeHoferLogPolar '' nativeHoferLogSlitStrip=polarCoord.source := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact polarCoord.symm.map_source (native_hofer_log_scale_mem_polar_target hz)
  · intro hp
    let q := polarCoord p
    have hq : q∈polarCoord.target := polarCoord.map_source hp
    change 0<q.1 ∧ -Real.pi<q.2 ∧ q.2<Real.pi at hq
    let z : P := (Real.log q.1 / nativeHoferTurn,(q.2+Real.pi)/nativeHoferTurn)
    have hz : z∈nativeHoferLogSlitStrip := by
      refine ⟨mem_univ _,?_,?_⟩
      · exact div_pos (by linarith [hq.2.1]) native_hofer_turn_pos
      · apply (div_lt_iff₀ native_hofer_turn_pos).mpr
        unfold nativeHoferTurn
        linarith [hq.2.2]
    have he : nativeHoferLogScale z=q := by
      apply Prod.ext
      · change Real.exp (nativeHoferTurn*(Real.log q.1 / nativeHoferTurn))=q.1
        rw [mul_div_cancel₀ _ native_hofer_turn_pos.ne',Real.exp_log hq.1]
      · change nativeHoferTurn*((q.2+Real.pi)/nativeHoferTurn)-Real.pi=q.2
        rw [mul_div_cancel₀ _ native_hofer_turn_pos.ne',add_sub_cancel_right]
    refine ⟨z,hz,?_⟩
    change polarCoord.symm (nativeHoferLogScale z)=p
    rw [he]
    exact polarCoord.left_inv hp

#print axioms native_hofer_log_polar_hasFDerivAt
#print axioms native_hofer_log_polar_det
#print axioms native_hofer_log_polar_columns
#print axioms native_hofer_log_polar_injOn
#print axioms native_hofer_log_polar_image
end CannasHarness.Smooth.Ch11HoferEnergy
