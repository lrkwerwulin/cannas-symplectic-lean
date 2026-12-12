import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! The true spatial derivative of a jointly smooth flow obeys
the variational equation, obtained by the actual symmetric joint
second derivative. A conformal Liouville derivative therefore
gives the exact exponential two-form scaling on the full open
time interval on which the original trajectory remains local. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualLiouvilleFlowVariation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_viterbo_smooth_flow_spatial_derivative_ode
    (P : ℝ×E→E) (hP : ContDiff ℝ ∞ P) (V : E→E) (hV : ContDiff ℝ ∞ V)
    (hODE : ∀ t x,HasDerivAt (fun s : ℝ=>P (s,x)) (V (P (t,x))) t)
    (t : ℝ) (x u : E) :
    HasDerivAt (fun s=>fderiv ℝ (fun y=>P (s,y)) x u)
      (fderiv ℝ V (P (t,x)) (fderiv ℝ (fun y=>P (t,y)) x u)) t := by
  let D := fderiv ℝ P
  let A := fderiv ℝ D (t,x)
  let L : ((ℝ×E)→L[ℝ]E)→L[ℝ]E := ContinuousLinearMap.apply ℝ E ((0,u):ℝ×E)
  let K : ((ℝ×E)→L[ℝ]E)→L[ℝ]E := ContinuousLinearMap.apply ℝ E ((1,0):ℝ×E)
  have hC : ContDiff ℝ ∞ D := hP.fderiv_right (by rw [ENat.coe_top_add_one])
  have hD : HasFDerivAt D A (t,x) := (hC.differentiable (by simp) (t,x)).hasFDerivAt
  have hSpatial (s : ℝ) (y : E) :
      HasFDerivAt (fun z=>P (s,z)) ((D (s,y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    (hP.differentiable (by simp) (s,y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)
  have hSS (s : ℝ) (y : E) : fderiv ℝ (fun z=>P (s,z)) y u=D (s,y) (0,u) := by
    rw [(hSpatial s y).fderiv]
    rfl
  have hTime (s : ℝ) (y : E) : K (D (s,y))=V (P (s,y)) := by
    have h1 := ((hP.differentiable (by simp) (s,y)).hasFDerivAt.comp s
      (hasFDerivAt_prodMk_left s y)).hasDerivAt
    exact h1.unique (hODE s y)
  have hL : HasFDerivAt (fun z=>L (D z)) (L.comp A) (t,x) :=
    (L.hasFDerivAt (x:=D (t,x))).comp (t,x) hD
  have h1 : HasFDerivAt (fun s=>L (D (s,x)))
      ((L.comp A).comp (ContinuousLinearMap.inl ℝ ℝ E)) t :=
    HasFDerivAt.comp (f:=fun s : ℝ=>(s,x)) (g:=fun z : ℝ×E=>L (D z))
      (f':=ContinuousLinearMap.inl ℝ ℝ E) (g':=L.comp A) t hL (hasFDerivAt_prodMk_left (𝕜:=ℝ) t x)
  have hTimeOfSpatial : HasDerivAt (fun s=>L (D (s,x))) (A (1,0) (0,u)) t := h1.hasDerivAt
  have hK : HasFDerivAt (fun z=>K (D z)) (K.comp A) (t,x) :=
    (K.hasFDerivAt (x:=D (t,x))).comp (t,x) hD
  have h2 : HasFDerivAt (fun y=>K (D (t,y)))
      ((K.comp A).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    HasFDerivAt.comp (f:=fun y : E=>(t,y)) (g:=fun z : ℝ×E=>K (D z))
      (f':=ContinuousLinearMap.inr ℝ ℝ E) (g':=K.comp A) x hK (hasFDerivAt_prodMk_right (𝕜:=ℝ) t x)
  have hTimeFun : (fun y=>K (D (t,y)))=(fun y=>V (P (t,y))) := funext (hTime t)
  have hSpaceOfTime : HasFDerivAt (fun y=>V (P (t,y)))
      ((K.comp A).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
    rw [←hTimeFun]
    exact h2
  have hAll := (hV.differentiable (by simp) (P (t,x))).hasFDerivAt.comp x (hSpatial t x)
  have hComm := (hP.contDiffAt (x:=(t,x))).isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  have he : A (1,0) (0,u)=fderiv ℝ V (P (t,x)) (fderiv ℝ (fun y=>P (t,y)) x u) := by
    rw [hSS]
    calc
      A (1,0) (0,u)=A (0,u) (1,0) := hComm _ _
      _ = _ := congrArg (fun T : E→L[ℝ]E=>T u) (hSpaceOfTime.unique hAll)
  have hF : (fun s=>fderiv ℝ (fun y=>P (s,y)) x u)=(fun s=>L (D (s,x))) :=
    funext fun s=>hSS s x
  rwa [hF,←he]

end CannasHarness.Smooth.Ch11ViterboActualLiouvilleFlowVariation

namespace CannasHarness.Smooth.Ch11ViterboActualLiouvilleFlowVariation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_viterbo_original_local_liouville_flow_scales_form
    (J : E→L[ℝ]E) (P : ℝ×E→E) (hP : ContDiff ℝ ∞ P) (V : E→E) (hV : ContDiff ℝ ∞ V)
    (h0 : ∀x,P (0,x)=x)
    (hODE : ∀ t x,HasDerivAt (fun s : ℝ=>P (s,x)) (V (P (t,x))) t)
    {W : Set E}
    (hConf : ∀ y∈W,∀u v,inner ℝ (J (fderiv ℝ V y u)) v+
      inner ℝ (J u) (fderiv ℝ V y v)=inner ℝ (J u) v)
    {l h : ℝ} (hL : l<0) (hH : 0<h) (x u v : E)
    (hStay : ∀t∈Ioo l h,P (t,x)∈W) :
    ∀t∈Ioo l h,
      let A := fderiv ℝ (fun y=>P (t,y)) x
      inner ℝ (J (A u)) (A v)=Real.exp t*inner ℝ (J u) v := by
  let A : ℝ→E→L[ℝ]E := fun t=>fderiv ℝ (fun y=>P (t,y)) x
  let F : ℝ→ℝ := fun t=>inner ℝ (J (A t u)) (A t v)
  have hF (t : ℝ) (ht : t∈Ioo l h) : HasDerivAt F (F t) t := by
    have hu := actual_viterbo_smooth_flow_spatial_derivative_ode P hP V hV hODE t x u
    have hv := actual_viterbo_smooth_flow_spatial_derivative_ode P hP V hV hODE t x v
    have hU := J.hasFDerivAt.comp_hasDerivAt_of_eq t hu rfl
    have hh := HasDerivAt.inner ℝ hU hv
    change HasDerivAt F (inner ℝ (J (A t u)) (fderiv ℝ V (P (t,x)) (A t v))+
      inner ℝ (J (fderiv ℝ V (P (t,x)) (A t u))) (A t v)) t at hh
    rw [add_comm,hConf (P (t,x)) (hStay t ht)] at hh
    exact hh
  let G : ℝ→ℝ := fun t=>Real.exp (-t)*F t
  have hG (t : ℝ) (ht : t∈Ioo l h) : HasDerivAt G 0 t := by
    have hE : HasDerivAt (fun s : ℝ=>Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [mul_neg_one] using (hasDerivAt_neg t).exp
    have hd := hE.mul (hF t ht)
    change HasDerivAt G ((-Real.exp (-t))*F t+Real.exp (-t)*F t) t at hd
    rw [neg_mul,neg_add_cancel] at hd
    exact hd
  intro t ht
  have hc : G t=G 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs=>(hG s hs).differentiableAt.differentiableWithinAt)
    (fun s hs=>(hG s hs).deriv) ht ⟨hL,hH⟩
  have hA0 : A 0=ContinuousLinearMap.id ℝ E := by
    change fderiv ℝ (fun y=>P (0,y)) x=_
    rw [show (fun y=>P (0,y))=id from funext h0,fderiv_id]
  have hF0 : F 0=inner ℝ (J u) v := by simp only [F,hA0,ContinuousLinearMap.id_apply]
  change F t=Real.exp t*inner ℝ (J u) v
  calc
    F t=Real.exp t*G t := by
      change F t=Real.exp t*(Real.exp (-t)*F t)
      rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    _=Real.exp t*inner ℝ (J u) v := by
      rw [hc]
      simp only [G,neg_zero,Real.exp_zero,one_mul,hF0]

#print axioms actual_viterbo_smooth_flow_spatial_derivative_ode
#print axioms actual_viterbo_original_local_liouville_flow_scales_form
end CannasHarness.Smooth.Ch11ViterboActualLiouvilleFlowVariation
