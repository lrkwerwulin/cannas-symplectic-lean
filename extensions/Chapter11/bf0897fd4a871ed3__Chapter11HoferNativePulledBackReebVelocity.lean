import CannasHarness.Chapter11HoferNativeSelectedL1VelocitySlices
import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow

/-! An actual inverse native flow cancels its own reference
velocity. The remaining derivative of any smooth normed-space
observation is exactly the transported Reeb velocity error. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5800000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory Manifold
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip Ch27NativeCompactFlow Ch30ActualCircleCoupling
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,P)
local notation "IT" => ModelWithCorners.prod IE IR

/-- An exact derivative identity for the actual inverse flow, not
a differential bound in an arbitrary chart. -/
theorem native_inverse_flow_observation_hasDerivAt
    (R : SmoothVectorField E M) (Φ : ActualNativeCompleteFlow R)
    (hΦ : ContMDiff IT IE ∞ Φ.eval)
    (γ : ℝ→M) (hγ : ContMDiff IR IE ∞ γ)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (L t : ℝ) :
    let b := fun x : ℝ=>(γ x,-L*x)
    let D : (E×ℝ)→L[ℝ]V := mfderiv IT IV (j∘Φ.eval) (b t)
    HasDerivAt (fun x : ℝ=>j (Φ.eval (b x)))
      (D ((show ℝ→L[ℝ]E from mfderiv IR IE γ t) (1:ℝ)-L • (show E from R.atPoint (γ t)),0)) t := by
  let b := fun x : ℝ=>(γ x,-L*x)
  let C := j∘Φ.eval
  let D : (E×ℝ)→L[ℝ]V := mfderiv IT IV C (b t)
  let X : E := R.atPoint (γ t)
  let I : ℝ→L[ℝ]ℝ := 1
  let A : ℝ→L[ℝ]E := mfderiv IR IE γ t
  let U := I.smulRight (-L)
  let A₀ := I.smulRight (L • X)
  have hC : ContMDiff IT IV ∞ C := hj.comp hΦ
  have hD : HasMFDerivAt IT IV C (b t) D := (hC.mdifferentiableAt (by simp)).hasMFDerivAt
  have hγD : HasMFDerivAt IR IE γ t A := (hγ.mdifferentiableAt (by simp)).hasMFDerivAt
  have hT : HasDerivAt (fun x : ℝ=>-L*x) (-L) t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (-L)
  have hb : HasMFDerivAt IR IT b t (A.prod U) := hγD.prodMk hT.hasFDerivAt.hasMFDerivAt
  let q := fun x : ℝ=>L*(x-t)
  have hq0 : q t=0 := by simp [q]
  have hq : HasDerivAt q L t := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id t).sub_const t).const_mul L
  let Y : ℝ→M := fun x=>Φ.eval (γ t,x)
  let z : ℝ→M×ℝ := fun x=>(Y (q x),-L*t-q x)
  have hY : HasMFDerivAt IR IE Y (q t) (I.smulRight X) := by
    rw [hq0]
    have h := Φ.derivative (γ t) 0
    change HasMFDerivAt IR IE Y 0 (I.smulRight (show E from R.atPoint (Φ.eval (γ t,0)))) at h
    rw [Φ.zero] at h
    exact h
  have hCL : (I.smulRight X).comp (I.smulRight L)=A₀ := by
    apply ContinuousLinearMap.ext_ring
    simp only [A₀,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,show I 1=1 from rfl,
      one_smul,show ∀ x : ℝ, I x=x from fun _=>rfl]
  have hYq : HasMFDerivAt IR IE (Y∘q) t A₀ :=
    hCL ▸ (hY.comp t hq.hasFDerivAt.hasMFDerivAt)
  have hz : HasMFDerivAt IR IT z t (A₀.prod U) :=
    hYq.prodMk (hq.const_sub (-L*t)).hasFDerivAt.hasMFDerivAt
  have hPoint : b t=z t := by simp [b,z,Y,hq0,Φ.zero]
  have hzD : HasMFDerivAt IT IV C (z t) D := hPoint ▸ hD
  have hZ : C∘z=(fun _ : ℝ=>C (b t)) := by
    funext x
    change j (Φ.eval (Φ.eval (γ t,q x),-L*t-q x))=j (Φ.eval (γ t,-L*t))
    rw [←Φ.time_add,sub_add_cancel]
  have hZ' := hzD.comp t hz
  rw [hZ] at hZ'
  have hzero : D.comp (A₀.prod U)=0 :=
    hZ'.mfderiv.symm.trans (hasMFDerivAt_const _ _).mfderiv
  have hzero1 : D (L • X,-L)=0 := by
    have h := congrArg (fun T : ℝ→L[ℝ]V=>T 1) hzero
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply,A₀,U,show I 1=1 from rfl,one_smul,zero_apply] using h
  have hEq : (D.comp (A.prod U)) 1=D (A 1-L • X,0) := by
    change D (A 1,U 1)=D (A 1-L • X,0)
    have hU : U 1= -L := by simp only [U,ContinuousLinearMap.smulRight_apply,show I 1=1 from rfl,one_smul]
    rw [hU,show (A 1-L • X,(0:ℝ))=(A 1,-L)-(L • X,-L) by ext <;> simp,
      map_sub,hzero1,sub_zero]
  have hOut : HasFDerivAt (fun x : ℝ=>j (Φ.eval (b x))) (D.comp (A.prod U)) t :=
    (hD.comp t hb).hasFDerivAt
  have hObs : HasDerivAt (fun x : ℝ=>j (Φ.eval (b x))) ((D.comp (A.prod U)) (1:ℝ)) t := hOut.hasDerivAt
  rw [hEq] at hObs
  exact hObs

omit [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem native_half_target_row_smooth (u : P→M)
    (hu : ContMDiffOn IP IE ∞ u hoferOpenHalfPlane) (s : ℝ) (hs : 0<s) :
    ContMDiff IR IE ∞ (fun t : ℝ=>u (s,t)) := by
  have hC : ContDiff ℝ ∞ (fun t : ℝ=>(s,t)) := contDiff_const.prodMk contDiff_id
  exact hu.comp_contMDiff hC.contMDiff (fun t=>⟨hs,mem_univ t⟩)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem native_half_target_row_velocity (u : P→M)
    (hu : ContMDiffOn IP IE ∞ u hoferOpenHalfPlane) (s : ℝ) (hs : 0<s) (t : ℝ) :
    (show ℝ→L[ℝ]E from mfderiv IR IE (fun y : ℝ=>u (s,y)) t) (1:ℝ)=mfderiv IP IE u (s,t) domainT := by
  let l : ℝ→P := fun y=>(s,y)
  let I : ℝ→L[ℝ]ℝ := 1
  let D : ℝ→L[ℝ]P := mfderiv IR IP l t
  have hd : HasDerivAt l domainT t := (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hD : D=I.smulRight domainT := hd.hasFDerivAt.hasMFDerivAt.mfderiv
  have hZ : (s,t)∈hoferOpenHalfPlane := ⟨hs,mem_univ t⟩
  have hU := ((hu _ hZ).contMDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hZ)).mdifferentiableAt (by simp)
  let Du : P→L[ℝ]E := mfderiv IP IE u (s,t)
  let D' : ℝ→L[ℝ]E := mfderiv IR IE (u∘l) t
  have he : D'=Du.comp D := mfderiv_comp t hU hd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  change D' 1=Du domainT
  rw [he,ContinuousLinearMap.comp_apply,hD,ContinuousLinearMap.smulRight_apply,
    show I 1=1 from rfl,one_smul]

def native_half_angular_contact_error (α : Form E M 1) (R : SmoothVectorField E M)
    (u : P→M) (s t : ℝ) : E :=
  reebProjection α R (u (s,t)) (mfderiv IP IE u (s,t) domainT)

theorem actual_hofer_inverse_flow_observation_velocity
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeHalfStripCRMap α R J) (Φ : ActualNativeCompleteFlow R)
    (hΦ : ContMDiff IT IE ∞ Φ.eval) (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (s t L : ℝ) (hs : 0<s) :
    let D : (E×ℝ)→L[ℝ]V := mfderiv IT IV (j∘Φ.eval) (F.u (s,t),-L*t)
    let e := nativeCylinderPartial F.a domainS (s,t)-L
    HasDerivAt (fun x : ℝ=>j (Φ.eval (F.u (s,x),-L*x)))
      (D (native_half_angular_contact_error α R F.u s t,0)+e • D ((show E from R.atPoint (F.u (s,t))),0)) t := by
  let p := F.u (s,t)
  let X : E := R.atPoint p
  let w : E := mfderiv IP IE F.u (s,t) domainT
  let ξ := native_half_angular_contact_error α R F.u s t
  let e := nativeCylinderPartial F.a domainS (s,t)-L
  let D : (E×ℝ)→L[ℝ]V := mfderiv IT IV (j∘Φ.eval) (p,-L*t)
  have h := native_inverse_flow_observation_hasDerivAt R Φ hΦ (fun y : ℝ=>F.u (s,y))
    (native_half_target_row_smooth F.u F.smooth_u s hs) j hj L t
  dsimp only at h
  rw [native_half_target_row_velocity F.u F.smooth_u s hs t] at h
  have hb : nativeCylinderPartial F.a domainS (s,t)=Form.eval₁ α p w :=
    (F.equations (s,t) ⟨hs,mem_univ _⟩).real_s
  have hx : ξ=w-Form.eval₁ α p w • X := reebProjection_apply α R p w
  have hE : w-L • X=ξ+e • X := by
    rw [hx]
    dsimp [e]
    rw [hb,sub_smul]
    abel
  have hPair : ((w-L • X),(0:ℝ))=(ξ,0)+e • ((X,0):E×ℝ) := by
    ext <;> simp [hE]
  change HasDerivAt _ (D (w-L • X,0)) t at h
  rw [hPair,map_add,map_smul] at h
  exact h

#print axioms native_inverse_flow_observation_hasDerivAt
#print axioms native_half_target_row_velocity
#print axioms actual_hofer_inverse_flow_observation_velocity
end CannasHarness.Smooth.Ch11HoferEnergy
