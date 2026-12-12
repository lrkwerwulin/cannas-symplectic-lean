import CannasHarness.Chapter10ActualProtectedLocalEndpoint
import CannasHarness.Chapter06AlternatingPullbackSmooth
import CannasHarness.Chapter10GrayNativeContactCoordinates

/-! Actual transport of a smooth Pfaff tensor along the protected
local time-dependent flow. If the genuine spacetime Pfaff tensor and
its exterior differential both annihilate the suspension direction,
the exact initial and final slice pullbacks agree. No contact
normal form or endpoint equality is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology Metric Manifold ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ActualProtectedPfaffTransport
open Ch10ActualProtectedLocalSuspension Ch10ActualProtectedLocalEndpoint
open Ch06AlternatingPullbackSmooth Ch10GrayNativeContactCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "F" => (E×ℝ)
local notation "AltF" => (F [⋀^Fin 1]→L[ℝ]ℝ)
local notation "AltE" => (E [⋀^Fin 1]→L[ℝ]ℝ)

private theorem local_pfaff_time_covar_derivative {W : Set F} (hW : IsOpen W)
    (Θ : F→AltF) (hΘ : ContDiffOn ℝ ∞ Θ W)
    (c : ℝ) (hClock : ∀q∈W,Θ q ![(0,1)]=c)
    (hExt : ∀q∈W,∀ v : F,extDeriv Θ q ![(0,1),v]=0) {q : F} (hq : q∈W) (v : F) :
    fderiv ℝ (fun y=>unbundleOne (Θ y)) q (0,1) v=0 := by
  let a : F→Dual F := fun y=>unbundleOne (Θ y)
  have hΘq := hΘ.contDiffAt (hW.mem_nhds hq)
  have hU : ContDiff ℝ ∞ (fun T : AltF=>(unbundleOne T : Dual F)) :=
    (unbundleOne (E:=F)).contDiff
  have ha : ContDiffAt ℝ ∞ a q := hU.contDiffAt.comp q hΘq
  let D : F→L[ℝ]Dual F := fderiv ℝ a q
  let L := ContinuousLinearMap.apply ℝ ℝ ((0,1):F)
  have hD : HasFDerivAt (fun y=>a y (0,1)) (L.comp D) q :=
    (L.hasFDerivAt (x:=a q)).comp q (ha.differentiableAt (by simp)).hasFDerivAt
  have hEq : (fun y=>a y (0,1))=ᶠ[𝓝 q] (fun _=>c) := by
    filter_upwards [hW.mem_nhds hq] with y hy
    exact (unbundleOne_apply (Θ y) (0,1)).trans (hClock y hy)
  have hZero : L.comp D=0 := by rw [←hD.fderiv,hEq.fderiv_eq]; simp
  have hv : D v (0,1)=0 := congrArg (fun T : F→L[ℝ]ℝ=>T v) hZero
  have h := dCoordinate_unbundleOne_eq_extDeriv Θ (hΘq.differentiableAt (by simp)) (0,1) v
  rw [hExt q hq v] at h
  change D (0,1) v-D v (0,1)=0 at h
  rw [hv,sub_zero] at h
  exact h

theorem local_pfaff_horizontal_same_value {U : Set E} {l r : ℝ} (hU : IsOpen U)
    (Θ : F→AltF) (hΘ : ContDiffOn ℝ ∞ Θ (U×ˢIoo l r))
    (c : ℝ) (hClock : ∀q∈U×ˢIoo l r,Θ q ![(0,1)]=c)
    (hExt : ∀q∈U×ˢIoo l r,∀ v : F,extDeriv Θ q ![(0,1),v]=0)
    {x : E} (hx : x∈U) {s t : ℝ} (hs : s∈Ioo l r) (ht : t∈Ioo l r) (v : E) :
    Θ (x,s) ![(v,0)]=Θ (x,t) ![(v,0)] := by
  let a : F→Dual F := fun y=>unbundleOne (Θ y)
  let g : ℝ→ℝ := fun z=>a (x,z) (v,0)
  have hOpen : IsOpen (U×ˢIoo l r) := hU.prod isOpen_Ioo
  have hg (z : ℝ) (hz : z∈Ioo l r) : HasDerivAt g 0 z := by
    let w : F := (x,z)
    let j : ℝ→F := fun u=>(x,u)
    let D : F→L[ℝ]Dual F := fderiv ℝ a w
    let L := ContinuousLinearMap.apply ℝ ℝ ((v,0):F)
    have hw : w∈U×ˢIoo l r := ⟨hx,hz⟩
    have hA : ContDiff ℝ ∞ (fun T : AltF=>(unbundleOne T : Dual F)) :=
      (unbundleOne (E:=F)).contDiff
    have ha₀ : ContDiffAt ℝ ∞ a w := hA.contDiffAt.comp w
      (hΘ.contDiffAt (hOpen.mem_nhds hw))
    have hD : HasFDerivAt (fun y=>a y (v,0)) (L.comp D) w :=
      (L.hasFDerivAt (x:=a w)).comp w (ha₀.differentiableAt (by simp)).hasFDerivAt
    have hJ : HasFDerivAt j (ContinuousLinearMap.inr ℝ E ℝ) z :=
      hasFDerivAt_prodMk_right x z
    have hdir : D (0,1) (v,0)=0 := local_pfaff_time_covar_derivative hOpen Θ hΘ c hClock hExt hw (v,0)
    have hT : HasDerivAt g (D (0,1) (v,0)) z := (hD.comp z hJ).hasDerivAt
    rwa [hdir] at hT
  have hEq : g s=g t := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo l r).isPreconnected
    (fun z hz=>(hg z hz).differentiableAt.differentiableWithinAt)
    (fun z hz=>(hg z hz).deriv) hs ht
  calc
    Θ (x,s) ![(v,0)]=g s := (unbundleOne_apply (Θ (x,s)) (v,0)).symm
    _=g t := hEq
    _=Θ (x,t) ![(v,0)] := unbundleOne_apply (Θ (x,t)) (v,0)

def actualProtectedSpacetimeTrace
    {X : F→E} {W : Set F} (P : ActualProtectedModelMotion X W) :
    F→F := fun z=>P.flow.eval ((z.1,0),z.2)

theorem actual_protected_spacetime_trace_smooth
    {X : F→E} {W : Set F} (P : ActualProtectedModelMotion X W) :
    ContDiff ℝ ∞ (actualProtectedSpacetimeTrace P) :=
  (actual_protected_model_motion_contDiff P).comp
    ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)

theorem actual_protected_spacetime_trace_time_jet
    {X : F→E} {W : Set F} (P : ActualProtectedModelMotion X W)
    {x : E} (hx : x∈ball 0 P.radius) {t : ℝ} (ht : t∈Ioo (-P.radius) (1+P.radius)) :
    fderiv ℝ (actualProtectedSpacetimeTrace P) (x,t) (0,1) =
      (X (actualProtectedSpacetimeTrace P (x,t)),1) := by
  let T := actualProtectedSpacetimeTrace P
  let q := T (x,t)
  let j : ℝ→F := fun s=>(x,s)
  let D : F→L[ℝ]F := fderiv ℝ T (x,t)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ E ℝ) t := hasFDerivAt_prodMk_right x t
  have hT : HasFDerivAt T D (j t) :=
    ((actual_protected_spacetime_trace_smooth P).differentiable (by simp) _).hasFDerivAt
  let v : F := P.field.atPoint q
  have hR : HasFDerivAt (T ∘ j) ((1:ℝ→L[ℝ]ℝ).smulRight v) t :=
    (P.flow.derivative (x,0) t).hasFDerivAt
  have hL : HasFDerivAt (T ∘ j) (D.comp (ContinuousLinearMap.inr ℝ E ℝ)) t :=
    hT.comp t hj
  have h := congrArg (fun Z : ℝ→L[ℝ]F=>Z 1) (hL.fderiv.symm.trans hR.fderiv)
  change D (0,1)=(1:ℝ) • v at h
  rw [one_smul] at h
  exact h.trans (P.active_velocity q (P.stays x hx t ht))

variable [FiniteDimensional ℝ E]

theorem actual_protected_native_pfaff_transport
    {X : F→E} {W : Set F} (P : ActualProtectedModelMotion X W)
    (Θ : F→AltF) (hΘ : ContDiffOn ℝ ∞ Θ W)
    (α : ℝ→E→AltE) (hHoriz : ∀ q∈W,∀ v : F,Θ q ![v]=α q.2 q.1 ![v.1])
    (hNull : ∀q∈W,Θ q ![(X q,1)]=0)
    (hdNull : ∀q∈W,∀v : F,extDeriv Θ q ![(X q,1),v]=0) :
    ∀ x∈ball (0:E) P.radius,∀ v : E,
      α 1 (actualProtectedEndpointEval P x) ![fderiv ℝ (actualProtectedEndpointEval P) x v]=
        α 0 x ![v] := by
  let T := actualProtectedSpacetimeTrace P
  let D := fderiv ℝ T
  let U : Set E := ball 0 P.radius
  let I := Ioo (-P.radius) (1+P.radius)
  let Ω := U×ˢI
  let B : F→AltF := fun q=>(Θ (T q)).compContinuousLinearMap (D q)
  let f := actualProtectedEndpointEval P
  have hO : IsOpen Ω := isOpen_ball.prod isOpen_Ioo
  have hT := actual_protected_spacetime_trace_smooth P
  have hDT : ContDiffOn ℝ ∞ D Ω := (hT.fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞)).contDiffOn
  have hM : MapsTo T Ω W := fun q hq=>P.active_inside (P.stays q.1 hq.1 q.2 hq.2)
  have hB : ContDiffOn ℝ ∞ B Ω :=
    tensor_pullback_smoothOn 1 _ _ (hΘ.comp hT.contDiffOn hM) hDT
  have hC (q : F) (hq : q∈Ω) : B q ![(0,1)]=0 := by
    have he := actual_protected_spacetime_trace_time_jet P hq.1 hq.2
    change Θ (T q) (fun i=>D q (![(0,1)] i))=0
    have hh : (fun i : Fin 1=>D q (![(0,1)] i))=![D q (0,1)] := by funext i; fin_cases i; rfl
    rw [hh]
    exact (congrArg (fun v : F=>Θ (T q) ![v]) he).trans (hNull _ (hM hq))
  have hD0 (q : F) (hq : q∈Ω) (v : F) : extDeriv B q ![(0,1),v]=0 := by
    have hwn : W∈𝓝 (T q) :=
      Filter.mem_of_superset (P.active_open.mem_nhds (P.stays q.1 hq.1 q.2 hq.2)) P.active_inside
    have hθ := (hΘ.contDiffAt hwn).differentiableAt (by simp)
    have hT₂ : ContDiffAt ℝ 2 T q := hT.contDiffAt.of_le (by
      change ((2:ℕ∞):ℕ∞ω)≤((⊤:ℕ∞):ℕ∞ω)
      exact WithTop.coe_le_coe.mpr le_top)
    have he := extDeriv_pullback hθ hT₂ (by simp)
    change extDeriv B q=(extDeriv Θ (T q)).compContinuousLinearMap (D q) at he
    rw [he]
    change extDeriv Θ (T q) (fun i=>D q (![(0,1),v] i))=0
    have hh : (fun i : Fin 2=>D q (![(0,1),v] i))=![D q (0,1),D q v] := by funext i; fin_cases i <;> rfl
    rw [hh]
    exact (congrArg (fun u : F=>extDeriv Θ (T q) ![u,D q v])
      (actual_protected_spacetime_trace_time_jet P hq.1 hq.2)).trans (hdNull _ (hM hq) _)
  have h0 : (0:ℝ)∈I := ⟨neg_lt_zero.mpr P.pos,by linarith [P.pos]⟩
  have h1 : (1:ℝ)∈I := ⟨by linarith [P.pos],by linarith [P.pos]⟩
  intro x hx v
  have hEq := local_pfaff_horizontal_same_value isOpen_ball B hB 0 hC hD0 hx h1 h0 v
  let j (t : ℝ) : E→F := fun y=>(y,t)
  let J := ContinuousLinearMap.inl ℝ E ℝ
  have hj (t : ℝ) : HasFDerivAt (j t) J x := hasFDerivAt_prodMk_left x t
  have hDSp (t : ℝ) : HasFDerivAt (T ∘ j t) ((D (x,t)).comp J) x :=
    ((hT.differentiable (by simp) (x,t)).hasFDerivAt).comp x (hj t)
  have h0Eq : T ∘ j 0=(fun y : E=>(y,(0:ℝ))) := funext (fun y=>P.flow.zero (y,0))
  have h0Der := (hDSp 0).fderiv
  rw [h0Eq,(hj 0).fderiv] at h0Der
  have hZ₀ : D (x,0) (v,0)=(v,0) := congrArg (fun L : E→L[ℝ]F=>L v) h0Der.symm
  let g : E→F := fun y=>(f y,1)
  have h1Eq : T ∘ j 1=ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact Prod.ext rfl (P.clock y hy 1 h1)
  have hF := actual_protected_endpoint_eval_smooth P
  have hg : HasFDerivAt g ((fderiv ℝ f x).prod (0:E→L[ℝ]ℝ)) x :=
    ((hF.differentiable (by simp) x).hasFDerivAt).prodMk (hasFDerivAt_const (1:ℝ) x)
  have h1Der := (hDSp 1).fderiv.symm.trans (h1Eq.fderiv_eq.trans hg.fderiv)
  have hZ₁ : D (x,1) (v,0)=(fderiv ℝ f x v,0) :=
    congrArg (fun L : E→L[ℝ]F=>L v) h1Der
  have hV₀ : T (x,0)=(x,0) := P.flow.zero (x,0)
  have hV₁ : T (x,1)=(f x,1) := Prod.ext rfl (P.clock x hx 1 h1)
  have hW₀ : (x,(0:ℝ))∈W := hV₀ ▸ hM (show (x,0)∈Ω from ⟨hx,h0⟩)
  have hW₁ : (f x,(1:ℝ))∈W := hV₁ ▸ hM (show (x,1)∈Ω from ⟨hx,h1⟩)
  have expand (t : ℝ) : B (x,t) ![(v,0)]=Θ (T (x,t)) ![D (x,t) (v,0)] := by
    change Θ (T (x,t)) (fun i=>D (x,t) (![(v,0)] i))=_
    congr 1
    funext i
    fin_cases i
    rfl
  rw [expand,expand,hV₀,hV₁,hZ₀,hZ₁,hHoriz _ hW₀,hHoriz _ hW₁] at hEq
  exact hEq

#print axioms local_pfaff_horizontal_same_value
#print axioms actual_protected_spacetime_trace_time_jet
#print axioms actual_protected_native_pfaff_transport
end CannasHarness.Smooth.Ch10ActualProtectedPfaffTransport

