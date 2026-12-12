import CannasHarness.Chapter30ActualPrincipalOpenTurnChart
import CannasHarness.Chapter30ActualMomentTubeDifferential

/-! The actual tangent columns of a genuine principal angle
chart. The horizontal projection is identity, the angular
projection is zero, and the actual angle column has the measured
book generator scale at every point, not merely at angle 0. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {G F H Z B : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace Z] [ChartedSpace F Z]
  [TopologicalSpace B] [ChartedSpace H B]
local notation "IZ" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IB IR

/-- The exact base and angle columns of a real principal chart,
in its native product model. This holds at every point in the
true angular window. -/
theorem actual_principal_open_turn_native_jet
    (φ : SmoothAction ℝ G F Z) (π : Z→B) (hπ : IsPrincipalBundle (F:=H) φ π)
    (j : ActualBookCircleMarking G) {U : Opens B} {V : Opens Z}
    (s : U→Z) (d : Diffeomorph IP IZ (U×actualBookOpenTurn) V ∞)
    (hA : ∀ q : U×actualBookOpenTurn, (d q:Z)=φ.action (j.exp (q.2:ℝ)) (s q.1))
    (hP : ∀ q : U×actualBookOpenTurn, π (d q:Z)=(q.1:B)) (p : U×actualBookOpenTurn) :
    let L : (H×ℝ)→L[ℝ] F := mfderiv IP IZ (fun q => (d q:Z)) p
    let D : F→L[ℝ] H := mfderiv IZ IB π (d p:Z)
    D.comp L=ContinuousLinearMap.fst ℝ H ℝ ∧
      L (0,1)=j.scale • (show F from φ.fundamental (1:ℝ) (d p:Z)) := by
  let X := U×actualBookOpenTurn
  let f : X→Z := fun q => (d q:Z)
  let L : (H×ℝ)→L[ℝ] F := mfderiv IP IZ f p
  let D : F→L[ℝ] H := mfderiv IZ IB π (f p)
  have hf : ContMDiff IP IZ ∞ f := contMDiff_subtype_val.comp d.contMDiff
  change D.comp L=ContinuousLinearMap.fst ℝ H ℝ ∧
    L (0,1)=j.scale • (show F from φ.fundamental (1:ℝ) (f p))
  constructor
  · let v : U→B := Subtype.val
    let P : X→U := Prod.fst
    have he : π ∘ f=v ∘ P := funext hP
    let S : (H×ℝ)→L[ℝ] H := mfderiv IP IB P p
    let Lv : H→L[ℝ] H := mfderiv IB IB v (P p)
    let A : (H×ℝ)→L[ℝ] H := mfderiv IP IB (π ∘ f) p
    let C : (H×ℝ)→L[ℝ] H := mfderiv IP IB (v ∘ P) p
    have hA : A=D.comp L := mfderiv_comp p (hπ.projection_smooth.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
    have hS : S=ContinuousLinearMap.fst ℝ H ℝ := mfderiv_fst
    have hV : Lv=ContinuousLinearMap.id ℝ H := actual_moment_open_subtype_val_mfderiv U p.1
    have hC : C=Lv.comp S := mfderiv_comp p
      ((contMDiff_subtype_val (U:=U) (I:=IB) (n:=∞)).mdifferentiableAt (by simp)) mdifferentiableAt_fst
    have hh : A=C := congrArg (fun u : X→B => (show (H×ℝ)→L[ℝ] H from mfderiv IP IB u p)) he
    rw [hA,hC,hS,hV,ContinuousLinearMap.id_comp] at hh
    exact hh
  · let a : ℝ→Z := fun t => φ.action (j.exp t) (s p.1)
    have ha : ContMDiff IR IZ ∞ a := φ.smooth.comp (j.exp_smooth.prodMk contMDiff_const)
    let e : actualBookOpenTurn→X := fun t => (p.1,t)
    let v : actualBookOpenTurn→ℝ := Subtype.val
    have he : ContMDiff IR IP ∞ e := contMDiff_const.prodMk contMDiff_id
    have hv : ContMDiff IR IR ∞ v := contMDiff_subtype_val
    have hEq : f ∘ e=a ∘ v := funext (fun t => hA (p.1,t))
    let L₁ : ℝ→L[ℝ] F := mfderiv IR IZ (f ∘ e) p.2
    let L₂ : ℝ→L[ℝ] F := mfderiv IR IZ (a ∘ v) p.2
    let T : ℝ→L[ℝ] F := mfderiv IR IZ a (p.2:ℝ)
    let E : ℝ→L[ℝ] (H×ℝ) := mfderiv IR IP e p.2
    let V' : ℝ→L[ℝ] ℝ := mfderiv IR IR v p.2
    have hE : E=ContinuousLinearMap.inr ℝ H ℝ := mfderiv_prod_right
    have hV : V'=ContinuousLinearMap.id ℝ ℝ := actual_moment_open_subtype_val_mfderiv actualBookOpenTurn p.2
    have h1 : L₁=L.comp E := mfderiv_comp p.2 (hf.mdifferentiableAt (by simp))
      (he.mdifferentiableAt (by simp))
    have h2 : L₂=T.comp V' := mfderiv_comp p.2 (ha.mdifferentiableAt (by simp))
      (hv.mdifferentiableAt (by simp))
    have hh : L₁=L₂ := congrArg (fun u : actualBookOpenTurn→Z =>
      (show ℝ→L[ℝ] F from mfderiv IR IZ u p.2)) hEq
    rw [h1,h2,hV,hE,ContinuousLinearMap.comp_id] at hh
    have hL : L (0,1)=T 1 := congrArg (fun A : ℝ→L[ℝ] F => A 1) hh
    let k : ℝ→ℝ := fun u => u+(p.2:ℝ)
    have hk : HasMFDerivAt IR IR k 0 (ContinuousLinearMap.id ℝ ℝ) := by
      have h := ((hasDerivAt_id' (0:ℝ)).add_const (p.2:ℝ)).hasFDerivAt.hasMFDerivAt
      have hId : ContinuousLinearMap.toSpanSingleton ℝ (1:ℝ)=ContinuousLinearMap.id ℝ ℝ := by
        apply ContinuousLinearMap.ext
        intro u
        simp [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
      rw [hId] at h
      exact h
    have hQ : a ∘ k=(fun u : ℝ => φ.action (j.exp u) (f p)) := by
      funext u
      change φ.action (j.exp (u+(p.2:ℝ))) (s p.1)=_
      rw [j.exp_add,φ.mul]
      exact congrArg (φ.action (j.exp u)) (hA p).symm
    let Ak : ℝ→L[ℝ] F := mfderiv IR IZ (a ∘ k) 0
    let Jt : ℝ→L[ℝ] F := mfderiv IR IZ a (k 0)
    let Kt : ℝ→L[ℝ] ℝ := mfderiv IR IR k 0
    have hRaw : Ak=Jt.comp Kt :=
      mfderiv_comp (0:ℝ) (ha.mdifferentiableAt (by simp)) hk.mdifferentiableAt
    have hKt : Kt=ContinuousLinearMap.id ℝ ℝ := hk.mfderiv
    have hJt : Jt=T := by
      have hk0 : k 0=(p.2:ℝ) := by simp [k]
      unfold Jt T
      rw [hk0]
    have hAk : Ak=T.comp (ContinuousLinearMap.id ℝ ℝ) := by rw [hRaw,hJt,hKt]
    have hT : Ak=T := by rw [hAk,ContinuousLinearMap.comp_id]
    have hR : Ak 1=j.scale • (show F from φ.fundamental (1:ℝ) (f p)) := by
      unfold Ak
      rw [hQ]
      exact actual_book_marked_circle_fundamental_scale j φ (f p)
    rw [hL,←hT]
    exact hR

#print axioms actual_principal_open_turn_native_jet
end CannasHarness.Smooth.Ch30BookCircle
