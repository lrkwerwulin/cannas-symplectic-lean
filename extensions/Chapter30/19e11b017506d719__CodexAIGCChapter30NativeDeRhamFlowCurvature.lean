import CannasHarness.CodexAIGCChapter30NativeDeRhamDifferential
import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalConnection

/-! Cartan's curvature argument via the literal time-action map:
its connection pullback is pr_M^* θ + pr_ℝ^* dt. Natural d then
gives the vanishing vertical insertion without assuming basic curvature. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

noncomputable section
open scoped ContDiff Manifold
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local instance nativeTimeProductChart : ChartedSpace (ℝ×E) (ℝ×M) :=
  inferInstanceAs (ChartedSpace (ModelProd ℝ E) (ℝ×M))

local instance nativeTimeProductManifold : IsManifold 𝓘(ℝ,ℝ×E) ∞ (ℝ×M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,E)) ℝ M

abbrev nativeDt : Form ℝ ℝ 1 := fun _ =>
  ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ)

private theorem nativeInChart_dt (p : ℝ) :
    Form.inChart nativeDt p = fun _ => ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ) := by
  funext y
  have h : (chartAt ℝ p).symm = (id : ℝ → ℝ) := by simp
  unfold Form.inChart Form.pullback
  rw [h, mfderiv_id]
  rfl

private theorem nativeDt_smooth : Form.IsSmooth nativeDt := by
  intro p
  rw [nativeInChart_dt]
  exact contDiffOn_const

private theorem nativeDt_d_zero : Form.exteriorDerivative nativeDt = 0 := by
  funext p
  let e := chartAt ℝ p
  have hy : e p ∈ e.target := e.map_source (mem_chart_source ℝ p)
  change (extDerivWithin (Form.inChart nativeDt p) e.target (e p)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) e p) = 0
  rw [nativeInChart_dt]
  simp [extDerivWithin, fderivWithin_of_mem_nhds (e.open_target.mem_nhds hy),
    ← alternatizeUncurryFinCLM_apply]
  ext
  rfl

namespace NativeCircleAction
variable (a : NativeCircleAction E M)

def timeAction (tp : ℝ × M) : M := a.act (Circle.exp tp.1) tp.2

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem timeAction_smooth : ContMDiff 𝓘(ℝ,ℝ×E) 𝓘(ℝ,E) ∞ a.timeAction := by
  rw [modelWithCornersSelf_prod]
  exact a.smooth.comp ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem timeAction_zero (p : M) : a.timeAction (0,p) = p := a.orbitCurve_zero p

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem timeAction_velocity (t : ℝ) (p : M) :
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (a.orbitCurve p) t : ℝ →L[ℝ] E) (1 : ℝ) =
      a.generator (a.timeAction (t,p)) := by
  let s : ℝ → ℝ := fun u => u+t
  have hs : HasFDerivAt s (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).add_const t
  have hs0 : s 0 = t := zero_add _
  have hcurve : a.orbitCurve p ∘ s = a.orbitCurve (a.timeAction (t,p)) := by
    funext u
    change a.act (Circle.exp (u+t)) p = a.act (Circle.exp u) (a.act (Circle.exp t) p)
    rw [Circle.exp_add, a.mul]
  have hder := mfderiv_comp_of_eq
    ((a.orbitCurve_smooth p t).mdifferentiableAt (by simp))
    (hs.differentiableAt.mdifferentiableAt) hs0
  have hsD : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) s 0 = ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact hs.fderiv
  rw [hcurve, hsD] at hder
  have h := congrArg (fun D : ℝ →L[ℝ] E => D 1) hder
  change a.generator (a.timeAction (t,p)) =
    (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (a.orbitCurve p) (s 0)) 1 at h
  rw [hs0] at h
  exact h.symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem timeAction_deriv (t : ℝ) (p : M) (r : ℝ) (v : E) :
    (mfderiv 𝓘(ℝ,ℝ×E) 𝓘(ℝ,E) a.timeAction (t,p) : ℝ×E →L[ℝ] E) (r,v) =
      r • a.generator (a.timeAction (t,p)) + a.translateD (Circle.exp t) p v := by
  have hd := (a.timeAction_smooth (t,p)).mdifferentiableAt (by simp)
  rw [modelWithCornersSelf_prod] at hd ⊢
  have h := mfderiv_prod_eq_add_apply (v := (r,v)) hd
  refine h.trans ?_
  have hv := a.timeAction_velocity t p
  let D : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (a.orbitCurve p) t
  change D r + a.translateD (Circle.exp t) p v = _
  have hr : D r = r • D 1 := by rw [← map_smul]; simp
  rw [hr, show D 1 = _ from hv]

end NativeCircleAction

private theorem nativeDt_eval (p v : ℝ) : Form.eval₁ nativeDt p v = v := rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem nativePullback_eval₁ {F B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace B] [ChartedSpace F B] (A : Form F B 1) (f : M → B) (p : M) (v : E) :
    Form.eval₁ (Form.pullback (E := E) f A) p v =
      Form.eval₁ A (f p) ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p : E →L[ℝ] F) v) := by
  change A (f p) (fun j => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f p : E →L[ℝ] F) (![v] j)) = _
  congr 1
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem nativeFst_smooth : ContMDiff 𝓘(ℝ,ℝ×E) 𝓘(ℝ,ℝ) ∞ (Prod.fst : ℝ×M → ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem nativeSnd_smooth : ContMDiff 𝓘(ℝ,ℝ×E) 𝓘(ℝ,E) ∞ (Prod.snd : ℝ×M → M) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem nativeFst_deriv (tp : ℝ×M) :
    (mfderiv 𝓘(ℝ,ℝ×E) 𝓘(ℝ,ℝ) (Prod.fst : ℝ×M → ℝ) tp : ℝ×E →L[ℝ] ℝ) = ContinuousLinearMap.fst ℝ ℝ E := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_fst

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem nativeSnd_deriv (tp : ℝ×M) :
    (mfderiv 𝓘(ℝ,ℝ×E) 𝓘(ℝ,E) (Prod.snd : ℝ×M → M) tp : ℝ×E →L[ℝ] E) = ContinuousLinearMap.snd ℝ ℝ E := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_snd

namespace NativeCircleConnection

variable {a : NativeCircleAction E M} (θ : NativeCircleConnection a)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem timeAction_pullback_connection :
    Form.pullback (E := ℝ×E) a.timeAction θ.oneForm =
      Form.pullback (E := ℝ×E) (Prod.snd : ℝ×M → M) θ.oneForm +
        Form.pullback (E := ℝ×E) (Prod.fst : ℝ×M → ℝ) nativeDt := by
  funext tp
  rcases tp with ⟨t,p⟩
  apply ContinuousAlternatingMap.ext
  intro v
  have hV : ![v 0] = v := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  rw [← hV]
  change Form.eval₁ (Form.pullback (E := ℝ×E) a.timeAction θ.oneForm) (t,p) (v 0) =
    Form.eval₁ (Form.pullback (E := ℝ×E) (Prod.snd : ℝ×M → M) θ.oneForm) (t,p) (v 0) +
      Form.eval₁ (Form.pullback (E := ℝ×E) (Prod.fst : ℝ×M → ℝ) nativeDt) (t,p) (v 0)
  rw [nativePullback_eval₁, nativePullback_eval₁, nativePullback_eval₁,
    nativeFst_deriv, nativeSnd_deriv, nativeDt_eval]
  let w : ℝ × E := v 0
  change Form.eval₁ θ.oneForm (a.timeAction (t,p))
    ((mfderiv 𝓘(ℝ,ℝ×E) 𝓘(ℝ,E) a.timeAction (t,p) : ℝ×E →L[ℝ] E) (w.1,w.2)) =
      Form.eval₁ θ.oneForm p w.2 + w.1
  rw [a.timeAction_deriv, ← θ.covector_eval, ← θ.covector_eval, map_add,
    map_smul, θ.covector_normalized]
  change w.1 • (1 : ℝ) +
    θ.covector (a.act (Circle.exp t) p) (a.translateD (Circle.exp t) p w.2) =
    θ.covector p w.2 + w.1
  rw [θ.covector_invariant, smul_eq_mul, mul_one, add_comm]

private theorem timeAction_pullback_curvature :
    Form.pullback (E := ℝ×E) a.timeAction θ.oneForm.exteriorDerivative =
      Form.pullback (E := ℝ×E) (Prod.snd : ℝ×M → M) θ.oneForm.exteriorDerivative := by
  have H := congrArg Form.exteriorDerivative θ.timeAction_pullback_connection
  rw [nativeExteriorDerivative_pullback θ.oneForm θ.smooth a.timeAction_smooth,
    nativeExteriorDerivative_add _ _
      (nativePullback_isSmooth θ.oneForm θ.smooth nativeSnd_smooth)
      (nativePullback_isSmooth nativeDt nativeDt_smooth nativeFst_smooth),
    nativeExteriorDerivative_pullback _ θ.smooth nativeSnd_smooth,
    nativeExteriorDerivative_pullback _ nativeDt_smooth nativeFst_smooth, nativeDt_d_zero] at H
  have hz : Form.pullback (E := ℝ×E) (Prod.fst : ℝ×M → ℝ) (0 : Form ℝ ℝ 2) = 0 := by
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    simp [Form.pullback]
  rwa [hz, add_zero] at H

/-- The curvature of the given normalized connection vanishes on the
actual infinitesimal action vector. -/
theorem curvature_horizontal : a.Horizontal θ.oneForm.exteriorDerivative := by
  intro p
  apply (horizontal_succ_iff _ _).mpr
  apply ContinuousAlternatingMap.ext
  intro V
  let curv :=  θ.oneForm.exteriorDerivative
  let v : E := V 0
  let TP : Fin 2 → ℝ×E := ![(1,0),(0,v)]
  have h := congrArg (fun η : Form (ℝ×E) (ℝ×M) 2 =>
    (show NativeAlt (ℝ×E) 2 from η (0,p)) TP) θ.timeAction_pullback_curvature
  let D : ℝ×E →L[ℝ] E := mfderiv 𝓘(ℝ,ℝ×E) 𝓘(ℝ,E) a.timeAction (0,p)
  have h1 : D (1,0) = a.generator p := by
    change (mfderiv 𝓘(ℝ,ℝ×E) 𝓘(ℝ,E) a.timeAction (0,p) : ℝ×E →L[ℝ] E) (1,0) = _
    rw [a.timeAction_deriv, a.timeAction_zero, _root_.map_zero, one_smul, add_zero]
  have h2 : D (0,v) = v := by
    change (mfderiv 𝓘(ℝ,ℝ×E) 𝓘(ℝ,E) a.timeAction (0,p) : ℝ×E →L[ℝ] E) (0,v) = _
    have ha : a.act 1 = (id : M → M) := funext a.unit
    rw [a.timeAction_deriv, Circle.exp_zero, zero_smul, zero_add, NativeCircleAction.translateD, ha,
      mfderiv_id]
    rfl
  let A (q : M) : NativeAlt E 2 := curv q
  have h' : A (a.timeAction (0,p)) ![D (1,0),D (0,v)] = A p ![(0:E),v] := by
    change A (a.timeAction (0,p)) (fun i => D (TP i)) =
      A p (fun i => (mfderiv 𝓘(ℝ,ℝ×E) 𝓘(ℝ,E) (Prod.snd : ℝ×M → M) (0,p) :
        ℝ×E →L[ℝ] E) (TP i)) at h
    rw [nativeSnd_deriv] at h
    have hL : (fun i => D (TP i)) = ![D (1,0),D (0,v)] := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl
    have hR : (fun i => ContinuousLinearMap.snd ℝ ℝ E (TP i)) = ![(0:E),v] := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl
    exact (congrArg (A (a.timeAction (0,p))) hL).symm.trans
      (h.trans (congrArg (A p) hR))
  rw [a.timeAction_zero,h1,h2] at h'
  have hz : A p ![(0:E),v] = 0 := (A p).map_coord_zero (0 : Fin 2) rfl
  change (A p).curryLeft (a.generator p) V = 0
  rw [curryLeft_apply_apply]
  have hv : Matrix.vecCons (a.generator p) V = ![a.generator p,v] := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  rw [hv, h', hz]

theorem curvature_invariant : a.Invariant θ.oneForm.exteriorDerivative := by
  intro g
  rw [← nativeExteriorDerivative_pullback θ.oneForm θ.smooth (a.translate_smooth g), θ.invariant g]

theorem curvature_smooth : θ.oneForm.exteriorDerivative.IsSmooth :=
  nativeExteriorDerivative_isSmooth θ.oneForm θ.smooth

end NativeCircleConnection

end CannasHarness.Smooth.Ch30CartanPrincipal
