import CannasHarness.CodexAIGCChapter29NativeHirzebruchResidualDescent

/-! The true Hamiltonian identity on the original global
Hirzebruch quotient, tested on both independent derivatives of
the residual flow through an actual smooth upstairs pivot lift. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch24FiniteSlice

namespace CannasHarness.Delzant.Ch29Hirzebruch

local notation "V" => HirzPivotParams
local notation "J" => (ℝ × V)
local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)
local notation "Iₜ" => 𝓘(ℝ,HirzLieModel)
local notation "Iₐ" => 𝓘(ℝ,HirzAmbient)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iⱼ" => 𝓘(ℝ,J)

section ProductDerivative

variable {H E M : Type*} [TopologicalSpace H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private theorem hirzParam_time_deriv (F : J → M) (u : V)
    (hF : MDifferentiableAt Iⱼ I F (0,u)) :
    mfderiv Iⱼ I F (0,u) ((1,0):J) =
      mfderiv Iᵣ I (fun t : ℝ ↦ F (t,u)) 0 (1:ℝ) := by
  let L : ℝ →L[ℝ] J := (ContinuousLinearMap.id ℝ ℝ).prod 0
  let e : ℝ → J := fun t ↦ (t,u)
  have hE : HasFDerivAt e L (0:ℝ) :=
    (hasFDerivAt_id (0:ℝ)).prodMk (hasFDerivAt_const u (0:ℝ))
  have h := mfderiv_comp (0:ℝ) hF hE.differentiableAt.mdifferentiableAt
  have hD : mfderiv Iᵣ Iⱼ e 0 = L := hE.hasMFDerivAt.mfderiv
  rw [hD] at h
  exact (congrArg (fun C : ℝ →L[ℝ] E ↦ C 1) h).symm

private theorem hirzParam_space_deriv (F : J → M) (u v : V)
    (hF : MDifferentiableAt Iⱼ I F (0,u)) :
    mfderiv Iⱼ I F (0,u) ((0,v):J) =
      mfderiv Iₚ I (fun x : V ↦ F (0,x)) u v := by
  let L : V →L[ℝ] J := (0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V)
  let e : V → J := fun x ↦ (0,x)
  have hE : HasFDerivAt e L u := (hasFDerivAt_const (0:ℝ) u).prodMk (hasFDerivAt_id u)
  have h := mfderiv_comp u hF hE.differentiableAt.mdifferentiableAt
  have hD : mfderiv Iₚ Iⱼ e u = L := hE.hasMFDerivAt.mfderiv
  rw [hD] at h
  exact (congrArg (fun C : V →L[ℝ] E ↦ C v) h).symm

end ProductDerivative

theorem hirzResidual_fundamental_angle (n : ℕ) (a b : ℝ) (q : HirzQuotient n) :
    mfderiv Iᵣ Iₚ (fun t ↦ hirzResidualAction n (hirzTorusCurve a b t) q) 0 (1:ℝ) =
      (hirzResidualNativeAction n).fundamental (hirzTorusAngleEquiv (a,b)) q := by
  let F : HirzTorus → HirzQuotient n := fun g ↦ hirzResidualAction n g q
  have hF : ContMDiff Iₜ Iₚ ∞ F := (hirzResidualAction_contMDiff n).comp
    (contMDiff_id.prodMk contMDiff_const)
  have h := mfderiv_comp (0:ℝ) ((hF.mdifferentiable (by simp)) (hirzTorusCurve a b 0))
    (((hirzTorusCurve_contMDiff a b).mdifferentiable (by simp)) (0:ℝ))
  have he := congrArg (fun D : ℝ →L[ℝ] V ↦ D 1) h
  change _ = (mfderiv Iₜ Iₚ F (hirzTorusCurve a b 0))
    (mfderiv Iᵣ Iₜ (hirzTorusCurve a b) 0 (1:ℝ)) at he
  rw [hirzTorusCurve_angle,hirzTorusCurve_zero] at he
  exact he

private def hirzResidualJointLift (n : ℕ) (a b : ℝ) (i j : Fin 2) (x : J) :
    HirzLevel n :=
  hirzResidualLevel n (hirzTorusCurve a b x.1) (hirzPivotLevel n i j x.2)

private theorem hirzResidualJointLift_contMDiff (n : ℕ) (a b : ℝ) (i j : Fin 2) :
    ContMDiff Iⱼ Iₐ ∞ (fun x ↦ (hirzResidualJointLift n a b i j x).val) := by
  have h₁ := (hirzTorusCurve_contMDiff a b).comp
    (contDiff_fst.contMDiff : ContMDiff Iⱼ Iᵣ ∞ (Prod.fst : J → ℝ))
  have h₂ := (hirzPivotLevel_contMDiff n i j).comp
    (contDiff_snd.contMDiff : ContMDiff Iⱼ Iₚ ∞ (Prod.snd : J → V))
  exact hirzResidualScale_contMDiff.comp (h₁.prodMk h₂)

/-- The actual quotient symplectic evaluation is computed by
the genuine two ambient derivatives of a residual-flow lift. -/
theorem hirzResidualHamilton_pairing_pivot (n : ℕ) (a b : ℝ) (i j : Fin 2)
    (u v : V) :
    Form.eval₂ (hirzIntrinsicReducedForm n) (hirzPivotClass n i j u)
      ((hirzResidualNativeAction n).fundamental (hirzTorusAngleEquiv (a,b)) (hirzPivotClass n i j u))
      (mfderiv Iₚ Iₚ (hirzPivotClass n i j) u v) =
    hirzStandardPairing (hirzResidualInfinitesimal a b (hirzPivotLevel n i j u).val)
      (mfderiv Iₚ Iₐ (fun p ↦ (hirzPivotLevel n i j p).val) u v) := by
  let f := hirzResidualJointLift n a b i j
  let F : J → HirzAmbient := fun x ↦ (f x).val
  let Q : J → HirzQuotient n := hirzClass n ∘ f
  let s := hirzPivotClass n i j
  let S : V → HirzAmbient := fun p ↦ (hirzPivotLevel n i j p).val
  have hF : ContMDiff Iⱼ Iₐ ∞ F := hirzResidualJointLift_contMDiff n a b i j
  have hQ : ContMDiff Iⱼ Iₚ ∞ Q := hirzClass_contMDiff_of_ambient n f hF
  have hFt : (fun x : V ↦ F (0,x)) = S := by
    funext x
    change hirzResidualScale (hirzTorusCurve a b 0) (S x) = S x
    rw [hirzTorusCurve_zero,hirzResidualScale_one]
  have hQt : (fun x : V ↦ Q (0,x)) = s := by
    funext x
    change hirzResidualAction n (hirzTorusCurve a b 0) (s x) = s x
    rw [hirzTorusCurve_zero,hirzResidualAction_one]
  have h₁ : mfderiv Iⱼ Iₐ F (0,u) ((1,0):J) =
      hirzResidualInfinitesimal a b (S u) := by
    rw [hirzParam_time_deriv F u ((hF.mdifferentiable (by simp)) (0,u)),mfderiv_eq_fderiv]
    exact (hirzResidualOrbit_hasDerivAt a b (S u)).deriv
  have h₂ : mfderiv Iⱼ Iₐ F (0,u) ((0,v):J) = mfderiv Iₚ Iₐ S u v := by
    rw [hirzParam_space_deriv F u v ((hF.mdifferentiable (by simp)) (0,u)),hFt]
    rfl
  have h₃ : mfderiv Iⱼ Iₚ Q (0,u) ((1,0):J) =
      (hirzResidualNativeAction n).fundamental (hirzTorusAngleEquiv (a,b)) (s u) := by
    rw [hirzParam_time_deriv Q u ((hQ.mdifferentiable (by simp)) (0,u))]
    exact hirzResidual_fundamental_angle n a b (s u)
  have h₄ : mfderiv Iⱼ Iₚ Q (0,u) ((0,v):J) = mfderiv Iₚ Iₚ s u v := by
    rw [hirzParam_space_deriv Q u v ((hQ.mdifferentiable (by simp)) (0,u)),hQt]
    rfl
  have h := congrArg (fun z : Form J J 2 ↦ Form.eval₂ z (0,u) (1,0) (0,v))
    (hirzIntrinsic_pullback_levelFamily n f hF)
  change Form.eval₂ (Form.pullback (E := J) Q (hirzIntrinsicReducedForm n)) (0,u) (1,0) (0,v) =
    Form.eval₂ (Form.pullback (E := J) F hirzAmbientSymplectic.form) (0,u) (1,0) (0,v) at h
  rw [nativeForm_pullback_eval₂,nativeForm_pullback_eval₂,h₁,h₂,h₃,h₄] at h
  have hq : Q (0,u) = s u := congrFun hQt u
  have hF₀ : F (0,u) = S u := congrFun hFt u
  rw [hq,hF₀] at h
  exact h.trans (hirzAmbientForm_eval _ _ _)

end CannasHarness.Delzant.Ch29Hirzebruch
