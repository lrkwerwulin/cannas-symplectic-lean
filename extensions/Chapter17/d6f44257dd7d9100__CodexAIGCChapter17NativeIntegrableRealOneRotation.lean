import CannasHarness.CodexAIGCChapter17NativeKahlerHarmonicOne

/-! The full rotated exterior derivative identity for a smooth real
one-form; no closedness hypothesis. Integrability is the project's actual
local complex charts, on an unchanged arbitrary real model. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped BigOperators ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch17NativeIntegrableRotation
open Ch17KahlerSurfaceAlgebra Ch17HodgeCovector

section Local
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem realOneExtDeriv_pair
    (a : V → AlternatingFiber V 1) (x u v : V) :
    extDeriv a x ![u,v] =
      (fderiv ℝ a x u) ![v] - (fderiv ℝ a x v) ![u] := by
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  have hzero : (0 : Fin 2).removeNth ![u,v] = (![v] : Fin 1 → V) := by
    funext i
    fin_cases i
    rfl
  have hone : (1 : Fin 2).removeNth ![u,v] = (![u] : Fin 1 → V) := by
    funext i
    fin_cases i
    rfl
  simp only [hzero,hone,Fin.val_zero,Fin.val_one,pow_zero,pow_one,Matrix.cons_val_zero,
    Matrix.cons_val_one,one_smul,neg_one_smul,← sub_eq_add_neg]

/-- Constant-J real computation before any closedness specialization.
The sign is negative for pullback by J, not for the convention dᶜ. -/
theorem constant_d_pullOne_difference
    (J₀ : V →L[ℝ] V) (hJ₀ : ∀ u, J₀ (J₀ u) = -u)
    (a : V → AlternatingFiber V 1) (x : V) (ha : DifferentiableAt ℝ a x)
    (u v : V) :
    extDeriv (fun z => (a z).compContinuousLinearMap J₀) x ![J₀ u,J₀ v] -
      extDeriv (fun z => (a z).compContinuousLinearMap J₀) x ![u,v] =
    -(extDeriv a x ![J₀ u,v] + extDeriv a x ![u,J₀ v]) := by
  let T : AlternatingFiber V 1 →L[ℝ] AlternatingFiber V 1 :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM J₀
  have hD : fderiv ℝ (fun z => (a z).compContinuousLinearMap J₀) x =
      T.comp (fderiv ℝ a x) :=
    (T.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  have happly (s t : V) : (T (fderiv ℝ a x s)) ![t] =
      (fderiv ℝ a x s) ![J₀ t] := by
    apply congrArg (fderiv ℝ a x s)
    funext i
    fin_cases i
    rfl
  have hneg (W : AlternatingFiber V 1) (s : V) : W ![-s] = - W ![s] := by
    let L : (V →L[ℝ] ℝ) ≃ₗᵢ[ℝ] AlternatingFiber V 1 :=
      ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)
    obtain ⟨w,rfl⟩ := L.surjective W
    exact map_neg w s
  simp only [realOneExtDeriv_pair,hD,ContinuousLinearMap.comp_apply,happly,hJ₀,hneg]
  ring
end Local

section Manifold
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- On any genuine real atlas carrying the native integrable structure,
the actual one-form derivative satisfies (P−1)d(J*A)=−S(dA). Here P
applies J in both arguments and S sums J applied in one argument. -/
theorem integrable_d_pullOne_difference (J : AlmostComplexStructure E M)
    (hJ : J.IsIntegrable) (A : Form E M 1) (hA : A.IsSmooth)
    (p : M) (u v : E) :
    (pullOneManifold J A).exteriorDerivative p ![J.endomorphism p u,J.endomorphism p v] -
      (pullOneManifold J A).exteriorDerivative p ![u,v] =
    -(A.exteriorDerivative p ![J.endomorphism p u,v] +
      A.exteriorDerivative p ![u,J.endomorphism p v]) := by
  obtain ⟨n,e,hp,hF,hI,hJf⟩ := hJ p
  let C := EuclideanSpace ℂ (Fin n)
  let B := pullOneManifold J A
  have hBA : B.IsSmooth := pullOneManifold_isSmooth J A hA
  let I₀ : C →L[ℝ] C := Ch15Wirtinger.mulI
  have i_apply (z : C) : I₀ z = Complex.I • z := rfl
  have i_square (z : C) : I₀ (I₀ z) = -z := by
    simp [i_apply,smul_smul,Complex.I_mul_I]
  have hdi : e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,C) :=
    ⟨hF.mdifferentiableOn (by simp),hI.mdifferentiableOn (by simp)⟩
  let F (q : M) : E →L[ℝ] C := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,C) e q
  let D (y : C) : C →L[ℝ] E := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,E) e.symm y
  have hleft (q : M) (hq : q ∈ e.source) (a : E) : D (e q) (F q a) = a :=
    DFunLike.congr_fun (hdi.symm_comp_deriv hq) a
  have hright (y : C) (hy : y ∈ e.target) (a : C) : F (e.symm y) (D y a) = a :=
    DFunLike.congr_fun (hdi.comp_symm_deriv hy) a
  have hForw (q : M) (hq : q ∈ e.source) (a : E) :
      F q (J.endomorphism q a) = I₀ (F q a) := hJf q hq a
  have hBack (y : C) (hy : y ∈ e.target) (a : C) :
      D y (I₀ a) = J.endomorphism (e.symm y) (D y a) := by
    have hq : e.symm y ∈ e.source := e.map_target hy
    have h := hleft (e.symm y) hq (J.endomorphism (e.symm y) (D y a))
    rw [e.right_inv hy,hForw _ hq,hright y hy] at h
    exact h
  let y := e p
  have hy : y ∈ e.target := e.map_source hp
  have hEv : kahlerChartForm e B =ᶠ[𝓝 y] (fun z =>
      (kahlerChartForm e A z).compContinuousLinearMap I₀) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    apply ContinuousAlternatingMap.ext
    intro a
    change A (e.symm z) (fun i => J.endomorphism (e.symm z) (D z (a i))) =
      A (e.symm z) (fun i => D z (I₀ (a i)))
    simp only [hBack z hz]
  obtain ⟨ha,hdA⟩ := kahlerChart_extDeriv e hI A hA y hy
  have h := constant_d_pullOne_difference I₀ i_square _ y ha (F p u) (F p v)
  rw [← hEv.extDeriv_eq,(kahlerChart_extDeriv e hI B hBA y hy).2,hdA] at h
  have hEval (W : Form E M 2) (s t : E) :
      kahlerChartForm e W y ![F p s,F p t] = W p ![s,t] := by
    have hq : e.symm y = p := e.left_inv hp
    change W (e.symm y) (fun i => D y (![F p s,F p t] i)) = W p ![s,t]
    rw [hq]
    congr 1
    funext i
    fin_cases i <;> exact hleft p hp _
  rw [← hForw p hp u,← hForw p hp v,hEval,hEval,hEval,hEval] at h
  exact h

end Manifold
end CannasHarness.Smooth.Ch17NativeIntegrableRotation
