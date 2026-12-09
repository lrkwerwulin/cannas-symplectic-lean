import CannasHarness.CodexAIGCUnnumbered26ComomentStatement
import CannasHarness.CodexAIGCChapter25RightTranslationChart

/-! §26.1 PDF172:b014–017: an actual equivariant moment map yields
the actual Poisson-compatible comoment lift, with the printed sign. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26Comoment

open Ch25Curvature
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,D →L[ℝ] ℝ)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem orbitSmooth (ψ : SmoothAction D G E M) (p : M) :
    ContMDiff ID IE ∞ (fun g : G => ψ.action g p) :=
  ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
private theorem adjointCLM_one_eval (Y : D) :
    adjointCLM (D := D) (1 : G) Y = Y := by
  have hf : (fun z : G => 1 * z * (1 : G)⁻¹) = id := by funext z; simp
  unfold adjointCLM
  rw [hf,mfderiv_id]
  rfl

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
private theorem equivariant_pair_constant
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}
    (hμ : IsMomentMap ψ w μ) (g : G) (p : M) (Y : D) :
    μ (ψ.action g p) (adjointCLM (D := D) g Y) = μ p Y := by
  have h := hμ.equivariant g⁻¹ (ψ.action g p) Y
  rw [← ψ.mul,inv_mul_cancel,ψ.one,inv_inv] at h
  exact h.symm

omit [FiniteDimensional ℝ D] in
/-- Differentiating actual group-level equivariance gives the Poisson
compatibility with the bracket of left-invariant fields at the identity. -/
theorem momentComponents_preserve_poisson
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}
    (hμ : IsMomentMap ψ w μ) (X Y : D) :
    momentComponents μ (lieBracketAtUnit (G := G) X Y) =
      poissonBracket w (momentComponents μ X) (momentComponents μ Y) := by
  funext p
  let γ := unitVelocityCurve (G := G) X
  let o : G → M := fun g => ψ.action g p
  let a : ℝ → D →L[ℝ] ℝ := μ ∘ o ∘ γ
  let b : ℝ → D := fun t => adjointCLM (D := D) (γ t) Y
  let dμ : E →L[ℝ] D →L[ℝ] ℝ := mfderiv IE IV μ p
  let u : E := ψ.fundamental X p
  let v : E := ψ.fundamental Y p
  have hγ0 : γ 0 = 1 := unitVelocityCurve_zero X
  have ho0 : o (γ 0) = p := by rw [hγ0]; exact ψ.one p
  have hγ : MDifferentiableAt IR ID γ 0 :=
    (unitVelocityCurve_smoothAt X).mdifferentiableAt (by simp)
  have ho : MDifferentiableAt ID IE o (γ 0) := (orbitSmooth ψ p).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt IE IV μ ((o ∘ γ) 0) := hμ.smooth.mdifferentiableAt (by simp)
  have haDiff : DifferentiableAt ℝ a 0 := (hm.comp 0 (ho.comp 0 hγ)).differentiableAt
  have haDeriv : HasDerivAt a (dμ u) 0 := by
    have hmChain := mfderiv_comp 0 hm (ho.comp 0 hγ)
    rw [mfderiv_eq_fderiv,mfderiv_comp 0 ho hγ] at hmChain
    let k : ℝ →L[ℝ] D := mfderiv IR ID γ 0
    let l : D →L[ℝ] E := mfderiv ID IE o (γ 0)
    let m : E →L[ℝ] D →L[ℝ] ℝ := mfderiv IE IV μ (o (γ 0))
    change fderiv ℝ a 0 = m.comp (l.comp k) at hmChain
    have hl : l (k 1) = u := by
      have hk : k 1 = X := unitVelocityCurve_derivative X
      let L : G → D →L[ℝ] E := fun q => mfderiv ID IE o q
      have hl : l = L 1 := congrArg L hγ0
      rw [hk,hl]
      rfl
    have hmeq : m = dμ := congrArg (fun q => (show E →L[ℝ] D →L[ℝ] ℝ from mfderiv IE IV μ q)) ho0
    have hv := DFunLike.congr_fun hmChain (1 : ℝ)
    change fderiv ℝ a 0 1 = m (l (k 1)) at hv
    rw [hmeq,hl] at hv
    rw [← hv]
    exact haDiff.hasDerivAt
  have hb : HasDerivAt b (lieBracketAtUnit (G := G) X Y) 0 := by
    rw [← connectionAdjointDifferential_eq_lieBracketAtUnit (G := G)]
    exact connectionAdjoint_curve_eval_hasDerivAt X Y
  have ha0 : a 0 = μ p := congrArg μ ho0
  have hb0 : b 0 = Y := by
    change adjointCLM (D := D) (γ 0) Y = Y
    rw [hγ0]
    exact adjointCLM_one_eval (G := G) Y
  have hprod := (haDeriv.hasFDerivAt.clm_apply hb.hasFDerivAt).hasDerivAt
  have hprod' : HasDerivAt (fun t => a t (b t))
      (a 0 (lieBracketAtUnit (G := G) X Y) + (dμ u) (b 0)) 0 := by
    simpa only [add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using hprod
  have hconstant : (fun t => a t (b t)) = fun _ => μ p Y := by
    funext t
    exact equivariant_pair_constant hμ (γ t) p Y
  rw [hconstant,ha0,hb0] at hprod'
  have hzero := hprod'.unique (hasDerivAt_const 0 (μ p Y))
  have hdEval : (dμ u) Y = w.form.eval₂ p v u := by
    let ev : (D →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ Y
    have hd := mfderiv_comp p ev.differentiableAt.mdifferentiableAt
      (hμ.smooth.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,ev.fderiv] at hd
    have hval := DFunLike.congr_fun hd u
    change (mfderiv IE IR (fun q : M => μ q Y) p : E →L[ℝ] ℝ) u = (dμ u) Y at hval
    exact hval.symm.trans (hμ.hamiltonian Y p u)
  have hXY : poissonBracket w (momentComponents μ X) (momentComponents μ Y) p = w.form.eval₂ p u v := by
    unfold poissonBracket
    rw [(momentComponents_lifts hμ X).2,(momentComponents_lifts hμ Y).2]
  rw [hXY]
  change μ p (lieBracketAtUnit (G := G) X Y) = w.form.eval₂ p u v
  have hs : w.form.eval₂ p v u = -w.form.eval₂ p u v := by
    let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
    have h := W.toAlternatingMap.map_swap (v := ![u,v]) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have he : ![u,v] ∘ (Equiv.swap (0 : Fin 2) 1) = ![v,u] := by
      ext i; fin_cases i <;> simp
    rw [he] at h
    exact h
  rw [hdEval,hs] at hzero
  linarith

omit [FiniteDimensional ℝ D] in
/-- The smooth and linear components of a genuine equivariant moment
map satisfy all the original native comoment conditions. -/
theorem momentComponents_isComoment
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}
    (hμ : IsMomentMap ψ w μ) : IsComomentLift ψ w (momentComponents μ) :=
  ⟨fun X => (momentComponents_lifts hμ X).1,
    fun X => (momentComponents_lifts hμ X).2, momentComponents_preserve_poisson hμ⟩

#print axioms momentComponents_preserve_poisson
#print axioms momentComponents_isComoment
end CannasHarness.Smooth.Ch26Comoment
