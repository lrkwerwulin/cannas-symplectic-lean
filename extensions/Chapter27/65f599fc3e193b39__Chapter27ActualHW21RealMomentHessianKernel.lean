import CannasHarness.Chapter27ActualHW21RealTangentGenerator
import CannasHarness.Chapter27ActualLocalPullbackSmooth
import CannasHarness.Chapter27NativeCriticalHessianContraction

/-! The real-direction Hessian of the genuine moment component on the
actual manifold. Its kernel at a critical point is the tangent of the
actual connected fixed-locus component for the full closed one-parameter
subgroup. This file makes no signed spectral parity claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousLinearMap
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HW21RealHessian
open Ch27HW21ArbitraryFixed Ch27HW21OriginalFixed Ch27ActualPullback Ch27MorseHessian
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => K → Circle
local notation "V" => K → ℝ
local notation "B" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "OP" => E →L[ℝ] E
local notation "CPD" => PartialDiffeomorph IM IM M E ∞
local instance hw21HessianTorusAtlas : ChartedSpace B T := standardCircleProductChartedSpace K

theorem hw21RealMomentChart_field (ψ : SmoothAction B T E M) (x : V) (p : M)
    (hp : p ∈ hw21SubgroupFix ψ (hw21RealClosureGroup x)) (C : CPD)
    (hc : ∀ q ∈ C.source, ∀ g : hw21RealClosureGroup x,
      C (ψ.action g q) = hw21SubgroupDerivativeHom ψ (hw21RealClosureGroup x) p hp g (C q))
    (q : M) (hq : q ∈ C.source) :
    (mfderiv IM IM C q : OP) (ψ.fundamental (actualStockPeriodExponentialJet x) q) =
      hw21RealTangentGenerator ψ x p (C q) := by
  let O : ℝ → M := fun t => ψ.action (hw21RealLine x t) q
  have ho : O 0 = q := by simp only [O,hw21RealLine_zero,ψ.one]
  have hC : HasMFDerivAt IM IM C (O 0) (mfderiv IM IM C q) := by
    rw [ho]
    exact (((C.contMDiffOn_toFun q hq).contMDiffAt (C.open_source.mem_nhds hq)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h := (hC.comp (0:ℝ) (hw21RealOrbit_unitJet ψ x q)).hasFDerivAt.hasDerivAt
  have he : (C ∘ O) = fun t => hw21RealTangentAction ψ x p t (C q) :=
    funext (fun t => hc q hq ⟨hw21RealLine x t,hw21RealLine_mem_closure x t⟩)
  change HasDerivAt (C ∘ O)
    (((mfderiv IM IM C q : OP).comp
      (toSpanSingleton ℝ (ψ.fundamental (actualStockPeriodExponentialJet x) q))) 1) 0 at h
  rw [he] at h
  have hh := h.deriv.symm.trans (hw21RealTangentGenerator_evalJet ψ x p hp (C q)).deriv
  change (mfderiv IM IM C q : OP) ((1:ℝ) • ψ.fundamental (actualStockPeriodExponentialJet x) q) =
    hw21RealTangentGenerator ψ x p (C q) at hh
  simpa only [one_smul] using hh

variable [FiniteDimensional ℝ E]

theorem hw21RealMomentChart_differential (ψ : SmoothAction B T E M) (x : V) (p : M)
    (hp : p ∈ hw21SubgroupFix ψ (hw21RealClosureGroup x)) (C : CPD)
    (hc : ∀ q ∈ C.source, ∀ g : hw21RealClosureGroup x,
      C (ψ.action g q) = hw21SubgroupDerivativeHom ψ (hw21RealClosureGroup x) p hp g (C q))
    (w : SymplecticForm E M) (μ : M → B →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (y : E) (hy : y ∈ C.target) (u : E) :
    fderiv ℝ (fun z : E => μ (C.symm z) (actualStockPeriodExponentialJet x)) y u =
      (Form.pullback (E := E) C.symm w.form y) ![hw21RealTangentGenerator ψ x p y,u] := by
  let q := C.symm y
  let X := actualStockPeriodExponentialJet x
  let Y := hw21RealTangentGenerator ψ x p
  let L : OP := mfderiv IM IM C.symm y
  let d : E →L[ℝ] ℝ := mfderiv IM IR (fun q' : M => μ q' X) q
  have hq : q ∈ C.source := C.map_target hy
  have hMd : C.toOpenPartialHomeomorph.MDifferentiable IM IM :=
    ⟨C.contMDiffOn_toFun.mdifferentiableOn (by simp),C.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  have hd := hw21RealMomentChart_field ψ x p hp C hc q hq
  have hqy : C q = y := C.right_inv hy
  rw [hqy] at hd
  have hh := congrArg (fun F : OP => F (ψ.fundamental X q)) (hMd.symm_comp_deriv hq)
  change (mfderiv IM IM C.symm (C q) : OP)
    ((mfderiv IM IM C q : OP) (ψ.fundamental X q)) = ψ.fundamental X q at hh
  rw [hqy,hd] at hh
  have hS : ContMDiff IM IR ∞ (fun q' : M => μ q' X) := hμ.smooth.clm_apply contMDiff_const
  have hInv : HasMFDerivAt IM IM C.symm y L :=
    (((C.contMDiffOn_invFun y hy).contMDiffAt (C.open_target.mem_nhds hy)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hD : HasMFDerivAt IM IR (fun q' : M => μ q' X) q d :=
    (hS.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt
  have hcomp := (hD.comp y hInv).hasFDerivAt.fderiv
  have hstep : fderiv ℝ (fun z : E => μ (C.symm z) X) y u = d (L u) :=
    congrArg (fun F : E →L[ℝ] ℝ => F u) hcomp
  have hHam : d (L u) = Form.eval₂ w.form q (ψ.fundamental X q) (L u) :=
    hμ.hamiltonian X q (L u)
  rw [hstep,hHam]
  change w.form q ![ψ.fundamental X q,L u] =
    w.form q (fun j => L (![Y y,u] j))
  have hh' : L (Y y) = ψ.fundamental X q := hh
  rw [←hh']
  apply congrArg (w.form q)
  funext j
  fin_cases j <;> rfl

variable [T2Space M]

/-- The genuine Hessian in the actual chart whose center derivative is
the identity. Its kernel is the actual fixed tangent subspace for the
whole closed torus generated by the real direction. -/
theorem hw21RealMomentHessianKernel (ψ : SmoothAction B T E M)
    (w : SymplecticForm E M) (μ : M → B →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (x : V) (p : M)
    (hCrit : (mfderiv IM IR (fun q : M => μ q (actualStockPeriodExponentialJet x)) p : E →L[ℝ] ℝ) = 0) :
    ∃ C : CPD, p ∈ C.source ∧ C p = 0 ∧ C.symm 0 = p ∧
      (mfderiv IM IM C p : OP) = ContinuousLinearMap.id ℝ E ∧
      let f := fun y : E => μ (C.symm y) (actualStockPeriodExponentialJet x)
      (∀ u v : E, fderiv ℝ (fderiv ℝ f) 0 u v =
        Form.eval₂ w.form p (hw21RealTangentGenerator ψ x p u) v) ∧
      (fderiv ℝ (fderiv ℝ f) 0).ker = hw21SubgroupFixedTangent ψ (hw21RealClosureGroup x) p := by
  let G := hw21RealClosureGroup x
  have hp : p ∈ hw21SubgroupFix ψ G := (hw21RealMomentCritical_actual ψ w μ hμ x p).mp hCrit
  have hG : IsCompact (G : Set T) := (hw21RealLineGroup x).isClosed_topologicalClosure.isCompact
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨C,hCp,hC0,hJet,hA⟩ := hw21ActualCompactSubgroupBochnerChart ψ G hG p hp
  have h0 : (0:E) ∈ C.target := hC0 ▸ C.map_source hCp
  have hIn : C.symm 0 = p := hC0 ▸ C.left_inv hCp
  have hMd : C.toOpenPartialHomeomorph.MDifferentiable IM IM :=
    ⟨C.contMDiffOn_toFun.mdifferentiableOn (by simp),C.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  let Dmap : E → OP := fun y => mfderiv IM IM C.symm y
  let D : OP := Dmap (C p)
  let D₀ : OP := Dmap 0
  let L : OP := mfderiv IM IM C p
  have hDL : D.comp L = ContinuousLinearMap.id ℝ E := hMd.symm_comp_deriv hCp
  have heD : D = D₀ := congrArg Dmap hC0
  have heL : L = ContinuousLinearMap.id ℝ E := hJet.mfderiv
  have hId : D₀ = ContinuousLinearMap.id ℝ E := by
    rwa [heD,heL,ContinuousLinearMap.comp_id] at hDL
  let W : E → (E [⋀^Fin 2]→L[ℝ] ℝ) := fun y => Form.pullback (E := E) C.symm w.form y
  let X := actualStockPeriodExponentialJet x
  let f : E → ℝ := fun y => μ (C.symm y) X
  let Y := hw21RealTangentGenerator ψ x p
  have hW : DifferentiableAt ℝ W 0 :=
    (actual_local_pullback_contDiffAt w.form w.isSymplectic.1 C.symm C.open_target
      C.contMDiffOn_invFun 0 h0).differentiableAt (by simp)
  have hf : ∀ᶠ y in 𝓝 (0:E),∀ u : E, fderiv ℝ f y u = W y ![Y y,u] := by
    filter_upwards [C.open_target.mem_nhds h0] with y hy
    intro u
    exact hw21RealMomentChart_differential ψ x p hp C
      (fun q hq g => (hA q hq g).2) w μ hμ y hy u
  have hess (u v : E) :
      fderiv ℝ (fderiv ℝ f) 0 u v = Form.eval₂ w.form p (Y u) v := by
    have h := actual_critical_hessian_value f W (fun y : E => Y y) 0 hW Y.differentiableAt
      Y.map_zero hf u v
    change _ = w.form p ![Y u,v]
    rw [h,Y.hasFDerivAt.fderiv]
    let A : M → (E [⋀^Fin 2]→L[ℝ] ℝ) := fun q => w.form q
    change A (C.symm 0) (fun i => D₀ (![Y u,v] i)) = A p ![Y u,v]
    rw [hIn,hId]
    rfl
  refine ⟨C,hCp,hC0,hIn,hJet.mfderiv,hess,?_⟩
  rw [←hw21RealTangentGenerator_kernel ψ x p hp]
  ext u
  change (fderiv ℝ (fderiv ℝ f) 0) u = 0 ↔ Y u = 0
  constructor
  · intro hu
    apply w.isSymplectic.2.2 p (Y u)
    intro v
    exact (hess u v).symm.trans (congrArg (fun L : E →L[ℝ] ℝ => L v) hu)
  · intro hu
    apply ContinuousLinearMap.ext
    intro v
    rw [hess,hu]
    exact (w.form p).map_coord_zero (0 : Fin 2) rfl

variable [CompleteSpace E] in
/-- Literal tangent of the actual inherited connected critical
component, as the image of its actual smooth inclusion. -/
theorem hw21RealMomentHessian_is_original_component_tangent
    (ψ : SmoothAction B T E M) (w : SymplecticForm E M) (μ : M → B →L[ℝ] ℝ)
    (hμ : IsMomentMap ψ w μ) (x : V) (p : M)
    (hCrit : (mfderiv IM IR (fun q : M => μ q (actualStockPeriodExponentialJet x)) p : E →L[ℝ] ℝ) = 0) :
    let G := hw21RealClosureGroup x
    let p' : HW21OriginalFix ψ G := ⟨p,(hw21RealMomentCritical_actual ψ w μ hμ x p).mp hCrit⟩
    letI := hw21ComponentChartedSpace ψ G p'
    let q : HW21FixedComponent ψ G p' := ⟨p',mem_connectedComponent⟩
    ∃ C : CPD, p ∈ C.source ∧ C p = 0 ∧
      (mfderiv IM IM C p : OP) = ContinuousLinearMap.id ℝ E ∧
      let f := fun y : E => μ (C.symm y) (actualStockPeriodExponentialJet x)
      (fderiv ℝ (fderiv ℝ f) 0).ker =
        (mfderiv 𝓘(ℝ,HW21FixedSpace ψ G p'.val) IM
          (hw21ComponentInclusion ψ G p') q).toLinearMap.range := by
  let G := hw21RealClosureGroup x
  let p' : HW21OriginalFix ψ G := ⟨p,(hw21RealMomentCritical_actual ψ w μ hμ x p).mp hCrit⟩
  letI := hw21ComponentChartedSpace ψ G p'
  let q : HW21FixedComponent ψ G p' := ⟨p',mem_connectedComponent⟩
  obtain ⟨C,hCp,hC0,_,hj,_,hk⟩ := hw21RealMomentHessianKernel ψ w μ hμ x p hCrit
  exact ⟨C,hCp,hC0,hj,hk.trans (hw21ComponentInclusion_mfderiv_range ψ G p' q).symm⟩

#print axioms hw21RealMomentChart_field
#print axioms hw21RealMomentChart_differential
#print axioms hw21RealMomentHessianKernel
#print axioms hw21RealMomentHessian_is_original_component_tangent
end CannasHarness.Smooth.Ch27HW21RealHessian
