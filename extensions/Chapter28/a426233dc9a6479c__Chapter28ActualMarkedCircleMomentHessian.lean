import CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
import CannasHarness.Chapter27ActualLocalPullbackSmooth
import CannasHarness.Chapter27NativeCriticalHessianContraction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Filter Set Topology Module Matrix
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedCircleMomentHessian
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27ActualPullback
open CannasHarness.Smooth.Ch27MorseHessian
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualOriginalStockAmbientBochner
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet

variable {I J N E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dᴛ" => CircleProductModel I
local notation "Dɢ" => CircleProductModel N
local notation "Iᴛ" => 𝓘(ℝ,Dᴛ)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iʀ" => 𝓘(ℝ,ℝ)
local instance markedAtlas : ChartedSpace Dᴛ T := standardCircleProductChartedSpace I
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

omit [FiniteDimensional ℝ E] in
/-- Exact forward differentiation of the original marked chart
equivariance along the actual ambient stock ray, not a fitted field. -/
theorem actualMarkedCircle_chart_fundamental
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (e:PartialDiffeomorph Iₘ Iₘ M E ∞)
    (hEquiv:∀q∈e.source,∀c:T,
      e (ψ.action (actualMarkedActiveDiskMonomial C c) q)=
      actualStockOriginalTangentHom (actualOriginalMarkedActiveDiskAction ψ C) p
        (actualOriginalMarkedActiveDiskAction_fixes ψ p C χ hMark) c (e q))
    (z:I→ℤ) (q:M) (hq:q∈e.source) :
    (mfderiv Iₘ Iₘ e q:E→L[ℝ]E) (ψ.fundamental (actualMarkedAmbientCircleVelocity C z) q)=
      actualMarkedCircleLinearization ψ p C χ hMark z (e q) := by
  let g := actualOriginalStockCircleLine (realIntegerLatticePoint (actualMarkedAmbientCocharacter C z))
  let c := fun t:ℝ↦ψ.action (g t) q
  have hq0 : c 0=q := by simp only [c,g,actualOriginalStockCircleLine_zero,ψ.one]
  have he : HasMFDerivAt Iₘ Iₘ e (c 0) (mfderiv Iₘ Iₘ e q) := by
    rw [hq0]
    exact (((e.contMDiffOn_toFun q hq).contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hc : HasMFDerivAt Iʀ Iₘ c 0
      (ContinuousLinearMap.toSpanSingleton ℝ (ψ.fundamental (actualMarkedAmbientCircleVelocity C z) q)) :=
    actualMarkedAmbientCircleAction_hasJet ψ q C z
  have h1 := (he.comp (0:ℝ) hc).hasFDerivAt.hasDerivAt
  have h2 := actualMarkedCircleLinearization_hasDerivAt ψ p C χ hMark z (e q)
  have heq : (e ∘ c)=
      fun t:ℝ↦(mfderiv Iₘ Iₘ (ψ.action (g t)) p:E→L[ℝ]E) (e q) := by
    funext t
    have ht := hEquiv q hq (actualOriginalStockCircleLine (realIntegerLatticePoint z) t)
    change e (ψ.action (actualMarkedActiveDiskMonomial C
      (actualOriginalStockCircleLine (realIntegerLatticePoint z) t)) q)=
      (mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial C
        (actualOriginalStockCircleLine (realIntegerLatticePoint z) t))) p:E→L[ℝ]E) (e q) at ht
    rw [actualMarkedAmbient_cocharacter_line] at ht
    exact ht
  change HasDerivAt (e∘c)
    (((mfderiv Iₘ Iₘ e q:E→L[ℝ]E).comp
      (ContinuousLinearMap.toSpanSingleton ℝ (ψ.fundamental (actualMarkedAmbientCircleVelocity C z) q))) 1) 0 at h1
  rw [heq] at h1
  have h := h1.deriv.symm.trans h2.deriv
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using h

/-- The actual Hamiltonian differential on this open native chart.
The chart curvature and every circle normalization come from the original
data; the model symplectic form is its literal inverse pullback. -/
theorem actualMarkedCircle_chart_moment_differential
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hμ:IsMomentMap ψ Ω μ)
    (e:PartialDiffeomorph Iₘ Iₘ M E ∞)
    (hEquiv:∀q∈e.source,∀c:T,
      e (ψ.action (actualMarkedActiveDiskMonomial C c) q)=
      actualStockOriginalTangentHom (actualOriginalMarkedActiveDiskAction ψ C) p
        (actualOriginalMarkedActiveDiskAction_fixes ψ p C χ hMark) c (e q))
    (z:I→ℤ) (y:E) (hy:y∈e.target) (u:E) :
    fderiv ℝ (fun y':E↦μ (e.symm y') (actualMarkedAmbientCircleVelocity C z)) y u =
      (Form.pullback (E:=E) e.symm Ω.form y) ![actualMarkedCircleLinearization ψ p C χ hMark z y,u] := by
  let q := e.symm y
  let Y := actualMarkedCircleLinearization ψ p C χ hMark z
  let v := actualMarkedAmbientCircleVelocity C z
  let D : E→L[ℝ]E := mfderiv Iₘ Iₘ e.symm y
  let dH : E→L[ℝ]ℝ := mfderiv Iₘ Iʀ (fun q':M↦μ q' v) q
  have hq : q∈e.source := e.map_target hy
  have hMd : e.toOpenPartialHomeomorph.MDifferentiable Iₘ Iₘ :=
    ⟨e.contMDiffOn_toFun.mdifferentiableOn (by simp),e.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  have hd := actualMarkedCircle_chart_fundamental ψ p C χ hMark e hEquiv z q hq
  have hqTarget : e q=y := e.right_inv hy
  rw [hqTarget] at hd
  have hh := congrArg (fun L:E→L[ℝ]E↦L (ψ.fundamental v q)) (hMd.symm_comp_deriv hq)
  change (mfderiv Iₘ Iₘ e.symm (e q):E→L[ℝ]E)
    ((mfderiv Iₘ Iₘ e q:E→L[ℝ]E) (ψ.fundamental v q))=ψ.fundamental v q at hh
  rw [hqTarget,hd] at hh
  have hS : ContMDiff Iₘ Iʀ ∞ (fun q':M↦μ q' v) := hμ.smooth.clm_apply contMDiff_const
  have hInv : HasMFDerivAt Iₘ Iₘ e.symm y D :=
    (((e.contMDiffOn_invFun y hy).contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hD : HasMFDerivAt Iₘ Iʀ (fun q':M↦μ q' v) q dH :=
    (hS.mdifferentiableAt (x:=q) (by simp)).hasMFDerivAt
  have hcomp := (hD.comp y hInv).hasFDerivAt.fderiv
  have hStep : fderiv ℝ (fun y':E↦μ (e.symm y') v) y u=dH (D u) :=
    congrArg (fun L:E→L[ℝ]ℝ↦L u) hcomp
  have hHam : dH (D u)=Form.eval₂ Ω.form q (ψ.fundamental v q) (D u) :=
    hμ.hamiltonian v q (D u)
  rw [hStep,hHam]
  change Ω.form q ![ψ.fundamental v q,D u] =
    Ω.form q (fun j↦D (![Y y,u] j))
  have hh' : D (Y y)=ψ.fundamental v q := hh
  rw [←hh']
  apply congrArg (Ω.form q)
  funext j
  fin_cases j <;> rfl

/-- A single actual native partial chart works for every marked integer ray.
In that chart the original moment's Hessian at the original fixed point
is the original symplectic pairing of the actual infinitesimal derivative
action. There is no maximum, sign hypothesis, or global support input. -/
theorem exists_actualOriginalMarkedCircleMomentHessian
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hμ:IsMomentMap ψ Ω μ) :
    ∃e:PartialDiffeomorph Iₘ Iₘ M E ∞, p∈e.source ∧ e p=0 ∧ e.symm 0=p ∧
      (mfderiv Iₘ Iₘ e.symm 0:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E ∧
      (∀ (z:I→ℤ) (y:E),y∈e.target→∀u:E,
        fderiv ℝ (fun y':E↦μ (e.symm y') (actualMarkedAmbientCircleVelocity C z)) y u =
        (Form.pullback (E:=E) e.symm Ω.form y) ![actualMarkedCircleLinearization ψ p C χ hMark z y,u]) ∧
      ∀ (z:I→ℤ) (u w:E),
        fderiv ℝ (fderiv ℝ (fun y:E↦μ (e.symm y) (actualMarkedAmbientCircleVelocity C z))) 0 u w =
        Form.eval₂ Ω.form p (actualMarkedCircleLinearization ψ p C χ hMark z u) w := by
  let ψ₀ := actualOriginalMarkedActiveDiskAction ψ C
  let hp := actualOriginalMarkedActiveDiskAction_fixes ψ p C χ hMark
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨e,hpE,he0,hJet,hEquiv⟩ := exists_actualOriginalStockAmbientBochnerChart ψ₀ p hp
  have h0 : (0:E)∈e.target := he0 ▸ e.map_source hpE
  have hInv : e.symm 0=p := he0 ▸ e.left_inv hpE
  have hMd : e.toOpenPartialHomeomorph.MDifferentiable Iₘ Iₘ :=
    ⟨e.contMDiffOn_toFun.mdifferentiableOn (by simp),e.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  let Dmap : E→(E→L[ℝ]E) := fun y↦mfderiv Iₘ Iₘ e.symm y
  let D : E→L[ℝ]E := Dmap (e p)
  let D₀ : E→L[ℝ]E := Dmap 0
  let B : E→L[ℝ]E := mfderiv Iₘ Iₘ e p
  have hDB : D.comp B=ContinuousLinearMap.id ℝ E := hMd.symm_comp_deriv hpE
  have hD : D=D₀ := congrArg Dmap he0
  have hB : B=ContinuousLinearMap.id ℝ E := hJet.mfderiv
  have hJ : D₀=ContinuousLinearMap.id ℝ E := by
    rw [hD,hB,ContinuousLinearMap.comp_id] at hDB
    exact hDB
  have hE (q:M) (hq:q∈e.source) (c:T) :
      e (ψ.action (actualMarkedActiveDiskMonomial C c) q)=
      actualStockOriginalTangentHom ψ₀ p hp c (e q) :=
    (hEquiv q hq c).2
  have hDiff (z:I→ℤ) (y:E) (hy:y∈e.target) (u:E) :=
    actualMarkedCircle_chart_moment_differential ψ p C χ hMark Ω μ hμ e hE z y hy u
  refine ⟨e,hpE,he0,hInv,hJ,hDiff,?_⟩
  intro z u w
  let Y := actualMarkedCircleLinearization ψ p C χ hMark z
  let W : E→(E [⋀^Fin 2]→L[ℝ]ℝ) := fun y↦Form.pullback (E:=E) e.symm Ω.form y
  let f := fun y:E↦μ (e.symm y) (actualMarkedAmbientCircleVelocity C z)
  have hW : DifferentiableAt ℝ W 0 :=
    (actual_local_pullback_contDiffAt Ω.form Ω.isSymplectic.1 e.symm e.open_target
      e.contMDiffOn_invFun 0 h0).differentiableAt (by simp)
  have hf : ∀ᶠ y in 𝓝 (0:E),∀u:E,fderiv ℝ f y u=W y ![Y y,u] := by
    filter_upwards [e.open_target.mem_nhds h0] with y hy
    intro u
    exact hDiff z y hy u
  have h := actual_critical_hessian_value f W (fun y:E↦Y y) 0 hW Y.differentiableAt
    Y.map_zero hf u w
  change _=Ω.form p ![Y u,w]
  rw [h,Y.hasFDerivAt.fderiv]
  let A : M→(E [⋀^Fin 2]→L[ℝ]ℝ) := fun q↦Ω.form q
  change A (e.symm 0) (fun i↦D₀ (![Y u,w] i))=A p ![Y u,w]
  rw [hInv,hJ]
  rfl

#print axioms actualMarkedCircle_chart_fundamental
#print axioms actualMarkedCircle_chart_moment_differential
#print axioms exists_actualOriginalMarkedCircleMomentHessian
end CannasHarness.Chapter28ActualMarkedCircleMomentHessian
