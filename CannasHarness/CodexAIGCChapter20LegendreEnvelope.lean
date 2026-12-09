import CannasHarness.CodexAIGCChapter20ChartLegendreDerivative
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import CannasHarness.CodexAIGCUnnumbered20LegendreDualValue

/-! # Envelope derivative in actual Legendre coordinates
Cannas da Silva §20.3, PDF 132:b001, the position and momentum derivative
identities in the proof of Theorem 20.10. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set Filter Topology

namespace CannasHarness.Smooth.Ch20Bundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "D" => (E →L[ℝ] ℝ)

private def posInclusion : E →L[ℝ] E × E := (ContinuousLinearMap.id ℝ E).prod 0
private def velInclusion : E →L[ℝ] E × E := (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)

/-- The actual position partial differential of a Lagrangian in model coordinates. -/
def positionDerivative (L : E × E → ℝ) (x v : E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun y ↦ L (y,v)) x

/-- Position/velocity splitting of the joint derivative. -/
private theorem derivative_split (L : E × E → ℝ) (x v dx dv : E)
    (hL : DifferentiableAt ℝ L (x,v)) :
    fderiv ℝ L (x,v) (dx,dv) =
      positionDerivative L x v dx + fderiv ℝ (fun u ↦ L (x,u)) v dv := by
  have hx : HasFDerivAt (fun y : E ↦ (y,v)) posInclusion x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have hv : HasFDerivAt (fun u : E ↦ (x,u)) velInclusion v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have hx' := (hL.hasFDerivAt.comp x hx).fderiv
  have hv' := (hL.hasFDerivAt.comp v hv).fderiv
  unfold positionDerivative
  change fderiv ℝ (fun y : E ↦ L (y,v)) x = _ at hx'
  change fderiv ℝ (fun u : E ↦ L (x,u)) v = _ at hv'
  rw [hx', hv']
  change fderiv ℝ L (x,v) (dx,dv) =
    fderiv ℝ L (x,v) (dx,0) + fderiv ℝ L (x,v) (0,dv)
  rw [← map_add]
  congr 1
  simp

/-- Pairing minus L along a differentiable recovered velocity. -/
def coordinateEnvelope (L : E × E → ℝ) (V : CotangentModel E → E) (w : CotangentModel E) : ℝ :=
  w.2 (V w) - L (w.1, V w)

/-- Whenever the momentum is the actual vertical derivative at the
point, the derivative of the recovered velocity cancels from the
derivative of pairing-minus-L. -/
theorem coordinateEnvelope_fderiv (L : E × E → ℝ) (V : CotangentModel E → E)
    (w dw : CotangentModel E) (hV : DifferentiableAt ℝ V w)
    (hL : DifferentiableAt ℝ L (w.1,V w))
    (hMomentum : fderiv ℝ (fun u ↦ L (w.1,u)) (V w) = w.2) :
    fderiv ℝ (coordinateEnvelope L V) w dw =
      dw.2 (V w) - positionDerivative L w.1 (V w) dw.1 := by
  have hpair := (ContinuousLinearMap.snd ℝ E D).hasFDerivAt.clm_apply hV.hasFDerivAt
  have htuple := (ContinuousLinearMap.fst ℝ E D).hasFDerivAt.prodMk hV.hasFDerivAt
  have hterm := hL.hasFDerivAt.comp w htuple
  have h := (hpair.sub hterm).fderiv
  change fderiv ℝ (coordinateEnvelope L V) w = _ at h
  rw [h]
  change w.2 (fderiv ℝ V w dw) + dw.2 (V w) -
    fderiv ℝ L (w.1,V w) (dw.1, fderiv ℝ V w dw) = _
  rw [derivative_split L w.1 (V w) _ _ hL, hMomentum]
  ring

/-- The actual mechanics Hamiltonian expressed in the genuine
cotangent coordinates. The coordinate covector is transported back
via the derivative of the chart. -/
def chartHamiltonian (F : TangentBundle I M → ℝ) (a : M) (w : CotangentModel E) : ℝ :=
  let e := chartAt E a
  let x := e.symm w.1
  legendreHamiltonian F ⟨x, w.2.comp (mfderiv I I e x)⟩

private theorem chartHamiltonian_eq_envelope_of_image
    (F : TangentBundle I M → ℝ)
    (hfiber : ∀ p : M, Legendre.HessianPositive (fiberLagrangian F p))
    (a : M) (z : E × E) (hz : z.1 ∈ (chartAt E a).target) :
    let w := chartLegendre F a z
    chartHamiltonian F a w = w.2 z.2 - Variation.Ch19.chartLagrangian F a z := by
  let e := chartAt E a
  let x := e.symm z.1
  let A : E →L[ℝ] E := mfderiv I I e x
  let B : E →L[ℝ] E := mfderiv I I e.symm z.1
  let f := fiberLagrangian F x
  let w := chartLegendre F a z
  have hz' : z.1 ∈ (extChartAt I a).target := by
    simpa [extChartAt_target, modelWithCornersSelf_coe_symm] using hz
  have hAB := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (x := a) hz'
  have hBA := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (x := a) hz'
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    mfderivWithin_univ] at hAB hBA
  have hBA' : B.comp A = ContinuousLinearMap.id ℝ E := hBA
  have hf : Legendre.HessianPositive f := hfiber _
  have hh : w.2 = (fderiv ℝ f (B z.2)).comp B :=
    chartLegendre_eq_actualMomentum F a z (hf.1.differentiable (by simp) _)
  let ell := w.2.comp A
  have heq : ell = fderiv ℝ f (B z.2) := by
    change w.2.comp A = _
    rw [hh, ContinuousLinearMap.comp_assoc, hBA', ContinuousLinearMap.comp_id]
  let k := Legendre.Ch20.linearPerturbation f ell
  have hk := (Legendre.Ch20.hessianPositive_linearPerturbation_iff f ell).2 hf
  have hcrit : fderiv ℝ k (B z.2) = 0 := by
    change fderiv ℝ (fun v : E ↦ f v - ell v) (B z.2) = 0
    rw [fderiv_fun_sub (hf.1.differentiable (by simp) _) ell.differentiableAt, ell.fderiv, heq, sub_self]
  have hmin : IsMinOn k univ (B z.2) := by
    intro u _
    change k (B z.2) ≤ k u
    by_cases hu : u = B z.2
    · rw [hu]
    · exact (Legendre.hessianPositive_strict_minimum k hk _ u hcrit hu).le
  change Legendre.dualFunction f ell = w.2 z.2 - f (B z.2)
  rw [Legendre.dualFunction_eq_neg_of_isMinOn f ell _ hmin, neg_sub]
  have hv := congrArg (fun T : E →L[ℝ] E ↦ T z.2) hAB
  change A (B z.2) = z.2 at hv
  change w.2 (A (B z.2)) - f (B z.2) = _
  rw [hv]

/-- Exact position/momentum differential of the existing mechanical
Hamiltonian in a native chart at an actual Legendre image point. -/
theorem chartHamiltonian_fderiv_at_Legendre [FiniteDimensional ℝ E]
    (F : TangentBundle I M → ℝ)
    (hF : ContMDiff (I : ModelWithCorners ℝ E E).tangent 𝓘(ℝ,ℝ) ∞ F)
    (hfiber : ∀ p : M, Legendre.HessianPositive (fiberLagrangian F p))
    (a : M) (z : E × E) (hz : z.1 ∈ (chartAt E a).target)
    (dw : CotangentModel E) :
    fderiv ℝ (chartHamiltonian F a) (chartLegendre F a z) dw =
      dw.2 z.2 - positionDerivative (Variation.Ch19.chartLagrangian F a) z.1 z.2 dw.1 := by
  let L := Variation.Ch19.chartLagrangian F a
  let w := chartLegendre F a z
  let U := (chartAt E a).target ×ˢ (univ : Set E)
  have hU : IsOpen U := (chartAt E a).open_target.prod isOpen_univ
  have hzU : z ∈ U := ⟨hz, mem_univ _⟩
  obtain ⟨e, hes, hem, hei⟩ := chartLegendre_hasLocalSmoothInverse F hF hfiber a z hz
  have hwe : w = e z := (congrFun hem z).symm
  have hleft : e.symm w = z := by rw [hwe, e.left_inv hes]
  have hwt : w ∈ e.target := hwe.symm ▸ e.map_source hes
  let V := fun t : CotangentModel E ↦ (e.symm t).2
  have hVw : V w = z.2 := congrArg Prod.snd hleft
  have hwz : w.1 = z.1 := rfl
  have hV : DifferentiableAt ℝ V w :=
    differentiable_snd.differentiableAt.comp w (hei.differentiableAt (by simp))
  have hL : DifferentiableAt ℝ L (w.1, V w) := by
    rw [hVw, hwz]
    exact ((Variation.Ch19.chartLagrangian_contDiffOn F hF a) z hzU)
      |>.differentiableWithinAt (by simp) |>.differentiableAt (hU.mem_nhds hzU)
  have hMomentum : fderiv ℝ (fun u ↦ L (w.1,u)) (V w) = w.2 := by
    rw [hVw, hwz]
    rfl
  have hnear : ∀ᶠ t in nhds w, e.symm t ∈ U :=
    hei.continuousAt (hU.mem_nhds (hleft.symm ▸ hzU))
  have hEv : chartHamiltonian F a =ᶠ[nhds w] coordinateEnvelope L V := by
    filter_upwards [hnear, e.open_target.mem_nhds hwt] with t ht ht'
    have hright : chartLegendre F a (e.symm t) = t := by rw [← hem, e.right_inv ht']
    have hbase : (e.symm t).1 = t.1 := congrArg Prod.fst hright
    have h := chartHamiltonian_eq_envelope_of_image F hfiber a (e.symm t) ht.1
    rw [hright] at h
    have hcoord : e.symm t = (t.1, (e.symm t).2) := Prod.ext hbase rfl
    exact h.trans (congrArg (fun y : ℝ ↦ t.2 (e.symm t).2 - y) (congrArg L hcoord))
  rw [hEv.fderiv_eq, coordinateEnvelope_fderiv L V w dw hV hL hMomentum, hVw, hwz]

#print axioms chartHamiltonian_fderiv_at_Legendre
#print axioms chartHamiltonian_eq_envelope_of_image
#print axioms coordinateEnvelope_fderiv
end CannasHarness.Smooth.Ch20Bundle
