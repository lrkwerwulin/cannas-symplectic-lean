import CannasHarness.Chapter20NativeCotangentExtChartOverlap
import CannasHarness.Chapter20ActualLocalHamiltonian
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
Cannas da Silva §20.3, PDF130 p.122 b015 and PDF131 p.123 b001–b005:
the actual fiber derivative of a supplied Lagrangian on the original tangent
bundle, calculated in the actual tangent and cotangent extended charts.
Only one genuine chart patch is assumed smooth; no global Legendre claim.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

open Set Filter Topology Bundle
open scoped ContDiff Manifold

noncomputable section

namespace CannasHarness.Chapter20NativeFiberLegendre

open CannasHarness.Chapter20ActualJointLegendre
open CannasHarness.Chapter20ActualLocalHamiltonian
open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "TR" => TangentBundle IE M
local notation "D" => Covector E

def zeroTan (p : M) : TR := ⟨p,0⟩

def tanExtChart (p : M) : PartialEquiv TR (E × E) :=
  extChartAt IT (zeroTan p)

abbrev tangentTriv (p : M) : Trivialization E (π E (fun x : M => TangentSpace IE x)) :=
  trivializationAt E (fun x : M => TangentSpace IE x) p

theorem tangentTriv_base (p : M) : (tangentTriv (E := E) p).baseSet = (chartAt E p).source :=
  TangentBundle.trivializationAt_baseSet (I := IE) p

theorem tanExtChart_eq (p : M) :
    tanExtChart (E := E) p = (tangentTriv (E := E) p).toPartialEquiv.trans
      ((extChartAt IE p).prod (PartialEquiv.refl E)) :=
  FiberBundle.extChartAt (zeroTan p)

theorem tanExtChart_source (p : M) :
    (tanExtChart (E := E) p).source =
      (fun z : TR => z.proj) ⁻¹' (chartAt E p).source := by
  rw [tanExtChart_eq,PartialEquiv.trans_source]
  let T := tangentTriv (E := E) p
  ext z
  change z ∈ T.source ∧ ((T z).1 ∈ (extChartAt IE p).source ∧ (T z).2 ∈ (univ : Set E)) ↔
    z.proj ∈ (chartAt E p).source
  rw [extChartAt_source]
  constructor
  · intro h
    have hb := T.mem_source.mp h.1
    simpa only [T,tangentTriv_base] using hb
  · intro hz
    have hb : z.proj ∈ T.baseSet := by simpa only [T,tangentTriv_base] using hz
    have hT := T.mem_source.mpr hb
    exact ⟨hT,⟨(T.coe_fst hT).symm ▸ hz,trivial⟩⟩

theorem tanExtChart_target (p : M) :
    (tanExtChart (E := E) p).target = tangentProduct (chartAt E p).target E := by
  have hB : (extChartAt IE p).target = (chartAt E p).target := by
    rw [extChartAt_target,modelWithCornersSelf_coe_symm,modelWithCornersSelf_coe,range_id,inter_univ,preimage_id]
  have hI : (extChartAt IE p).target ∩ (extChartAt IE p).symm ⁻¹' (chartAt E p).source =
      (extChartAt IE p).target := by
    apply inter_eq_left.mpr
    intro y hy
    have hm := (extChartAt IE p).map_target hy
    rwa [extChartAt_source] at hm
  have h := FiberBundle.extChartAt_target (IB := IE) (zeroTan (E := E) p)
  change (tanExtChart (E := E) p).target =
    ((extChartAt IE p).target ∩
      (extChartAt IE p).symm ⁻¹' (tangentTriv (E := E) p).baseSet) ×ˢ univ at h
  rw [tangentTriv_base,hI,hB] at h
  exact h

/-- Actual native tangent chart values, on its true source. -/
theorem tanExtChart_explicit (p : M) (z : TR)
    (hz : z.proj ∈ (chartAt E p).source) :
    tanExtChart p z =
      (chartAt E p z.proj,(tangentTriv (E := E) p).continuousLinearMapAt ℝ z.proj z.snd) := by
  rw [tanExtChart_eq]
  let T := tangentTriv (E := E) p
  have hT : z.proj ∈ T.baseSet := by simpa only [T,tangentTriv_base] using hz
  change (extChartAt IE p (T z).1,(T z).2) =
    (chartAt E p z.proj,T.continuousLinearMapAt ℝ z.proj z.snd)
  rw [T.coe_fst' hT,baseExt_apply]
  apply Prod.ext
  · rfl
  · exact (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) T hT z.snd).symm

/-- The genuine inverse extended chart on each full represented fiber,
with actual base point and literal inverse tangent trivialization. -/
theorem tanExtChart_symm_fiber (p x : M) (hx : x ∈ (chartAt E p).source) (w : E) :
    (tanExtChart (E := E) p).symm (chartAt E p x,w) =
      (⟨x,(tangentTriv (E := E) p).symmL ℝ x w⟩ : TR) := by
  let T := tangentTriv (E := E) p
  let z : TR := ⟨x,T.symmL ℝ x w⟩
  have hz : z.proj ∈ (chartAt E p).source := hx
  have hT : x ∈ T.baseSet := by simpa only [T,tangentTriv_base] using hx
  have hZ : tanExtChart p z = (chartAt E p x,w) := by
    rw [tanExtChart_explicit p z hz]
    exact Prod.ext rfl (T.continuousLinearMapAt_symmL hT w)
  have hsrc : z ∈ (tanExtChart (E := E) p).source := by
    rw [tanExtChart_source]
    exact hz
  rw [← hZ]
  exact (tanExtChart p).left_inv hsrc

def fiberSlice (F : TR → ℝ) (x : M) (v : E) : ℝ :=
  F ⟨x,(show TangentSpace IE x from v)⟩

/-- The actual native Legendre value of one vector: retain the original
manifold point and differentiate the physical fiber slice there. -/
def nativeFiberDerivative (F : TR → ℝ) (z : TR) : NativeCot (E := E) (M := M) :=
  let ξ : E →L[ℝ] ℝ := fderiv ℝ (fiberSlice F z.proj) (show E from z.snd)
  ⟨z.proj,(show CotFiber (E := E) z.proj from ξ)⟩

def chartLagrangian (p : M) (F : TR → ℝ) : E × E → ℝ :=
  F ∘ (tanExtChart (E := E) p).symm

theorem chartLagrangian_smooth_on (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source) :
    ContDiffOn ℝ ∞ (chartLagrangian p F) (tangentProduct (chartAt E p).target E) := by
  have hI : ContMDiffOn 𝓘(ℝ,E × E) IT ∞ (tanExtChart (E := E) p).symm
      (tanExtChart (E := E) p).target :=
    contMDiffOn_extChartAt_symm (I := IT) (zeroTan p)
  have hF := (hf.comp hI (tanExtChart (E := E) p).mapsTo_symm).contDiffOn
  rw [tanExtChart_target] at hF
  exact hF

/-- Native fiber smoothness at a vector follows from genuine chart smoothness,
not from treating the source total space as an unrelated coordinate model. -/
theorem fiberSlice_differentiableAt (p x : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hx : x ∈ (chartAt E p).source) (v : E) :
    DifferentiableAt ℝ (fiberSlice F x) v := by
  let T := tangentTriv (E := E) p
  let A := T.continuousLinearMapAt ℝ x
  let z : E × E := (chartAt E p x,A v)
  have hxT : x ∈ T.baseSet := by simpa only [T,tangentTriv_base] using hx
  have hz : z ∈ tangentProduct (chartAt E p).target E := ⟨(chartAt E p).map_source hx,trivial⟩
  have hG : DifferentiableAt ℝ (chartLagrangian p F) z :=
    ((chartLagrangian_smooth_on p F hf).contDiffAt
      ((open_tangentProduct (V := E) (chartAt E p).target (chartAt E p).open_target).mem_nhds hz)).differentiableAt (by simp)
  have h0 : Differentiable ℝ (fun _ : E => chartAt E p x) := differentiable_const _
  have hA : DifferentiableAt ℝ (fun w : E => (chartAt E p x,A w)) v :=
    (h0.prodMk A.differentiable).differentiableAt
  have hEq : fiberSlice F x = (chartLagrangian p F) ∘ (fun w : E => (chartAt E p x,A w)) := by
    funext w
    change F (⟨x,(show TangentSpace IE x from w)⟩ : TR) =
      F ((tanExtChart (E := E) p).symm (chartAt E p x,A w))
    rw [tanExtChart_symm_fiber p x hx]
    exact congrArg (fun b : TangentSpace IE x => F (⟨x,b⟩ : TR))
      (T.symmL_continuousLinearMapAt (R := ℝ) hxT w).symm
  rw [hEq]
  exact hG.comp v hA

/-- Actual native coordinate chain rule in the vertical direction only. -/
theorem actual_chart_momentum_fiber_chain (p x : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (hx : x ∈ (chartAt E p).source) (v : E) :
    momentum (chartLagrangian p F)
        (chartAt E p x,(tangentTriv (E := E) p).continuousLinearMapAt ℝ x v) =
      (fderiv ℝ (fiberSlice F x) v).comp ((tangentTriv (E := E) p).symmL ℝ x) := by
  let T := tangentTriv (E := E) p
  let A := T.continuousLinearMapAt ℝ x
  let B := T.symmL ℝ x
  have hxT : x ∈ T.baseSet := by simpa only [T,tangentTriv_base] using hx
  have hB : B (A v) = v := T.symmL_continuousLinearMapAt (R := ℝ) hxT v
  have hD : HasFDerivAt (fiberSlice F x) (fderiv ℝ (fiberSlice F x) v) (B (A v)) := by
    rw [hB]
    exact (fiberSlice_differentiableAt p x F hf hx v).hasFDerivAt
  have hEq : (fun w : E => chartLagrangian p F (chartAt E p x,w)) = (fiberSlice F x) ∘ B := by
    funext w
    change F ((tanExtChart (E := E) p).symm (chartAt E p x,w)) =
      F (⟨x,B w⟩ : TR)
    rw [tanExtChart_symm_fiber p x hx]
  change fderiv ℝ (fun w : E => chartLagrangian p F (chartAt E p x,w)) (A v) =
    (fderiv ℝ (fiberSlice F x) v).comp B
  rw [hEq]
  exact (hD.comp (A v) B.hasFDerivAt).fderiv

/-- The same native covector agrees with the actual coordinate Legendre
expression on the original patch, without assuming regularity or bijectivity
of its fiber derivative. -/
theorem actual_native_fiber_derivative_coordinate (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source)
    (z : TR) (hz : z.proj ∈ (chartAt E p).source) :
    cotExtChart p (nativeFiberDerivative F z) =
      legendre (chartLagrangian p F) (tanExtChart p z) := by
  let T := tangentTriv (E := E) p
  let x := z.proj
  let v : E := z.snd
  have hB : T.symmL ℝ x = mfderiv IE IE (chartAt E p).symm (chartAt E p x) := by
    simpa only [T,tangentTriv,extChartAt_coe_symm,extChartAt_coe,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,range_id,mfderivWithin_univ,Function.comp_id,Function.id_comp]
      using (TangentBundle.symmL_trivializationAt (I := IE) hz)
  rw [cotExt_apply, cotChart_explicit p (nativeFiberDerivative F z) hz,
    tanExtChart_explicit p z hz]
  apply Prod.ext
  · rfl
  · change (fderiv ℝ (fiberSlice F x) v).comp
      (mfderiv IE IE (chartAt E p).symm (chartAt E p x)) =
      momentum (chartLagrangian p F) (chartAt E p x,T.continuousLinearMapAt ℝ x v)
    rw [← hB]
    exact (actual_chart_momentum_fiber_chain p x F hf hz v).symm

/-- True smoothness of the native map expressed in these genuine charts,
on the actual tangent chart target only. -/
theorem actual_native_fiber_derivative_chart_smooth (p : M) (F : TR → ℝ)
    (hf : ContMDiffOn IT 𝓘(ℝ,ℝ) ∞ F (tanExtChart (E := E) p).source) :
    ContDiffOn ℝ ∞ ((cotExtChart p : NativeCot (E := E) (M := M) → (E × D)) ∘
      nativeFiberDerivative F ∘ (tanExtChart (E := E) p).symm)
      (tanExtChart (E := E) p).target := by
  have hL := legendre_smooth_on (chartAt E p).target (chartLagrangian p F)
    (chartAt E p).open_target (chartLagrangian_smooth_on p F hf)
  rw [← tanExtChart_target p] at hL
  apply hL.congr
  intro y hy
  let z := (tanExtChart (E := E) p).symm y
  have hzS : z ∈ (tanExtChart (E := E) p).source := (tanExtChart p).map_target hy
  have hz : z.proj ∈ (chartAt E p).source := by
    simpa only [tanExtChart_source,mem_preimage] using hzS
  change cotExtChart p (nativeFiberDerivative F z) = legendre (chartLagrangian p F) y
  rw [actual_native_fiber_derivative_coordinate p F hf z hz]
  rw [(tanExtChart p).right_inv hy]

#print axioms tanExtChart_source
#print axioms tanExtChart_target
#print axioms tanExtChart_symm_fiber
#print axioms chartLagrangian_smooth_on
#print axioms fiberSlice_differentiableAt
#print axioms actual_chart_momentum_fiber_chain
#print axioms actual_native_fiber_derivative_coordinate
#print axioms actual_native_fiber_derivative_chart_smooth

end CannasHarness.Chapter20NativeFiberLegendre
