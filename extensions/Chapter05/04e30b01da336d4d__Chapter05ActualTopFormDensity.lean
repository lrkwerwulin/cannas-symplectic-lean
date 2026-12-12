import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.LinearAlgebra.Determinant

/-! Evaluation of a genuine native top form in actual inverse charts.
The absolute Jacobian law is proved by the derivative chain rule and
top alternation, also covering odd dimensions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Filter Topology Manifold Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch05VolumeRecurrence
abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

def volumeBasis (n : ℕ) : Basis (Fin n) ℝ (Eu n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
local notation "V" => Eu n
local notation "IV" => 𝓘(ℝ,V)

def absoluteTopFormInChart (α : Form V M n) (p : M) (y : V) : ℝ :=
  |Form.inChart α p y (volumeBasis n)|

/-- An unoriented positive density has an arbitrary, pointwise signed
representative on each tangent space. Only its absolute coefficient
is required to be continuous. No continuous choice of sign is used. -/
structure NativeVolumeDensity (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Eu n) M] where
  representative : Form (Eu n) M n
  nonzero : ∀ x, representative x ≠ 0
  continuousInChart : ∀ p : M, ContinuousOn (absoluteTopFormInChart representative p)
    (chartAt (Eu n) p).target

def nativeDensityOfSmoothTopForm (α : Form V M n) (hs : Form.IsSmooth α)
    (hn : ∀ x,α x≠0) : NativeVolumeDensity n M :=
  ⟨α,hn,fun p => continuous_abs.comp_continuousOn
    ((ContinuousAlternatingMap.apply ℝ V ℝ (volumeBasis n)).continuous.comp_continuousOn
      (hs p).continuousOn)⟩

def chartVolumeDensity (w : NativeVolumeDensity n M) (p : M) (y : V) : ℝ :=
  absoluteTopFormInChart w.representative p y

/-- Preservation of the true positive density, including the usual
signed-form-preserving case and also orientation reversal. -/
def PreservesVolumeDensity (w : NativeVolumeDensity n M) (f : M→M) : Prop :=
  ∀ x (v : Fin n → TangentSpace IV x),
    |Form.pullback f w.representative x v| = |w.representative x v|

theorem preservesVolumeDensity_of_signed (w : NativeVolumeDensity n M) (f : M→M)
    (h : Form.pullback f w.representative=w.representative) : PreservesVolumeDensity w f := by
  intro x v
  rw [h]

theorem chartVolumeDensity_continuous (w : NativeVolumeDensity n M) (p : M) :
    ContinuousOn (chartVolumeDensity w p) (chartAt V p).target :=
  w.continuousInChart p

private theorem topForm_eval_det (A : V [⋀^Fin n]→L[ℝ] ℝ) (L : V→L[ℝ] V) :
    A (L ∘ volumeBasis n)=(LinearMap.det L.toLinearMap)*A (volumeBasis n) := by
  let b := volumeBasis n
  let a := A.toAlternatingMap
  have h := congrArg (fun t : V [⋀^Fin n]→ₗ[ℝ] ℝ => t (L ∘ b)) (a.eq_smul_basis_det b)
  change A (L ∘ b)=A b*b.det (L.toLinearMap ∘ b) at h
  rw [Basis.det_comp,Basis.det_self,mul_one] at h
  exact h.trans (mul_comm _ _)

variable [IsManifold 𝓘(ℝ,Eu n) ∞ M]

theorem chartVolumeDensity_pos (w : NativeVolumeDensity n M) (p : M)
    {y : V} (hy : y∈(chartAt V p).target) : 0<chartVolumeDensity w p y := by
  let c := chartAt V p
  let L : V→L[ℝ] TangentSpace IV (c.symm y) := mfderiv IV IV c.symm y
  have hSur : Surjective L := (mdifferentiable_chart (I:=IV) p).symm.mfderiv_surjective hy
  have hA : (Form.inChart w.representative p y).toAlternatingMap ≠ 0 := by
    intro hn
    apply w.nonzero (c.symm y)
    apply ContinuousAlternatingMap.ext
    intro v
    choose u hu using fun i => hSur (v i)
    have heq : L ∘ u=v := funext hu
    have hv := congrArg (fun a : V [⋀^Fin n]→ₗ[ℝ] ℝ => a u) hn
    change w.representative (c.symm y) (L ∘ u) = 0 at hv
    rw [heq] at hv
    exact hv
  exact abs_pos.mpr ((AlternatingMap.map_basis_ne_zero_iff
    (volumeBasis n) (Form.inChart w.representative p y).toAlternatingMap).2 hA)

/-- Genuine scalar coefficient under a local smooth coordinate map. -/
theorem volume_chart_coordinate_jacobian (w : NativeVolumeDensity n M)
    (p : M) (e : V→M) (y : V) (he : ContMDiffAt IV IV ∞ e y)
    (hy : e y∈(chartAt V p).source) :
    |Form.pullback e w.representative y (volumeBasis n)| =
      |LinearMap.det (fderiv ℝ ((chartAt V p) ∘ e) y).toLinearMap| *
        chartVolumeDensity w p ((chartAt V p) (e y)) := by
  let c := chartAt V p
  let t : V→V := c ∘ e
  let D : V→L[ℝ] V := fderiv ℝ t y
  have hC : ContMDiffOn IV IV ∞ c c.source := contMDiffOn_chart
  have hCi : ContMDiffOn IV IV ∞ c.symm c.target := contMDiffOn_chart_symm
  have ht := (hC.contMDiffAt (c.open_source.mem_nhds hy)).comp y he
  have hi := hCi.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))
  have hEq : (c.symm : V→M) ∘ t =ᶠ[𝓝 y] e := by
    filter_upwards [he.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hy)] with z hz
    exact c.left_inv hz
  have hChain := mfderiv_comp y (hi.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))
  change mfderiv IV IV ((c.symm : V→M) ∘ t) y=_ at hChain
  rw [hEq.mfderiv_eq,mfderiv_eq_fderiv] at hChain
  have hPull : Form.pullback e w.representative y =
      (Form.inChart w.representative p (t y)).compContinuousLinearMap D := by
    unfold Form.inChart Form.pullback
    change (w.representative (e y)).compContinuousLinearMap (mfderiv IV IV e y)=
      ((w.representative (c.symm (t y))).compContinuousLinearMap (mfderiv IV IV c.symm (t y))).compContinuousLinearMap D
    rw [show c.symm (t y)=e y from c.left_inv hy,hChain]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [hPull]
  change |(Form.inChart w.representative p (t y)) (D ∘ volumeBasis n)| =
    |LinearMap.det D.toLinearMap| * |Form.inChart w.representative p (t y) (volumeBasis n)|
  rw [topForm_eval_det,abs_mul]

theorem volume_native_chart_transition (w : NativeVolumeDensity n M)
    (p q : M) (y : V) (hy : y∈(chartAt V p).target)
    (hq : (chartAt V p).symm y∈(chartAt V q).source) :
    chartVolumeDensity w p y =
      |LinearMap.det (fderiv ℝ ((chartAt V q) ∘ (chartAt V p).symm) y).toLinearMap| *
        chartVolumeDensity w q ((chartAt V q) ((chartAt V p).symm y)) := by
  have h : ContMDiffOn IV IV ∞ (chartAt V p).symm (chartAt V p).target := contMDiffOn_chart_symm
  exact volume_chart_coordinate_jacobian w q (chartAt V p).symm y
    (h.contMDiffAt ((chartAt V p).open_target.mem_nhds hy)) hq

/-- The true forward coordinate derivative of a density-preserving
smooth map, not an independently assumed transition law. -/
theorem volume_map_coordinate_jacobian (w : NativeVolumeDensity n M) {f : M→M}
    (hf : ContMDiff IV IV ∞ f) (hPres : PreservesVolumeDensity w f)
    (p q : M) (y : V) (hy : y∈(chartAt V p).target)
    (hq : f ((chartAt V p).symm y)∈(chartAt V q).source) :
    chartVolumeDensity w p y =
      |LinearMap.det (fderiv ℝ ((chartAt V q) ∘ f ∘ (chartAt V p).symm) y).toLinearMap| *
        chartVolumeDensity w q ((chartAt V q) (f ((chartAt V p).symm y))) := by
  let c := chartAt V p
  let g : V→M := f ∘ c.symm
  have hC : ContMDiffOn IV IV ∞ c.symm c.target := contMDiffOn_chart_symm
  have hci := hC.contMDiffAt (c.open_target.mem_nhds hy)
  have hg : ContMDiffAt IV IV ∞ g y := hf.contMDiffAt.comp y hci
  have hc := mfderiv_comp y ((hf.mdifferentiableAt (by simp))) (hci.mdifferentiableAt (by simp))
  have hPull : chartVolumeDensity w p y=|Form.pullback g w.representative y (volumeBasis n)| := by
    have H := hPres (c.symm y) (fun i => (mfderiv IV IV c.symm y) (volumeBasis n i))
    change |w.representative (f (c.symm y))
      (fun i => (mfderiv IV IV f (c.symm y)) ((mfderiv IV IV c.symm y) (volumeBasis n i)))| =
      chartVolumeDensity w p y at H
    change chartVolumeDensity w p y =
      |w.representative (f (c.symm y)) (fun i => (mfderiv IV IV g y) (volumeBasis n i))|
    rw [show mfderiv IV IV g y=_ from hc]
    exact H.symm
  exact hPull.trans (volume_chart_coordinate_jacobian w q g y hg hq)

#print axioms chartVolumeDensity_pos
#print axioms volume_chart_coordinate_jacobian
#print axioms volume_native_chart_transition
#print axioms volume_map_coordinate_jacobian
end CannasHarness.Smooth.Ch05VolumeRecurrence
