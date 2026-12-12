import CannasHarness.Chapter28OriginalSurfaceFormTransport

/-! Exact transport of the original Circle action, native two-form and
raw Hamiltonian equation through an ACTUAL native weighted chart.
The final original-surface construction uses this with its constructed
chart; this helper does not claim the chart as a supplied final input.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalWeightedTransport
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter28NativeWeightedCircleBoundary
open CannasHarness.Chapter28OriginalWeightedCircleChart
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := Complex.finrank_real_complex_fact
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)
variable (ψ : SmoothAction CircleModel Circle ℂ M) (k : ℤ) (e : OpenPartialHomeomorph M ℂ)
variable (hE : ContMDiffOn MI MI ∞ e e.source) (hI : ContMDiffOn MI MI ∞ e.symm e.target)
variable (hSrc : ∀ (u : Circle) (q : M), ψ.action u q ∈ e.source ↔ q ∈ e.source)
variable (hEquiv : ∀ (u : Circle) (q : M), q ∈ e.source →
  e (ψ.action u q) = (weightedCircleAction k).action u (e q))

include hSrc hEquiv in
theorem weighted_target_invariant {z : ℂ} (hz : z ∈ e.target) (u : Circle) :
    (weightedCircleAction k).action u z ∈ e.target := by
  have hq := e.map_target hz
  have hact := (hSrc u (e.symm z)).mpr hq
  have heq := hEquiv u (e.symm z) hq
  rw [e.right_inv hz] at heq
  rw [← heq]
  exact e.map_source hact

include hSrc hEquiv in
theorem inverse_weighted_equivariant {z : ℂ} (hz : z ∈ e.target) (u : Circle) :
    e.symm ((weightedCircleAction k).action u z) = ψ.action u (e.symm z) := by
  have hq := e.map_target hz
  have heq := hEquiv u (e.symm z) hq
  rw [e.right_inv hz] at heq
  rw [← heq,e.left_inv ((hSrc u (e.symm z)).mpr hq)]

include hE hEquiv in
/-- Exact native tangent intertwining, by differentiating full actual
Circle equivariance. No infinitesimal intertwining is an input. -/
theorem weighted_chart_fundamental {q : M} (hq : q ∈ e.source) (ξ : CircleModel) :
    mfderiv MI MI e q (ψ.fundamental ξ q) =
      (weightedCircleAction k).fundamental ξ (e q) := by
  have hψ : ContMDiff 𝓘(ℝ,CircleModel) MI ∞ (fun u : Circle ↦ ψ.action u q) :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have he := (hE q hq).contMDiffAt (e.open_source.mem_nhds hq)
  have hf : e ∘ (fun u : Circle ↦ ψ.action u q) =
      (fun u : Circle ↦ (weightedCircleAction k).action u (e q)) := funext (fun u ↦ hEquiv u q hq)
  have hd := mfderiv_comp (1 : Circle)
    (by simpa only [ψ.one] using he.mdifferentiableAt (by simp))
    (hψ.mdifferentiableAt (by simp))
  rw [hf,ψ.one] at hd
  exact (congrArg (fun L : CircleModel →L[ℝ] ℂ ↦ L ξ) hd).symm

include hI hSrc hEquiv in
/-- Pulling the ORIGINAL invariant form through the actual inverse chart
gives literal native weighted-action invariance on its whole target. -/
theorem inverse_form_invariant (η : Form ℂ M 2)
    (hη : ∀ u : Circle, Form.pullback (ψ.action u) η = η)
    {z : ℂ} (hz : z ∈ e.target) (u : Circle) :
    Form.pullback ((weightedCircleAction k).action u) (Form.pullback (E := ℂ) e.symm η) z =
      Form.pullback (E := ℂ) e.symm η z := by
  let r := (weightedCircleAction k).action u
  let q := e.symm z
  have hr : ContMDiff MI MI ∞ r :=
    (weightedCircleAction k).smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hψ : ContMDiff MI MI ∞ (ψ.action u) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hi := (hI z hz).contMDiffAt (e.open_target.mem_nhds hz)
  have hruz := weighted_target_invariant ψ k e hSrc hEquiv hz u
  have hir := (hI (r z) hruz).contMDiffAt (e.open_target.mem_nhds hruz)
  have heq : (e.symm ∘ r) =ᶠ[𝓝 z] (ψ.action u ∘ e.symm) :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) (fun x hx ↦ inverse_weighted_equivariant ψ k e hSrc hEquiv hx u)
  have hd₁ := mfderiv_comp z (hir.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))
  have hd₂ := mfderiv_comp z (hψ.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have hd : mfderiv MI MI (e.symm ∘ r) z = mfderiv MI MI (ψ.action u ∘ e.symm) z := heq.mfderiv_eq
  rw [hd₁,hd₂] at hd
  have hηq := congrFun (hη u) q
  change (η (ψ.action u q)).compContinuousLinearMap (mfderiv MI MI (ψ.action u) q) = η q at hηq
  have hpoint := inverse_weighted_equivariant ψ k e hSrc hEquiv hz u
  change ((η (e.symm (r z))).compContinuousLinearMap (mfderiv MI MI e.symm (r z))).compContinuousLinearMap (mfderiv MI MI r z) =
    (η q).compContinuousLinearMap (mfderiv MI MI e.symm z)
  rw [hpoint]
  change (η (ψ.action u q)).compContinuousLinearMap
      ((mfderiv MI MI e.symm (r z)).comp (mfderiv MI MI r z)) = _
  rw [hd]
  change ((η (ψ.action u q)).compContinuousLinearMap (mfderiv MI MI (ψ.action u) q)).compContinuousLinearMap (mfderiv MI MI e.symm z) = _
  rw [hηq]

include hE hI hEquiv in
/-- Transport the raw ORIGINAL Hamiltonian equation. The derivative of
the transformed Hamiltonian and the weighted fundamental field are
actually calculated from the original maps and native differentials. -/
theorem inverse_hamiltonian_equation (η : Form ℂ M 2) (H : M → ℝ)
    (hH : ContMDiff MI RI 1 H)
    (hHam : ∀ (q : M) (v : ℂ), mfderiv MI RI H q v = η q ![ψ.fundamental unitPeriodGenerator q,v])
    {z : ℂ} (hz : z ∈ e.target) (v : ℂ) :
    mfderiv MI RI (H ∘ e.symm) z v =
      Form.pullback (E := ℂ) e.symm η z ![(weightedCircleAction k).fundamental unitPeriodGenerator z,v] := by
  let q := e.symm z
  have hq := e.map_target hz
  have hf := weighted_chart_fundamental ψ k e hE hEquiv hq unitPeriodGenerator
  rw [e.right_inv hz] at hf
  have hInv := chart_forward_differential e hE hI hq
  rw [e.right_inv hz] at hInv
  have hback : mfderiv MI MI e.symm z ((weightedCircleAction k).fundamental unitPeriodGenerator z) = ψ.fundamental unitPeriodGenerator q := by
    rw [← hf]
    have hh := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L (ψ.fundamental unitPeriodGenerator q)) hInv
    exact hh
  have hd := mfderiv_comp z (hH.mdifferentiableAt (by norm_num))
    (((hI z hz).contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
  rw [hd]
  change mfderiv MI RI H q (mfderiv MI MI e.symm z v) = _
  rw [hHam]
  change η q ![ψ.fundamental unitPeriodGenerator q,mfderiv MI MI e.symm z v] =
    η q (fun j ↦ mfderiv MI MI e.symm z (![(weightedCircleAction k).fundamental unitPeriodGenerator z,v] j))
  apply congrArg (η q)
  funext j
  fin_cases j
  · exact hback.symm
  · rfl

end CannasHarness.Chapter28OriginalWeightedTransport
