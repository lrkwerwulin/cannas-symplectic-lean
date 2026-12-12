import CannasHarness.Chapter06AlternatingPullbackSmooth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27ActualPullback
open Ch06AlternatingPullbackSmooth
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- An original native smooth form pulled back by an actual smooth map
from a genuine open model domain has native C-infinity coefficient map
at every point of that domain. All coordinate changes and both native
chain-rule factors are proved; no smoothness of the pullback is an input. -/
theorem actual_local_pullback_contDiffAt {k : ℕ} (A : Form E M k)
    (hA : Form.IsSmooth A) (f : F → M) {T : Set F} (hT : IsOpen T)
    (hf : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f T) (x : F) (hx : x ∈ T) :
    ContDiffAt ℝ ∞ (fun y : F => (show F [⋀^Fin k]→L[ℝ] ℝ from Form.pullback (E := F) f A y)) x := by
  let p := f x
  let c := chartAt E p
  let U := T ∩ f ⁻¹' c.source
  let C : F → E := c ∘ f
  have hU : IsOpen U := hf.continuousOn.isOpen_inter_preimage hT c.open_source
  have hxU : x ∈ U := ⟨hx,mem_chart_source E p⟩
  have hF : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f U := hf.mono inter_subset_left
  have hC : ContDiffOn ℝ ∞ C U :=
    ((contMDiffOn_chart (I := 𝓘(ℝ,E)) (x := p)).comp hF (fun y hy => hy.2)).contDiffOn
  have hCoeff : ContDiffOn ℝ ∞ (fun y => Form.inChart A p (C y)) U :=
    (hA p).comp hC (fun y hy => c.map_source hy.2)
  have hDC : ContDiffOn ℝ ∞ (fderiv ℝ C) U := by
    have h := hC.fderivWithin hU.uniqueDiffOn (by rw [ENat.coe_top_add_one])
    exact h.congr (fun y hy => (fderivWithin_of_mem_nhds (hU.mem_nhds hy)).symm)
  have hS := tensor_pullback_smoothOn k (fun y => Form.inChart A p (C y))
    (fderiv ℝ C) hCoeff hDC
  have hEq (y : F) (hy : y ∈ U) :
      (Form.inChart A p (C y)).compContinuousLinearMap (fderiv ℝ C y) = (show F [⋀^Fin k]→L[ℝ] ℝ from Form.pullback (E := F) f A y) := by
    let L : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) f y
    let B : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c (f y)
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm (c (f y))
    have hc := mdifferentiable_chart (I := 𝓘(ℝ,E)) p
    have hdf := mfderiv_comp y (hc.mdifferentiableAt hy.2)
      (((hf y hy.1).contMDiffAt (hT.mem_nhds hy.1)).mdifferentiableAt (by simp))
    have hdf' : fderiv ℝ C y = B.comp L := by
      rw [← mfderiv_eq_fderiv]
      exact hdf
    have hInv : D.comp B = ContinuousLinearMap.id ℝ E := hc.symm_comp_deriv hy.2
    have hp : c.symm (C y) = f y := c.left_inv hy.2
    have hAp : (show E [⋀^Fin k]→L[ℝ] ℝ from A (c.symm (C y))) = A (f y) :=
      congrArg (fun q : M => (show E [⋀^Fin k]→L[ℝ] ℝ from A q)) hp
    apply ContinuousAlternatingMap.ext
    intro vs
    change (show E [⋀^Fin k]→L[ℝ] ℝ from A (c.symm (C y)))
      (fun i => D (fderiv ℝ C y (vs i))) = A (f y) (fun i => L (vs i))
    rw [hAp]
    apply congrArg (A (f y))
    funext i
    rw [hdf']
    exact congrArg (fun K : E →L[ℝ] E => K (L (vs i))) hInv
  exact (hS.congr (fun y hy => (hEq y hy).symm)).contDiffAt (hU.mem_nhds hxU)

#print axioms actual_local_pullback_contDiffAt
end CannasHarness.Smooth.Ch27ActualPullback
