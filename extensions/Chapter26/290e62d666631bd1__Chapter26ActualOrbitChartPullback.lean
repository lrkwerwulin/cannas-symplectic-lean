import CannasHarness.Chapter16LocalExteriorCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Point-local differentiability and closedness of the actual pullback
from a native manifold to the model of the action product. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch26OrbitDescent
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- The actual native pullback, as an alternating-map-valued function
on the open model, is differentiable at the specified point. -/
theorem ch26_model_pullback_differentiable_at {k : ℕ}
    (A : Form E M k) (hA : A.IsSmooth) (f : F → M) {U : Set F}
    (hU : IsOpen U) (hf : ContMDiffOn IF IE ∞ f U) {x : F} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun z : F => (show F [⋀^Fin k]→L[ℝ] ℝ from Form.pullback (E := F) f A z)) x := by
  let c := chartAt E (f x)
  let V := U ∩ f ⁻¹' c.source
  let l : F → E := c ∘ f
  let a := Form.inChart A (f x)
  have hfx : f x ∈ c.source := mem_chart_source E (f x)
  have hVx : x ∈ V := ⟨hx,hfx⟩
  have hpre : f ⁻¹' c.source ∈ 𝓝 x :=
    ((hf x hx).contMDiffAt (hU.mem_nhds hx)).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hfx)
  have hV : V ∈ 𝓝 x := Filter.inter_mem (hU.mem_nhds hx) hpre
  have hc : ContMDiffOn IE IE ∞ c c.source := contMDiffOn_chart
  have hci : ContMDiffOn IE IE ∞ c.symm c.target := contMDiffOn_chart_symm
  have hl : ContMDiffOn IF IE ∞ l V :=
    hc.comp (hf.mono inter_subset_left) (fun _ hp => hp.2)
  have hl' : ContDiffAt ℝ ∞ l x := ((hl x hVx).contMDiffAt hV).contDiffAt
  have ha : DifferentiableAt ℝ a (l x) := ((hA (f x) _ (c.map_source hfx)).contDiffAt
    (c.open_target.mem_nhds (c.map_source hfx))).differentiableAt (by simp)
  have hdl : DifferentiableAt ℝ (fderiv ℝ l) x :=
    (hl'.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (fun z => (a (l z)).compContinuousLinearMap (fderiv ℝ l z)) x :=
    (ha.comp x (hl'.differentiableAt (by simp))).continuousAlternatingMapCompContinuousLinearMap hdl
  apply hh.congr_of_eventuallyEq
  filter_upwards [hV] with z hz
  have hfat := (hf z hz.1).contMDiffAt (hU.mem_nhds hz.1)
  have hcat := (hc (f z) hz.2).contMDiffAt (c.open_source.mem_nhds hz.2)
  have hlat := hcat.comp z hfat
  have hciat := (hci (l z) (c.map_source hz.2)).contMDiffAt (c.open_target.mem_nhds (c.map_source hz.2))
  have he : c.symm ∘ l =ᶠ[𝓝 z] f := by
    filter_upwards [hfat.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hz.2)] with v hv
    exact c.left_inv hv
  have hder := he.mfderiv_eq (I := IF) (I' := IE)
  rw [mfderiv_comp z (hciat.mdifferentiableAt (by simp))
    (hlat.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hder
  have hval : c.symm (l z) = f z := c.left_inv hz.2
  apply ContinuousAlternatingMap.ext
  intro v
  symm
  change (A (c.symm (l z))) (fun i => mfderiv IE IE c.symm (l z) (fderiv ℝ l z (v i))) =
    (A (f z)) (fun i => mfderiv IF IE f z (v i))
  exact congrArg₂ (fun p : M => fun vs : Fin k → E => A p vs) hval
    (congrArg (fun L : F →L[ℝ] E => fun i => L (v i)) hder)

/-- Pulling back an original closed form to the genuine open model
preserves the actual exterior zero, not only formal closedness. -/
theorem ch26_model_pullback_extDeriv_zero {k : ℕ}
    (A : Form E M k) (hA : A.IsSmooth) (hc : A.IsClosed) (f : F → M) {U : Set F}
    (hU : IsOpen U) (hf : ContMDiffOn IF IE ∞ f U) {x : F} (hx : x ∈ U) :
    extDeriv (Form.pullback (E := F) f A) x = 0 := by
  rw [← Ch16LocalExteriorCalculus.exteriorDerivative_model]
  rw [Ch16LocalExteriorCalculus.exteriorDerivative_pullback_onOpen f hU hf A hA x hx]
  have hz : A.exteriorDerivative (f x) = 0 := by
    change (extDerivWithin (Form.inChart A (f x)) (chartAt E (f x)).target (chartAt E (f x) (f x))).compContinuousLinearMap
      (mfderiv IE IE (chartAt E (f x)) (f x)) = 0
    rw [hc _ _ ((chartAt E (f x)).map_source (mem_chart_source E (f x)))]
    ext v
    rfl
  rw [hz]
  ext v
  rfl

#print axioms ch26_model_pullback_differentiable_at
#print axioms ch26_model_pullback_extDeriv_zero
end CannasHarness.Smooth.Ch26OrbitDescent
