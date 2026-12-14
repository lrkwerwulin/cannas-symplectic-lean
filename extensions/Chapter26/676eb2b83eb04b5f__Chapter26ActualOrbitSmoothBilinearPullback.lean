import CannasHarness.Chapter22ActualHW17SmoothTwoFormFrame
import CannasHarness.Chapter26ActualOrbitCartanProduct
import CannasHarness.Chapter26ActualOrbitChartPullback

/-! The true smoothly varying pulled-back orbit coefficient as one
continuous bilinear form: fixed tangent parameters in the model are
pushed through the actual manifold derivative in both slots. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch26OrbitDescent

variable {E F D M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "Bilin" => (D →L[ℝ] D →L[ℝ] ℝ)

def ch26ActualBilinearModel (A : Form E M 2) (f : F → M) (S : D →L[ℝ] F) (x : F) :
    Bilin :=
  Ch22HW17.actualPullbackRealBilin (ch26AltTwoBilinear (show E [⋀^Fin 2]→L[ℝ] ℝ from A (f x)))
    ((show F →L[ℝ] E from mfderiv IF IE f x).comp S)

omit [IsManifold IE ∞ M] in
theorem ch26_bilinear_model_eval (A : Form E M 2) (f : F → M) (S : D →L[ℝ] F) (x : F)
    (u v : D) : ch26ActualBilinearModel A f S x u v =
      Form.eval₂ A (f x) (mfderiv IF IE f x (S u)) (mfderiv IF IE f x (S v)) := by
  unfold ch26ActualBilinearModel
  rw [Ch22HW17.actualPullbackRealBilin_apply,ch26AltTwoBilinear_eval]
  rfl

theorem ch26_bilinear_model_contDiffAt (A : Form E M 2) (hA : A.IsSmooth)
    (f : F → M) (S : D →L[ℝ] F) {U : Set F} (hU : IsOpen U)
    (hf : ContMDiffOn IF IE ∞ f U) {x : F} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (ch26ActualBilinearModel A f S) x := by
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
  have ha : ContDiffAt ℝ ∞ a (l x) := (hA (f x) _ (c.map_source hfx)).contDiffAt
    (c.open_target.mem_nhds (c.map_source hfx))
  have hdl : ContDiffAt ℝ ∞ (fun z => (fderiv ℝ l z).comp S) x :=
    (hl'.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  let L : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := ch26AltTwoBilinear
  have hL : ContDiff ℝ ∞ (fun K : E [⋀^Fin 2]→L[ℝ] ℝ => L K) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [⋀^Fin 2]→L[ℝ] ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ) L
  have hval := hL.contDiffAt.comp x (ha.comp x hl')
  have hh := Ch22HW17.actualSmoothBilinTwoSlot hval hdl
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
  have hpt : c.symm (l z) = f z := c.left_inv hz.2
  ext u v
  rw [ch26_bilinear_model_eval,Ch22HW17.actualPullbackRealBilin_apply]
  change Form.eval₂ A (f z) (mfderiv IF IE f z (S u)) (mfderiv IF IE f z (S v)) =
    ch26AltTwoBilinear (a (l z)) (fderiv ℝ l z (S u)) (fderiv ℝ l z (S v))
  rw [ch26AltTwoBilinear_eval]
  change A (f z) ![mfderiv IF IE f z (S u),mfderiv IF IE f z (S v)] =
    A (c.symm (l z)) (fun i : Fin 2 => mfderiv IE IE c.symm (l z)
      (![fderiv ℝ l z (S u),fderiv ℝ l z (S v)] i))
  have hvec : (fun i : Fin 2 => mfderiv IE IE c.symm (l z)
      (![fderiv ℝ l z (S u),fderiv ℝ l z (S v)] i)) =
    ![mfderiv IE IE c.symm (l z) (fderiv ℝ l z (S u)),
      mfderiv IE IE c.symm (l z) (fderiv ℝ l z (S v))] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec]
  exact (congrArg₂ (fun p : M => fun (L : F →L[ℝ] E) => A p ![L (S u),L (S v)]) hpt hder).symm

#print axioms ch26_bilinear_model_eval
#print axioms ch26_bilinear_model_contDiffAt
end CannasHarness.Smooth.Ch26OrbitDescent
