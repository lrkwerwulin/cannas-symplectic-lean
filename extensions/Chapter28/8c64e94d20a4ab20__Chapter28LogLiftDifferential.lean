import CannasHarness.Chapter28SmoothGaugeLogLift
import CannasHarness.Chapter28MomentGaugeLaw

/-! Exact native Maurer differential of an ACTUAL local logarithmic lift,
including its fixed group translation. No derivative is assigned by fiat. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28LogLiftDifferential
open CannasHarness.Chapter28CalibratedExponential
open CannasHarness.Chapter28MomentProductDifferential
open CannasHarness.Chapter28MomentGaugeLaw
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "IG" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,D →L[ℝ] ℝ)

/-- The ACTUAL native Maurer differential is invariant under fixed right
translation, proved by the actual native chain rule. -/
theorem groupLog_right_multiply (a g : G) (v : D) :
    groupLog (g*a) (rightDifferential a g v) = groupLog g v := by
  let f : G → G := fun h ↦ h*a
  let k : G → G := fun h ↦ h*(g*a)⁻¹
  have hf : MDifferentiable IG IG f :=
    (show ContMDiff IG IG ∞ f from contMDiff_id.mul contMDiff_const).mdifferentiable (by simp)
  have hk : MDifferentiable IG IG k :=
    (show ContMDiff IG IG ∞ k from contMDiff_id.mul contMDiff_const).mdifferentiable (by simp)
  have he : k ∘ f = (fun h : G ↦ h*g⁻¹) := by
    funext h
    simp [k,f,mul_inv_rev,mul_assoc]
  have hc := mfderiv_comp (f := f) (g := k) g (hk _) (hf _)
  have H := congrArg (fun T : D →L[ℝ] D ↦ T v) hc
  change (show D →L[ℝ] D from mfderiv IG IG (k ∘ f) g) v =
    rightDifferential (g*a)⁻¹ (g*a) (rightDifferential a g v) at H
  rw [he] at H
  exact H.symm

/-- The local logarithm's ACTUAL Frechet derivative equals the ACTUAL
native logarithmic gauge derivative, with the fixed central phase retained. -/
theorem logLift_gaugeLog (e : CalibratedExponential D G)
    (h : (D →L[ℝ] ℝ) → G) (k : (D →L[ℝ] ℝ) → D) (a : G)
    {U : Set (D →L[ℝ] ℝ)} (hU : IsOpen U) (hk : ContDiffOn ℝ ∞ k U)
    (he : ∀ η ∈ U, h η = e.exp (k η) * a)
    {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ U) (α : D →L[ℝ] ℝ) :
    gaugeLog h ξ α = fderiv ℝ k ξ α := by
  have hkAt : DifferentiableAt ℝ k ξ :=
    ((hk ξ hξ).contDiffAt (hU.mem_nhds hξ)).differentiableAt (by simp)
  have hExpK : MDifferentiableAt IB IG (e.exp ∘ k) ξ :=
    (e.smooth.mdifferentiableAt (by simp)).comp ξ hkAt.mdifferentiableAt
  have hE : (show (D →L[ℝ] ℝ) →L[ℝ] D from mfderiv IB IG (e.exp ∘ k) ξ) =
      (exponentialDifferential e (k ξ)).comp (fderiv ℝ k ξ) := by
    have H := mfderiv_comp (f := k) (g := e.exp) ξ
      (e.smooth.mdifferentiableAt (by simp)) hkAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at H
    exact H
  let f : G → G := fun g ↦ g*a
  let q : (D →L[ℝ] ℝ) → G := fun η ↦ e.exp (k η)*a
  have hf : MDifferentiable IG IG f :=
    (show ContMDiff IG IG ∞ f from contMDiff_id.mul contMDiff_const).mdifferentiable (by simp)
  have hQ : (show (D →L[ℝ] ℝ) →L[ℝ] D from mfderiv IB IG q ξ) =
      (rightDifferential a (e.exp (k ξ))).comp
        ((exponentialDifferential e (k ξ)).comp (fderiv ℝ k ξ)) := by
    have H := mfderiv_comp (f := e.exp ∘ k) (g := f) ξ (hf _) hExpK
    change (show (D →L[ℝ] ℝ) →L[ℝ] D from mfderiv IB IG q ξ) =
      (rightDifferential a (e.exp (k ξ))).comp
        (show (D →L[ℝ] ℝ) →L[ℝ] D from mfderiv IB IG (e.exp ∘ k) ξ) at H
    rw [hE] at H
    exact H
  have hevent : h =ᶠ[nhds ξ] q := Filter.eventuallyEq_of_mem (hU.mem_nhds hξ) he
  have hdh := hevent.mfderiv_eq (I := IB) (I' := IG)
  change groupLog (h ξ) ((show (D →L[ℝ] ℝ) →L[ℝ] D from mfderiv IB IG h ξ) α) = _
  rw [he ξ hξ,hdh,hQ]
  change groupLog (e.exp (k ξ)*a)
    (rightDifferential a (e.exp (k ξ)) (exponentialDifferential e (k ξ) (fderiv ℝ k ξ α))) = _
  rw [groupLog_right_multiply]
  exact exponential_groupLog e _ _

end CannasHarness.Chapter28LogLiftDifferential
