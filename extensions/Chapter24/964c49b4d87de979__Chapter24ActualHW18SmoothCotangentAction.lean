import CannasHarness.Chapter24ActualHW18AxialCotangentAction

/-! The actual axial cotangent lift is jointly smooth in the actual
circle and cotangent variables. The local linear map is the genuine
derivative of the inverse rotation, in the corresponding two charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Bundle Function Filter
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance smoothLiftSphereFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "I" => 𝓡 2
local notation "IC" => 𝓡 1
local notation "JV" => 𝓘(ℝ,Model →L[ℝ] Model)
local notation "JD" => 𝓘(ℝ,DualModel)
local notation "Param" => Circle × Phase
local notation "IP" => ModelWithCorners.prod (𝓡 1) PhaseI

set_option maxHeartbeats 1200000 in
theorem cotangentTurn_joint_smooth :
    ContMDiff IP PhaseI ∞ (fun z : Param => cotangentTurn z.1 z.2) := by
  intro z₀
  let b : Param → Sphere := fun z => sphereTurn z.1 z.2.proj
  let c : Param → Sphere := fun z => z.2.proj
  let f : Param → Sphere → Sphere := fun z x => sphereTurn z.1⁻¹ x
  let d : Param → Model →L[ℝ] Model := fun z => sphereTurnDerivative z.1⁻¹ (b z)
  let D := inTangentCoordinates I I b c d z₀
  let ξ : Param → DualModel := fun z => ContinuousLinearMap.inCoordinates
    Model (TangentSpace I) ℝ (Bundle.Trivial Sphere ℝ) (c z₀) (c z) (c z₀) (c z) z.2.snd
  have hG : ContMDiff IP IC ∞ (fun z : Param => z.1) := contMDiff_fst
  have hP : ContMDiff IP PhaseI ∞ (fun z : Param => z.2) := contMDiff_snd
  have hC : ContMDiff IP I ∞ c := actualPhaseProjection_smooth.comp hP
  have hB : ContMDiff IP I ∞ b := sphereTurn_joint_smooth.comp (hG.prodMk hC)
  have hInv : ContMDiff ((IP).prod I) IC ∞ (fun z : Param × Sphere => z.1.1⁻¹) :=
    (contMDiff_inv (𝓡 1) ∞).comp (hG.comp contMDiff_fst)
  have hF : ContMDiff ((IP).prod I) I ∞ (Function.uncurry f) :=
    sphereTurn_joint_smooth.comp (hInv.prodMk contMDiff_snd)
  have hbase : (fun z => f z (b z)) = c := funext fun z => sphereTurn_inv_apply z.1 z.2.proj
  have hD : ContMDiffAt IP JV ∞ D z₀ := by
    have h := (hF.contMDiffAt (x := (z₀,b z₀))).mfderiv f b hB.contMDiffAt (by simp)
    rw [hbase] at h
    exact h
  have hξ : ContMDiffAt IP JD ∞ ξ z₀ :=
    ((contMDiffAt_hom_bundle (fun z : Param => z.2)).mp hP.contMDiffAt).2
  apply (contMDiffAt_hom_bundle (fun z : Param => cotangentTurn z.1 z.2)).mpr
  refine ⟨hB.contMDiffAt,?_⟩
  refine (hξ.clm_comp hD).congr_of_eventuallyEq ?_
  let e := trivializationAt Model (TangentSpace I) (c z₀)
  have he : ∀ᶠ z : Param in 𝓝 z₀, c z ∈ e.baseSet :=
    (hC.contMDiffAt (x := z₀)).continuousAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
  filter_upwards [he] with z hz
  symm
  change (ξ z).comp (D z) = _
  apply ContinuousLinearMap.ext
  intro u
  let A : Model →L[ℝ] Model :=
    (trivializationAt Model (TangentSpace I) (b z₀)).symmL ℝ (b z)
  let w : Model := d z (A u)
  change (Bundle.Trivial.trivialization Sphere ℝ).continuousLinearMapAt ℝ (c z)
      (z.2.snd (e.symmL ℝ (c z) (e.continuousLinearMapAt ℝ (c z) w))) =
    (Bundle.Trivial.trivialization Sphere ℝ).continuousLinearMapAt ℝ (b z) (z.2.snd w)
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization,
    Bundle.Trivial.continuousLinearMapAt_trivialization,e.symmL_continuousLinearMapAt hz]

#print axioms cotangentTurn_joint_smooth
end CannasHarness.Smooth.Ch24HW18
