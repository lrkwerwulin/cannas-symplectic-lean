import CannasHarness.Chapter11HoferNativeC1ActualOriginalCRAtSeam

/-! The actual seam tangent is e_t=(0,1), and e_s=(1,0) is
the positive coordinate normal. Differentiate the true fixed height
along the real seam, then use the original signed cylindrical
equations to recover the normal contact jet and tangent decomposition. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 850000
noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

theorem native_hofer_fixed_actual_seam_height_tangential_derivative_zero
    (a : P→ℝ) (height : ℝ) {V : Set P} (hV : IsOpen V)
    (z : P) (hz : z∈V) (hz₀ : z.1=0)
    (ha : DifferentiableAt ℝ a z) (hFixed : ∀ w∈V,w.1=0→a w=height) :
    fderiv ℝ a z domainT=0 := by
  let e : ℝ→L[ℝ]P := (ContinuousLinearMap.id ℝ ℝ).smulRight domainT
  let γ : ℝ→P := fun t=>z+e t
  have hγ₀ : γ 0=z := by simp [γ]
  have hγ : Continuous γ := continuous_const.add e.continuous
  have hV₀ : V∈𝓝 (γ 0) := by rw [hγ₀]; exact hV.mem_nhds hz
  have hN : ∀ᶠ t in 𝓝 (0:ℝ),γ t∈V := hγ.continuousAt.tendsto.eventually hV₀
  have hReal (t : ℝ) : (γ t).1=0 := by
    change (z+e t).1=0
    unfold e
    rw [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply]
    change z.1+t*(0:ℝ)=0
    rw [mul_zero,add_zero,hz₀]
  have hEq : a∘γ =ᶠ[𝓝 (0:ℝ)] (fun _ : ℝ=>height) :=
    hN.mono (fun t ht=>hFixed (γ t) ht (hReal t))
  have hA : HasFDerivAt a (fderiv ℝ a z) (γ 0) := hγ₀.symm ▸ ha.hasFDerivAt
  have hD : HasFDerivAt γ e (0:ℝ) := e.hasFDerivAt.const_add z
  have hJet := (hA.comp 0 hD).fderiv
  rw [hEq.fderiv_eq,fderiv_const_apply] at hJet
  have hOne := congrArg (fun L : ℝ→L[ℝ]ℝ=>L 1) hJet.symm
  simpa only [ContinuousLinearMap.comp_apply,zero_apply,e,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply,one_smul] using hOne

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem native_hofer_real_seam_CR_signed_contact_jet
    (α : Form E M 1) (R : SmoothVectorField E M) (J : E→L[ℝ]E)
    (u : P→M) (a : P→ℝ) (z : P)
    (hCR : CylindricalCRAt α R J u a z) (ht : fderiv ℝ a z domainT=0) :
    Form.eval₁ α (u z) (mfderiv IP IE u z domainS)=0 ∧
    fderiv ℝ a z domainS=Form.eval₁ α (u z) (mfderiv IP IE u z domainT) ∧
    mfderiv IP IE u z domainT=
      (fderiv ℝ a z domainS) • (show E from R.atPoint (u z))+J (mfderiv IP IE u z domainS) := by
  let D : P→L[ℝ]E := mfderiv IP IE u z
  have hs : Form.eval₁ α (u z) (D domainS)=0 := neg_eq_zero.mp (hCR.real_t.symm.trans ht)
  have hsP : reebProjection α R (u z) (D domainS)=D domainS := by
    rw [reebProjection_apply,hs,zero_smul,sub_zero]
  have hST : Form.eval₁ α (u z) (D domainT)=fderiv ℝ a z domainS := hCR.real_s.symm
  have htP : reebProjection α R (u z) (D domainT)=D domainT-(fderiv ℝ a z domainS) • (show E from R.atPoint (u z)) := by
    rw [reebProjection_apply,hST]
  have hH : reebProjection α R (u z) (D domainT)=J (reebProjection α R (u z) (D domainS)) :=
    hCR.horizontal_t
  rw [htP,hsP] at hH
  exact ⟨hs,hCR.real_s,(sub_eq_iff_eq_add.mp hH).trans (add_comm _ _)⟩

#print axioms native_hofer_fixed_actual_seam_height_tangential_derivative_zero
#print axioms native_hofer_real_seam_CR_signed_contact_jet
end CannasHarness.Smooth.Ch11HoferNativeBoundary
