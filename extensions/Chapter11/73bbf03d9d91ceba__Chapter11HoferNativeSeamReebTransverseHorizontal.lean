import CannasHarness.Chapter11HoferNativeActualSeamFillingTangent

/-! Separately conditional horizontal positivity. True Reeb
transversality to the actual tangent subspace and a genuinely
nonzero seam jet are needed; strict positive logistic cutoff energy
by itself is not an input or a proof of positive horizontal area. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23500000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

private theorem native_hofer_two_first_axes_zero
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : P→L[ℝ]Z)
    (hs : A domainS=0) (ht : A domainT=0) : A=0 := by
  apply ContinuousLinearMap.ext
  intro y
  have hy : y.1 • domainS+y.2 • domainT=y := by
    apply Prod.ext <;> simp [domainS,domainT]
  change A y=0
  rw [←hy,map_add,map_smul,map_smul,hs,ht,smul_zero,smul_zero,add_zero]

theorem native_hofer_transverse_actual_seam_nonzero_jet_forces_horizontal_pair_pos
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : E→L[ℝ]E)
    (u : P→M) (a : P→ℝ) (z : P) (hCR : CylindricalCRAt α R J u a z)
    (hJ : ∀ v : E,Form.eval₁ α (u z) v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) (u z) v (J v))
    (hT : fderiv ℝ a z domainT=0)
    (hNonzero : ¬(fderiv ℝ a z=0 ∧ mfderiv IP IE u z=0))
    (L : Submodule ℝ E)
    (hTan : mfderiv IP IE u z domainT∈L) (hTrans : (show E from R.atPoint (u z))∉L) :
    mfderiv IP IE u z domainS≠0 ∧
      0<Form.eval₂ (Form.exteriorDerivative α) (u z) (mfderiv IP IE u z domainS) (mfderiv IP IE u z domainT) := by
  let A := fderiv ℝ a z
  let U : P→L[ℝ]E := mfderiv IP IE u z
  let R₀ : E := R.atPoint (u z)
  obtain ⟨hαS,_,hJet⟩ := native_hofer_real_seam_CR_signed_contact_jet α R J u a z hCR hT
  have hS : U domainS≠0 := by
    intro hS₀
    have hEq : U domainT=A domainS • R₀ := by
      change U domainT=A domainS • R₀+J (U domainS) at hJet
      simpa only [hS₀,map_zero,add_zero] using hJet
    have hL : A domainS • R₀∈L := hEq ▸ hTan
    have hA₀ : A domainS=0 := by
      by_contra h
      have hMem := L.smul_mem (A domainS)⁻¹ hL
      exact hTrans (by simpa only [smul_smul,inv_mul_cancel₀ h,one_smul] using hMem)
    have hT₀ : U domainT=0 := by rw [hEq,hA₀,zero_smul]
    exact hNonzero ⟨native_hofer_two_first_axes_zero A hA₀ hT,native_hofer_two_first_axes_zero U hS₀ hT₀⟩
  refine ⟨hS,?_⟩
  have hπ : reebProjection α R (u z) (U domainS)=U domainS := by
    rw [reebProjection_apply,show Form.eval₁ α (u z) (U domainS)=0 from hαS,zero_smul,sub_zero]
  have hHT : reebProjection α R (u z) (U domainT)=J (reebProjection α R (u z) (U domainS)) := hCR.horizontal_t
  change 0<Form.eval₂ (Form.exteriorDerivative α) (u z) (U domainS) (U domainT)
  rw [exterior_eq_on_reeb_projected_pair α R hR (u z),hHT,hπ]
  exact hJ _ hαS hS

theorem native_hofer_C1_unit_cutoff_is_literal_native_horizontal_pair
    (α : Form E M 1) (hα : α.IsSmooth) (u₀ : W→M) (a₀ : W→ℝ)
    {T : Set W} (hT : IsOpen T) (hu₀ : ContMDiffOn IW IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (g : P→W) (z : P) (hg : DifferentiableAt ℝ g z) (hz : g z∈T) :
    nativeHoferC1TargetPullbackDensity α u₀ a₀ g unitHoferCutoff z=
      Form.eval₂ (Form.pullback (E:=P) (u₀∘g) (Form.exteriorDerivative α)) z domainS domainT := by
  rw [native_hofer_C1_target_pullback_is_original_jet α hα u₀ a₀ hT hu₀ ha₀ g unitHoferCutoff z hg hz]
  have hD : deriv unitHoferCutoff.toFun ((a₀∘g) z)=0 := by simp [unitHoferCutoff]
  have hOne : unitHoferCutoff.toFun ((a₀∘g) z)=1 := rfl
  unfold nativeBubbleCutoffJet
  rw [hD,hOne,zero_mul,one_mul,zero_add]
  let D : P→L[ℝ]E := mfderiv IP IE (u₀∘g) z
  change Form.exteriorDerivative α ((u₀∘g) z) ![D domainS,D domainT]=
    Form.exteriorDerivative α ((u₀∘g) z) (fun i=>D (![domainS,domainT] i))
  congr 1
  funext w
  fin_cases w <;> rfl

theorem native_hofer_C1_positive_actual_horizontal_pair_at_seam_gives_strict_left_integral
    (α : Form E M 1) (hα : α.IsSmooth) (u₀ : W→M) (a₀ : W→ℝ)
    {T : Set W} (hT : IsOpen T) (hu₀ : ContMDiffOn IW IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (g : P→W) {V : Set P} (hV : IsOpen V) (hg : ContDiffOn ℝ 1 g V) (hG : MapsTo g V T)
    (z : P) (hz : z∈V) (hzero : z.1=0)
    (hp : 0<Form.eval₂ (Form.pullback (E:=P) (u₀∘g) (Form.exteriorDerivative α)) z domainS domainT) :
    let H := fun y=>Form.eval₂ (Form.pullback (E:=P) (u₀∘g) (Form.exteriorDerivative α)) y domainS domainT
    ∀ δ>0,let A := (V∩nativeHoferCROpenLeft)∩ball z δ
      (∃ y∈A,0<H y) ∧ 0<∫⁻ y in A,ENNReal.ofReal (H y) ∂volume := by
  let d := nativeHoferC1TargetPullbackDensity α u₀ a₀ g unitHoferCutoff
  let H := fun y=>Form.eval₂ (Form.pullback (E:=P) (u₀∘g) (Form.exteriorDerivative α)) y domainS domainT
  have hEq (y : P) (hy : y∈V) : d y=H y :=
    native_hofer_C1_unit_cutoff_is_literal_native_horizontal_pair α hα u₀ a₀ hT hu₀ ha₀ g y
      (((hg y hy).contDiffAt (hV.mem_nhds hy)).differentiableAt one_ne_zero) (hG hy)
  have hPos : 0<d z := by rw [hEq z hz]; exact hp
  have hd : ContinuousAt d z := ((native_hofer_C1_cutoff_density_continuousOn α hα u₀ a₀ hT hu₀ ha₀ g
    hV hg hG unitHoferCutoff) z hz).continuousAt (hV.mem_nhds hz)
  have hCL : z∈closure nativeHoferCROpenLeft := native_hofer_CR_closure_open_left.symm ▸ hzero.le
  dsimp only
  intro δ hδ
  let A := (V∩nativeHoferCROpenLeft)∩ball z δ
  have ha : IsOpen A := (hV.inter native_hofer_CR_open_left_isOpen).inter isOpen_ball
  have hAV : A⊆V := fun _ h=>h.1.1
  have hN : (V∩ball z δ)∩d⁻¹' Ioi 0∈𝓝 z :=
    inter_mem (inter_mem (hV.mem_nhds hz) (ball_mem_nhds z hδ)) (hd.preimage_mem_nhds (Ioi_mem_nhds hPos))
  obtain ⟨w,⟨⟨hw,hwd⟩,hwPos⟩,hwL⟩ := mem_closure_iff_nhds.mp hCL _ hN
  have hwA : w∈A := ⟨⟨hw,hwL⟩,hwd⟩
  have hwD : 0<d w := hwPos
  have hI := native_hofer_C1_true_cutoff_positive_local_lintegral α hα u₀ a₀ hT hu₀ ha₀ g ha
    (hg.mono hAV) (hG.mono_left hAV) w hwA unitHoferCutoff hwD
  have hL : (∫⁻ y in A,ENNReal.ofReal (d y) ∂volume)=(∫⁻ y in A,ENNReal.ofReal (H y) ∂volume) :=
    setLIntegral_congr_fun ha.measurableSet (fun y hy=>congrArg ENNReal.ofReal (hEq y (hAV hy)))
  have hwH : 0<H w := by rw [←hEq w hw]; exact hwD
  exact ⟨⟨w,hwA,hwH⟩,hI.trans_eq hL⟩

#print axioms native_hofer_transverse_actual_seam_nonzero_jet_forces_horizontal_pair_pos
#print axioms native_hofer_C1_unit_cutoff_is_literal_native_horizontal_pair
#print axioms native_hofer_C1_positive_actual_horizontal_pair_at_seam_gives_strict_left_integral
end CannasHarness.Smooth.Ch11HoferNativeBoundary
