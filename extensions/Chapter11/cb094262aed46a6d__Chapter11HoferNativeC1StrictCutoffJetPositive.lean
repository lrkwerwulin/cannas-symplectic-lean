import CannasHarness.Chapter11HoferNativeC1NonzeroTrueLeftJet

/-! Positivity of the original signed first-jet cutoff density with
strictly tame contact planes, and its genuine C¹ pullback and local
volume integral. The longitudinal energy term is retained, so this
does not assert strictly positive horizontal dα area. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21600000
set_option synthInstance.maxHeartbeats 1300000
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

private theorem native_chart_two_ordered_axes_determine_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : P→L[ℝ]V)
    (hS : L domainS=0) (hT : L domainT=0) : L=0 := by
  apply ContinuousLinearMap.ext
  intro z
  have h : z.1 • domainS + z.2 • domainT=z := by
    apply Prod.ext <;> simp [domainS,domainT]
  change L z=0
  rw [←h,map_add,map_smul,map_smul,hS,hT,smul_zero,smul_zero,add_zero]

theorem native_bubble_strict_cutoff_jet_positive_if_nonzero_original_first_jets
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : E→L[ℝ]E) (u : P→M) (a : P→ℝ) (c : AdmissibleHoferCutoff) (z : P)
    (hCR : CylindricalCRAt α R J u a z)
    (hc : 0<c.toFun (a z)) (hd : 0<deriv c.toFun (a z))
    (hJ : ∀ v : E,Form.eval₁ α (u z) v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) (u z) v (J v))
    (hNZ : ¬(fderiv ℝ a z=0 ∧ mfderiv IP IE u z=0)) :
    0<nativeBubbleCutoffJet α u a c z := by
  let D : P→L[ℝ]E := mfderiv IP IE u z
  let X := fderiv ℝ a z domainS
  let Y := fderiv ℝ a z domainT
  let π := reebProjection α R (u z)
  let v := π (D domainS)
  let B := Form.eval₂ (Form.exteriorDerivative α) (u z) v (J v)
  have hvα : Form.eval₁ α (u z) v=0 := reebProjection_in_contact_plane α R hR _ _
  have hB : 0≤B := by
    by_cases hV : v=0
    · have hB' : B=0 := by
        change Form.eval₂ (Form.exteriorDerivative α) (u z) v (J v)=0
        rw [hV]
        let T : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α (u z)
        change T ![0,J 0]=0
        exact T.map_coord_zero 0 (show (![0,J 0] : Fin 2→E) 0=0 from rfl)
      exact hB'.ge
    · exact (hJ v hvα hV).le
  have hs : Form.eval₁ α (u z) (D domainS)= -Y := by
    change Form.eval₁ α (u z) (mfderiv IP IE u z domainS)= -fderiv ℝ a z domainT
    rw [hCR.real_t,neg_neg]
  have hID : nativeBubbleCutoffJet α u a c z=deriv c.toFun (a z)*(X^2+Y^2)+c.toFun (a z)*B := by
    unfold nativeBubbleCutoffJet
    rw [←hCR.real_s,show Form.eval₁ α (u z) (mfderiv IP IE u z domainS)= -Y from hs,
      exterior_eq_on_reeb_projected_pair α R hR (u z),hCR.horizontal_t]
    change deriv c.toFun (a z)*(X*X-Y*(-Y))+c.toFun (a z)*B=_
    ring
  rw [hID]
  have hA' : 0≤deriv c.toFun (a z)*(X^2+Y^2) := mul_nonneg hd.le (add_nonneg (sq_nonneg X) (sq_nonneg Y))
  have hB'' : 0≤c.toFun (a z)*B := mul_nonneg hc.le hB
  apply lt_of_le_of_ne (add_nonneg hA' hB'')
  intro he
  have hA0 : deriv c.toFun (a z)*(X^2+Y^2)=0 := by linarith
  have hB0 : c.toFun (a z)*B=0 := by linarith
  have hsum : X^2+Y^2=0 := (mul_eq_zero.mp hA0).resolve_left hd.ne'
  have hx : X=0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg Y]) (sq_nonneg X))
  have hy : Y=0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg X]) (sq_nonneg Y))
  have hQ0 : B=0 := (mul_eq_zero.mp hB0).resolve_left hc.ne'
  have hv : v=0 := by
    by_contra h
    exact (hJ v hvα h).ne' hQ0
  have hαT : Form.eval₁ α (u z) (D domainT)=0 := hCR.real_s.symm.trans hx
  have hαS : Form.eval₁ α (u z) (D domainS)=0 := hs.trans (by rw [hy,neg_zero])
  have hDS : D domainS=0 := by
    have hP : π (D domainS)=D domainS := by
      unfold π
      rw [reebProjection_apply,hαS,zero_smul,sub_zero]
    exact hP.symm.trans hv
  have hPT : π (D domainT)=0 := by
    have he' : π (D domainT)=J v := hCR.horizontal_t
    rw [he',hv,map_zero]
  have hDT : D domainT=0 := by
    have hP : π (D domainT)=D domainT := by
      unfold π
      rw [reebProjection_apply,hαT,zero_smul,sub_zero]
    exact hP.symm.trans hPT
  exact hNZ ⟨native_chart_two_ordered_axes_determine_zero _ hx hy,
    native_chart_two_ordered_axes_determine_zero D hDS hDT⟩

theorem native_hofer_C1_strict_cutoff_true_density_positive_at_nonzero_original_jets
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E) (u₀ : W→M) (a₀ : W→ℝ) {T : Set W} (hT : IsOpen T)
    (hu₀ : ContMDiffOn IW IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (g : P→W) (z : P) (hg : DifferentiableAt ℝ g z) (hz : g z∈T)
    (hCR : CylindricalCRAt α R (J ((u₀∘g) z)) (u₀∘g) (a₀∘g) z)
    (hJ : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hNZ : ¬(fderiv ℝ (a₀∘g) z=0 ∧ mfderiv IP IE (u₀∘g) z=0)) :
    0<nativeHoferC1TargetPullbackDensity α u₀ a₀ g strictHoferCutoff z := by
  rw [native_hofer_C1_target_pullback_is_original_jet α hα u₀ a₀ hT hu₀ ha₀ g strictHoferCutoff z hg hz]
  obtain ⟨hc,hd⟩ := strictHoferCutoff_strict ((a₀∘g) z)
  exact native_bubble_strict_cutoff_jet_positive_if_nonzero_original_first_jets α R hR
    (J ((u₀∘g) z)) (u₀∘g) (a₀∘g) strictHoferCutoff z hCR hc hd (hJ _) hNZ

theorem native_hofer_C1_true_cutoff_positive_local_lintegral
    (α : Form E M 1) (hα : α.IsSmooth) (u₀ : W→M) (a₀ : W→ℝ) {T : Set W} (hT : IsOpen T)
    (hu₀ : ContMDiffOn IW IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (g : P→W) {U : Set P} (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U) (hG : MapsTo g U T)
    (z : P) (hz : z∈U) (c : AdmissibleHoferCutoff)
    (hp : 0<nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z) :
    0<∫⁻ w in U,ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ g c w) ∂volume := by
  let f := nativeHoferC1TargetPullbackDensity α u₀ a₀ g c
  let l := f z/2
  have h₀ : 0<l := half_pos hp
  have h₁ : l<f z := half_lt_self hp
  have hc : ContinuousAt f z := ((native_hofer_C1_cutoff_density_continuousOn α hα u₀ a₀ hT hu₀ ha₀ g hU hg hG c)
    z hz).continuousAt (hU.mem_nhds hz)
  have hN : U∩f⁻¹' Ioi l∈𝓝 z := inter_mem (hU.mem_nhds hz) (hc.preimage_mem_nhds (Ioi_mem_nhds h₁))
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp hN
  have hvol : 0<(volume : Measure P) (ball z ε) :=
    isOpen_ball.measure_pos _ ⟨z,mem_ball_self hε⟩
  have hL : (∫⁻ w in ball z ε,ENNReal.ofReal l ∂volume)≤∫⁻ w in ball z ε,ENNReal.ofReal (f w) ∂volume :=
    setLIntegral_mono' isOpen_ball.measurableSet (fun w hw=>ENNReal.ofReal_le_ofReal (show l<f w from (hB hw).2).le)
  rw [setLIntegral_const] at hL
  have hPos := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h₀).ne' hvol.ne'
  exact (hPos.trans_le hL).trans_le (lintegral_mono_set (fun _ hw=>(hB hw).1))

#print axioms native_bubble_strict_cutoff_jet_positive_if_nonzero_original_first_jets
#print axioms native_hofer_C1_strict_cutoff_true_density_positive_at_nonzero_original_jets
#print axioms native_hofer_C1_true_cutoff_positive_local_lintegral
end CannasHarness.Smooth.Ch11HoferNativeBoundary
