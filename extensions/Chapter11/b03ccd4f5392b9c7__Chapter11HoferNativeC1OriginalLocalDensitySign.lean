import CannasHarness.Chapter11HoferNativeC1LocalCutoffFatou

/-! Recovery of the original cylindrical equation in the unchanged
target chart, positivity of its genuine first-order cutoff pullback,
and literal equality with the old exterior density on the smooth
original approximating curves. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1350000
noncomputable section
open Set Filter Function Manifold MeasureTheory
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
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE

theorem actual_native_hofer_C1_left_limit_lifts_original_CR
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P) {r b : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      ContMDiffOn IW IC ∞ Q Q.source)
    (g : P→W) {U : Set P} (hU : IsOpen U) (hLeft : U⊆nativeHoferCROpenLeft)
    (hg : ContDiffOn ℝ 1 g U)
    (hIm : MapsTo g U (q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (hCR : let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      ∀ z∈U,fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient C g z (fderiv ℝ g z domainS)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let u := fun z=> (Q (g z)).2
    let a := fun z=> (Q (g z)).1
    ContMDiffOn IP IE 1 u U ∧ ContDiffOn ℝ 1 a U ∧
      ∀ z∈U,CylindricalCRAt α R (J (u z)) u a z := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
  let u := fun z=>(Q (g z)).2
  let a := fun z=>(Q (g z)).1
  have hLift : ContMDiffOn IP IC 1 (Q∘g) U := (hChart.of_le (by simp)).comp hg.contMDiffOn hIm
  have hUA : ContMDiffOn IP IE 1 u U := contMDiff_snd.comp_contMDiffOn hLift
  have hAA : ContDiffOn ℝ 1 a U := (contMDiff_fst.comp_contMDiffOn hLift).contDiffOn
  refine ⟨hUA,hAA,?_⟩
  intro z hz
  have hM : (a z,u z)∈Q.target := Q.map_source (hIm hz)
  have hUD := ((hUA z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
  have hAD := ((hAA z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  apply (actual_native_hofer_smooth_aligned_chart_CR_iff α R hR J hJ anchor ι height p q u a z hUD hAD hM).mpr
  dsimp only
  let v := fun w=>Q.symm (a w,u w)
  have hN : ∀ᶠ w in 𝓝 z,w∈U := hU.mem_nhds hz
  have hEq : v =ᶠ[𝓝 z] g := hN.mono (fun w hw=>Q.left_inv (hIm hw))
  have hc : nativeHoferCRSharedReflectedCoefficient C g z=C (g z) :=
    native_hofer_variable_coefficient_left _ (show z∈nativeHoferCRClosedLeft from (show z.1<0 from hLeft hz).le)
  change fderiv ℝ v z domainT=C (v z) (fderiv ℝ v z domainS)
  rw [hEq.fderiv_eq,hEq.eq_of_nhds]
  exact hc ▸ hCR z hz

theorem native_hofer_C1_genuine_cutoff_nonnegative_on_original_CR
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (u₀ : W→M) (a₀ : W→ℝ) {T : Set W} (hT : IsOpen T)
    (hu₀ : ContMDiffOn IW IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (g : P→W) (c : AdmissibleHoferCutoff) (z : P) (hg : DifferentiableAt ℝ g z) (hz : g z∈T)
    (hCR : CylindricalCRAt α R (J ((u₀∘g) z)) (u₀∘g) (a₀∘g) z) :
    0≤nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z := by
  let u := u₀∘g
  let a := a₀∘g
  have hS : Form.eval₁ α (u z) (mfderiv IP IE u z domainS)= -fderiv ℝ a z domainT := by
    rw [hCR.real_t,neg_neg]
  have hJet := native_hofer_C1_target_pullback_is_original_jet α hα u₀ a₀ hT hu₀ ha₀ g c z hg hz
  change nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z=nativeBubbleCutoffJet α u a c z at hJet
  rw [hJet]
  unfold nativeBubbleCutoffJet
  rw [←hCR.real_s,hS,exterior_eq_on_reeb_projected_pair α R hR (u z),hCR.horizontal_t]
  have hV : Form.eval₁ α (u z) (reebProjection α R (u z) (mfderiv IP IE u z domainS))=0 :=
    reebProjection_in_contact_plane α R hR _ _
  have hA : 0≤fderiv ℝ a z domainS*fderiv ℝ a z domainS-
      fderiv ℝ a z domainT*(-fderiv ℝ a z domainT) := by
    linarith [sq_nonneg (fderiv ℝ a z domainS),sq_nonneg (fderiv ℝ a z domainT)]
  exact add_nonneg (mul_nonneg (c.deriv_nonneg _) hA) (mul_nonneg (c.lower _) (hJ _ _ hV))

theorem native_hofer_C1_cutoff_energy_eq_original_smooth_on_window
    (α : Form E M 1) (hα : α.IsSmooth) (u₀ : W→M) (a₀ : W→ℝ)
    {T : Set W} (hT : IsOpen T) (hu₀ : ContMDiffOn IW IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (g : P→W) (u : P→M) (a : P→ℝ) {U A : Set P} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 g U) (hIm : MapsTo g U T)
    (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (huEq : EqOn (u₀∘g) u U) (haEq : EqOn (a₀∘g) a U) (hA : MeasurableSet A) (hAU : A⊆U) :
    nativeHoferC1TargetPullbackEnergy α u₀ a₀ g A=actualOpenDomainHoferEnergy α u a A := by
  unfold nativeHoferC1TargetPullbackEnergy actualOpenDomainHoferEnergy
  refine iSup_congr (fun c=>?_ )
  refine setLIntegral_congr_fun hA (fun z hz=>congrArg ENNReal.ofReal ?_)
  have hz' := hAU hz
  have hN : ∀ᶠ y in 𝓝 z,y∈U := hU.mem_nhds hz'
  have hu' : u₀∘g =ᶠ[𝓝 z] u := hN.mono (fun _ hy=>huEq hy)
  have ha' : a₀∘g =ᶠ[𝓝 z] a := hN.mono (fun _ hy=>haEq hy)
  have he := native_hofer_C1_target_pullback_is_original_jet α hα u₀ a₀ hT hu₀ ha₀ g c z
    (((hg z hz').contDiffAt (hU.mem_nhds hz')).differentiableAt one_ne_zero) (hIm hz')
  have hOrig := native_bubble_cutoff_jet_is_actual α hα u a hU hu ha c z hz'
  refine he.trans (?_ : nativeBubbleCutoffJet α (u₀∘g) (a₀∘g) c z=actualHoferDensity α u a c.toFun z)
  rw [hOrig]
  unfold nativeBubbleCutoffJet
  rw [hu'.eq_of_nhds,ha'.eq_of_nhds,hu'.mfderiv_eq (I:=IP) (I':=IE),ha'.fderiv_eq (𝕜:=ℝ)]

#print axioms actual_native_hofer_C1_left_limit_lifts_original_CR
#print axioms native_hofer_C1_genuine_cutoff_nonnegative_on_original_CR
#print axioms native_hofer_C1_cutoff_energy_eq_original_smooth_on_window
end CannasHarness.Smooth.Ch11HoferNativeBoundary
