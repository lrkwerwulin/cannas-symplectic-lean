import CannasHarness.Chapter11HoferNativeBishopSameCayleyPositiveLeftEnergy

/-! Transport the genuine native CR equation right up to the seam of
the same curve. The old generic left-closure tool is applied to the
actual fixed chart coefficient and true whole-window derivative;
no continuity through both reflected coefficient branches is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16200000
set_option synthInstance.maxHeartbeats 1100000
noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Manifold Topology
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

theorem actual_native_hofer_same_C1_limit_CR_through_real_seam
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P) {r b : ℝ}
    (q : NativeHoferControlledOpenBallChart (nativeHoferActualSmoothAlignedChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b)
    (hChart : let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
      let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      ContMDiffOn IW IC ∞ Q Q.source ∧ ContinuousOn C Q.source)
    (g : P→W) {V : Set P} (hV : IsOpen V)
    (hg : ContDiffOn ℝ 1 g V)
    (hIm : MapsTo g V (q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source)
    (hLeft : let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
      ∀ z∈V∩nativeHoferCROpenLeft,
        fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient C g z (fderiv ℝ g z domainS)) :
    let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
    let u := fun z=>(Q (g z)).2
    let a := fun z=>(Q (g z)).1
    ContMDiffOn IP IE 1 u V ∧ ContDiffOn ℝ 1 a V ∧
      ∀ z∈V∩nativeHoferCRClosedLeft,CylindricalCRAt α R (J (u z)) u a z := by
  let Q := q.chart.trans (nativeHoferTargetExit (E:=E) anchor)
  let C := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
  let u := fun z=>(Q (g z)).2
  let a := fun z=>(Q (g z)).1
  obtain ⟨hQ,hC⟩ := hChart
  have hDr : ContinuousOn (fderiv ℝ g) V := hg.continuousOn_fderiv_of_isOpen hV (by rfl)
  have hCg : ContinuousOn (C∘g) V := hC.comp hg.continuousOn hIm
  have hClose : ∀ z∈V∩nativeHoferCRClosedLeft,fderiv ℝ g z domainT=C (g z) (fderiv ℝ g z domainS) := by
    apply actual_native_hofer_variable_CR_on_closed_left (C∘g) (fderiv ℝ g) hV
      (hCg.mono inter_subset_left) (hDr.mono inter_subset_left)
    intro z hz
    have hc : nativeHoferCRSharedReflectedCoefficient C g z=C (g z) :=
      native_hofer_variable_coefficient_left _ (show z.1≤0 from (show z.1<0 from hz.2).le)
    change fderiv ℝ g z domainT=C (g z) (fderiv ℝ g z domainS)
    rw [←hc]
    exact hLeft z hz
  have hLift : ContMDiffOn IP IC 1 (Q∘g) V := (hQ.of_le (by simp)).comp hg.contMDiffOn hIm
  have hU : ContMDiffOn IP IE 1 u V := contMDiff_snd.comp_contMDiffOn hLift
  have hA : ContDiffOn ℝ 1 a V := (contMDiff_fst.comp_contMDiffOn hLift).contDiffOn
  refine ⟨hU,hA,?_⟩
  intro z hz
  have hM : (a z,u z)∈Q.target := Q.map_source (hIm hz.1)
  have hUD := ((hU z hz.1).contMDiffAt (hV.mem_nhds hz.1)).mdifferentiableAt one_ne_zero
  have hAD := ((hA z hz.1).contDiffAt (hV.mem_nhds hz.1)).differentiableAt one_ne_zero
  apply (actual_native_hofer_smooth_aligned_chart_CR_iff α R hR J hJ anchor ι height p q u a z hUD hAD hM).mpr
  let v := fun w=>Q.symm (a w,u w)
  have hN : ∀ᶠ w in 𝓝 z,w∈V := hV.mem_nhds hz.1
  have hEq : v =ᶠ[𝓝 z] g := hN.mono (fun w hw=>Q.left_inv (hIm hw))
  change fderiv ℝ v z domainT=C (v z) (fderiv ℝ v z domainS)
  rw [hEq.fderiv_eq,hEq.eq_of_nhds]
  exact hClose z hz

#print axioms actual_native_hofer_same_C1_limit_CR_through_real_seam
end CannasHarness.Smooth.Ch11HoferNativeBoundary
