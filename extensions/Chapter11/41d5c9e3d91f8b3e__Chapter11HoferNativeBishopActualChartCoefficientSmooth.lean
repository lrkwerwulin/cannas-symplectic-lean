import CannasHarness.Chapter11HoferNativeBishopActualChartSignedCR
import CannasHarness.Chapter11HoferNativeActualCylindricalJSmooth

/-! Compare the same native cylindrical operator in the two
genuine target charts, not the pointwise norm of its untrivialized
tangent model. Smoothness is obtained from the prior fixed-chart
smooth horizontal action of the original J. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 1150000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod IR IE
local notation "F" => ℝ×E
local notation "IF" => 𝓘(ℝ,F)
local notation "O" => F→L[ℝ]F

theorem native_bishop_literal_ext_exit_inverse_derivative
    (anchor : M) (p : ℝ×M) (hp : p∈(nativeHoferTargetExit (E:=E) anchor).target) :
    nativeBishopChartForwardD (nativeHoferTargetExit (E:=E) anchor).symm p=
      nativeHoferTargetChartProduct (E:=E) anchor p.2 := by
  let c := (extChartAt IE anchor : M→E)
  have hp' : p.2∈(chartAt E anchor).source := by
    rw [←extChartAt_source (I:=IE) anchor]
    exact hp.2
  have hc : MDifferentiableAt IE IE c p.2 := mdifferentiableAt_extChartAt (I:=IE) hp'
  have hi : HasMFDerivAt IR IR (id : ℝ→ℝ) p.1 (ContinuousLinearMap.id ℝ ℝ) :=
    (hasFDerivAt_id p.1).hasMFDerivAt
  have he : nativeHoferTargetChartProduct (E:=E) anchor p.2=
      (mfderiv IR IR (id : ℝ→ℝ) p.1).prodMap (mfderiv IE IE c p.2) := by
    rw [mfderiv_id]; rfl
  unfold nativeBishopChartForwardD
  rw [modelWithCornersSelf_prod,←chartedSpaceSelf_prod,he]
  exact (hi.prodMap (p:=p) hc.hasMFDerivAt).mfderiv

theorem native_bishop_fixed_original_chart_J_matches_native_conjugacy
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (y : F) (hy : y∈(nativeHoferTargetExit (E:=E) anchor).source) :
    nativeHoferAmbientCoordinateJ α R J anchor y=
      nativeBishopActualChartCylindricalJ α R J (nativeHoferTargetExit (E:=E) anchor).symm y := by
  let G := nativeHoferTargetExit (E:=E) anchor
  let p := G y
  let B := nativeHoferTargetChartProduct (E:=E) anchor p.2
  let B' := nativeHoferTargetChartInverseProduct (E:=E) anchor p.2
  have hG := native_hofer_target_exit_contMDiffOn (E:=E) anchor
  have hI := native_hofer_target_exit_inverse_contMDiffOn (E:=E) anchor
  have hp : p∈G.target := G.map_source hy
  have hp₂ : p.2∈(extChartAt IE anchor).source := hp.2
  have hd : nativeBishopChartForwardD G.symm p=B :=
    native_bishop_literal_ext_exit_inverse_derivative anchor p hp
  have hEq : G.symm p=y := G.left_inv hy
  have hl : LeftInverse (nativeBishopChartInverseD G.symm y) B := by
    have h := (native_bishop_actual_chart_derivatives_inverse G.symm hI hG p hp).1
    rw [hEq,hd] at h
    exact h
  have hi : nativeBishopChartInverseD G.symm y=B' := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : B (B' v)=v := actual_native_hofer_chart_product_right_inverse anchor p.2 hp₂ v
    calc
      _=nativeBishopChartInverseD G.symm y (B (B' v)) :=
        congrArg (nativeBishopChartInverseD G.symm y) hv.symm
      _=B' v := hl _
  change B.comp ((nativeCylindricalJAt α R J p.2).comp B') =
    (nativeBishopChartForwardD G.symm p).comp
      ((nativeCylindricalJAt α R J p.2).comp (nativeBishopChartInverseD G.symm y))
  rw [hd,hi]

theorem native_bishop_true_target_transition_smooth
    (Q : OpenPartialHomeomorph (ℝ×M) F)
    (hQ : ContMDiffOn IC IF ∞ Q Q.source) (hI : ContMDiffOn IF IC ∞ Q.symm Q.target)
    (anchor : M) :
    let T := (nativeHoferTargetExit (E:=E) anchor).trans Q
    ContDiffOn ℝ ∞ T T.source ∧ ContDiffOn ℝ ∞ T.symm T.target := by
  let G := nativeHoferTargetExit (E:=E) anchor
  let T := G.trans Q
  have hG := native_hofer_target_exit_contMDiffOn (E:=E) anchor
  have hGI := native_hofer_target_exit_inverse_contMDiffOn (E:=E) anchor
  exact ⟨(hQ.comp (hG.mono inter_subset_left) inter_subset_right).contDiffOn,
    (hGI.comp (hI.mono inter_subset_left) inter_subset_right).contDiffOn⟩

theorem native_bishop_actual_chart_J_is_true_transition_conjugate
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (Q : OpenPartialHomeomorph (ℝ×M) F)
    (hQ : ContMDiffOn IC IF ∞ Q Q.source) (hI : ContMDiffOn IF IC ∞ Q.symm Q.target)
    (anchor : M) (y : F) (hy : y∈((nativeHoferTargetExit (E:=E) anchor).trans Q).target) :
    let T := (nativeHoferTargetExit (E:=E) anchor).trans Q
    let z := T.symm y
    nativeBishopActualChartCylindricalJ α R J Q y =
      (fderiv ℝ T z).comp ((nativeHoferAmbientCoordinateJ α R J anchor z).comp
        (fderiv ℝ T.symm y)) := by
  let G := nativeHoferTargetExit (E:=E) anchor
  let T := G.trans Q
  let p := Q.symm y
  let z := T.symm y
  let D := nativeBishopChartForwardD Q p
  let B := nativeBishopChartInverseD Q y
  let L := nativeBishopChartForwardD G.symm p
  let L' := nativeBishopChartInverseD G.symm z
  let J₀ := nativeCylindricalJAt α R J p.2
  have hyQ : y∈Q.target := hy.1
  have hpQ : p∈Q.source := Q.map_target hyQ
  have hpG : p∈G.target := hy.2
  have hzG : z∈G.source := G.map_target hpG
  have hZG : G z=p := G.right_inv hpG
  have hG := native_hofer_target_exit_contMDiffOn (E:=E) anchor
  have hGI := native_hofer_target_exit_inverse_contMDiffOn (E:=E) anchor
  have hQD := ((hQ p hpQ).contMDiffAt (Q.open_source.mem_nhds hpQ)).mdifferentiableAt (by simp)
  have hID := ((hI y hyQ).contMDiffAt (Q.open_target.mem_nhds hyQ)).mdifferentiableAt (by simp)
  have hGD := ((hG z hzG).contMDiffAt (G.open_source.mem_nhds hzG)).mdifferentiableAt (by simp)
  have hGID := ((hGI p hpG).contMDiffAt (G.open_target.mem_nhds hpG)).mdifferentiableAt (by simp)
  have hT : fderiv ℝ T z=D.comp L' := by
    rw [←mfderiv_eq_fderiv]
    have hq : MDifferentiableAt IC IF Q (G z) := hZG.symm ▸ hQD
    have h := mfderiv_comp z hq hGD
    rw [hZG] at h
    exact h
  have hTI : fderiv ℝ T.symm y=L.comp B := by
    rw [←mfderiv_eq_fderiv]
    exact mfderiv_comp y hGID hID
  have hInv : LeftInverse L' L :=
    (native_bishop_actual_chart_derivatives_inverse G.symm hGI hG p hpG).1
  have hold : nativeHoferAmbientCoordinateJ α R J anchor z=L.comp (J₀.comp L') := by
    have h := native_bishop_fixed_original_chart_J_matches_native_conjugacy α R J anchor z hzG
    change _=(nativeBishopChartForwardD G.symm (G z)).comp
      ((nativeCylindricalJAt α R J (G z).2).comp L') at h
    rw [hZG] at h
    exact h
  change D.comp (J₀.comp B)=(fderiv ℝ T z).comp
    ((nativeHoferAmbientCoordinateJ α R J anchor z).comp (fderiv ℝ T.symm y))
  rw [hT,hTI,hold]
  apply ContinuousLinearMap.ext
  intro w
  change D (J₀ (B w))=D (L' (L (J₀ (L' (L (B w))))))
  rw [hInv _,hInv _]

theorem actual_native_bishop_same_chart_J_smooth_on_true_transition_target
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (Q : OpenPartialHomeomorph (ℝ×M) F)
    (hQ : ContMDiffOn IC IF ∞ Q Q.source) (hI : ContMDiffOn IF IC ∞ Q.symm Q.target)
    (anchor : M)
    (hJ : ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α R J anchor) (extChartAt IE anchor).target) :
    ContDiffOn ℝ ∞ (nativeBishopActualChartCylindricalJ α R J Q)
      ((nativeHoferTargetExit (E:=E) anchor).trans Q).target := by
  let G := nativeHoferTargetExit (E:=E) anchor
  let T := G.trans Q
  obtain ⟨hT,hTI⟩ := native_bishop_true_target_transition_smooth Q hQ hI anchor
  have hOld := actual_native_hofer_cylindrical_J_smooth_of_horizontal_action α hα R J anchor hJ
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ T) T.source :=
    hT.fderiv_of_isOpen T.open_source (by simp)
  have hDI : ContDiffOn ℝ ∞ (fderiv ℝ T.symm) T.target :=
    hTI.fderiv_of_isOpen T.open_target (by simp)
  have hS : MapsTo T.symm T.target T.source := fun _ h=>T.map_target h
  have hSG : MapsTo T.symm T.target G.source := fun _ h=>(hS h).1
  exact ((hD.comp hTI hS).clm_comp ((hOld.comp hTI hSG).clm_comp hDI)).congr
    (fun y hy=>native_bishop_actual_chart_J_is_true_transition_conjugate α R J Q hQ hI anchor y hy)

#print axioms native_bishop_literal_ext_exit_inverse_derivative
#print axioms native_bishop_fixed_original_chart_J_matches_native_conjugacy
#print axioms native_bishop_true_target_transition_smooth
#print axioms native_bishop_actual_chart_J_is_true_transition_conjugate
#print axioms actual_native_bishop_same_chart_J_smooth_on_true_transition_target
end CannasHarness.Smooth.Ch11HoferNativeBubble
