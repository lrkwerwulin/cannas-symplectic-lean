import CannasHarness.Chapter11HoferNativeActualContactCoordinateSmoothness

/-! The actual coordinate Reeb splitting and the same horizontal
endomorphism become the true cylindrical J under the same chart.
Only its horizontal action needs to be smooth. No alternative J or
extension off the contact plane is substituted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13400000
set_option synthInstance.maxHeartbeats 660000
noncomputable section
open Set Function Manifold
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "F" => ℝ×E

def nativeHoferChartHorizontalProjection
    (α : Form E M 1) (R : SmoothVectorField E M) (anchor : M) (y : E) : E→L[ℝ]E :=
  ContinuousLinearMap.id ℝ E-(nativeHoferChartCovector α anchor y).smulRight (nativeHoferChartReeb R anchor y)

def nativeHoferChartContactEndomorphism
    (J : M→E→L[ℝ]E) (anchor : M) (y : E) : E→L[ℝ]E :=
  let p := (extChartAt IE anchor).symm y
  let D := nativeHoferTargetDChart (E:=E) anchor p
  D.comp ((J p).comp D.inverse)

def nativeHoferChartHorizontalAction
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E) (anchor : M) (y : E) : E→L[ℝ]E :=
  (nativeHoferChartContactEndomorphism J anchor y).comp (nativeHoferChartHorizontalProjection α R anchor y)

theorem actual_native_hofer_chart_horizontal_projection_contDiffOn
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (anchor : M) :
    ContDiffOn ℝ ∞ (nativeHoferChartHorizontalProjection α R anchor) (extChartAt IE anchor).target :=
  contDiffOn_const.sub ((actual_native_hofer_chart_covector_contDiffOn α hα anchor).smulRight
    (actual_native_hofer_chart_Reeb_contDiffOn R anchor))

theorem actual_native_hofer_chart_Reeb_pairing
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (anchor : M)
    (y : E) (hy : y∈(extChartAt IE anchor).target) :
    nativeHoferChartCovector α anchor y (nativeHoferChartReeb R anchor y)=1 := by
  let p := (extChartAt IE anchor).symm y
  let D := nativeHoferTargetDChart (E:=E) anchor p
  have hD : D.IsInvertible := isInvertible_mfderiv_extChartAt ((extChartAt IE anchor).map_target hy)
  rw [actual_native_hofer_chart_covector_value α anchor y hy]
  change Form.eval₁ α p (D.inverse (D (R.atPoint p)))=1
  rw [hD.inverse_apply_self]
  exact (hR p).1

theorem actual_native_hofer_chart_projection_transport
    (α : Form E M 1) (R : SmoothVectorField E M) (anchor : M) (y w : E)
    (hy : y∈(extChartAt IE anchor).target) :
    let p := (extChartAt IE anchor).symm y
    let D := nativeHoferTargetDChart (E:=E) anchor p
    D (reebProjection α R p (D.inverse w))=nativeHoferChartHorizontalProjection α R anchor y w := by
  let p := (extChartAt IE anchor).symm y
  let D := nativeHoferTargetDChart (E:=E) anchor p
  have hD : D.IsInvertible := isInvertible_mfderiv_extChartAt ((extChartAt IE anchor).map_target hy)
  change D (reebProjection α R p (D.inverse w))=
    w-nativeHoferChartCovector α anchor y w • D (R.atPoint p)
  rw [reebProjection_apply,map_sub,map_smul,hD.self_apply_inverse,
    actual_native_hofer_chart_covector_value α anchor y hy]

/-- The genuine smooth projector has exactly the contact kernel as
its image and fixes vectors already in that kernel. -/
theorem actual_native_hofer_chart_smooth_Reeb_split
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (anchor : M) :
    let a := nativeHoferChartCovector α anchor
    let r := nativeHoferChartReeb R anchor
    let P := nativeHoferChartHorizontalProjection α R anchor
    ContDiffOn ℝ ∞ P (extChartAt IE anchor).target ∧
    ∀ y∈(extChartAt IE anchor).target,
      a y (r y)=1 ∧ P y (r y)=0 ∧
      (∀ w,a y (P y w)=0) ∧ (∀ w,a y w=0→P y w=w) := by
  let a := nativeHoferChartCovector α anchor
  let r := nativeHoferChartReeb R anchor
  let P := nativeHoferChartHorizontalProjection α R anchor
  refine ⟨actual_native_hofer_chart_horizontal_projection_contDiffOn α hα R anchor,fun y hy=>?_⟩
  have hOne : a y (r y)=1 := actual_native_hofer_chart_Reeb_pairing α R hR anchor y hy
  have hP (w : E) : P y w=w-a y w • r y := rfl
  refine ⟨hOne,?_,?_,?_⟩
  · rw [hP,hOne,one_smul,sub_self]
  · intro w
    rw [hP,map_sub,map_smul,hOne,smul_eq_mul,mul_one,sub_self]
  · intro w hw
    rw [hP,hw,zero_smul,sub_zero]

theorem actual_native_hofer_same_horizontal_action_formula
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (y w : E) (hy : y∈(extChartAt IE anchor).target) :
    let p := (extChartAt IE anchor).symm y
    let D := nativeHoferTargetDChart (E:=E) anchor p
    nativeHoferChartHorizontalAction α R J anchor y w=
      D (J p (reebProjection α R p (D.inverse w))) := by
  let p := (extChartAt IE anchor).symm y
  let D := nativeHoferTargetDChart (E:=E) anchor p
  have hD : D.IsInvertible := isInvertible_mfderiv_extChartAt ((extChartAt IE anchor).map_target hy)
  change D (J p (D.inverse (nativeHoferChartHorizontalProjection α R anchor y w)))=_
  rw [←actual_native_hofer_chart_projection_transport α R anchor y w hy,hD.inverse_apply_self]

section Coeff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The block matrix defined by the already-projected horizontal
action. Its smoothness only uses genuine smooth coefficient data. -/
def nativeHoferCylindricalOfHorizontal
    (a : E→L[ℝ]ℝ) (r : E) (B : E→L[ℝ]E) : F→L[ℝ]F :=
  ((-a).comp (ContinuousLinearMap.snd ℝ ℝ E)).prod
    (((ContinuousLinearMap.toSpanSingleton ℝ r).comp (ContinuousLinearMap.fst ℝ ℝ E))+
      B.comp (ContinuousLinearMap.snd ℝ ℝ E))

theorem native_hofer_cylindrical_of_horizontal_contDiffOn
    (a : X→(E→L[ℝ]ℝ)) (r : X→E) (B : X→(E→L[ℝ]E)) {U : Set X}
    (ha : ContDiffOn ℝ ∞ a U) (hr : ContDiffOn ℝ ∞ r U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞ (fun y=>nativeHoferCylindricalOfHorizontal (a y) (r y) (B y)) U := by
  let L := ContinuousLinearMap.fst ℝ ℝ E
  let Q := ContinuousLinearMap.snd ℝ ℝ E
  let I := ContinuousLinearMap.inl ℝ ℝ E
  let K := ContinuousLinearMap.inr ℝ ℝ E
  let G : E≃L[ℝ](ℝ→L[ℝ]E) := ContinuousLinearMap.toSpanSingletonCLE
  have hR : ContDiffOn ℝ ∞ (fun y=>ContinuousLinearMap.toSpanSingleton ℝ (r y)) U :=
    G.contDiff.comp_contDiffOn hr
  have h₁ : ContDiffOn ℝ ∞ (fun y=>(-a y).comp Q) U := ha.neg.clm_comp contDiffOn_const
  have h₂ : ContDiffOn ℝ ∞
      (fun y=>(ContinuousLinearMap.toSpanSingleton ℝ (r y)).comp L+(B y).comp Q) U :=
    (hR.clm_comp contDiffOn_const).add (hB.clm_comp contDiffOn_const)
  have H := (contDiffOn_const (c:=I)).clm_comp h₁ |>.add ((contDiffOn_const (c:=K)).clm_comp h₂)
  refine H.congr ?_
  intro y _
  apply ContinuousLinearMap.ext
  intro w
  exact Prod.ext (add_zero _).symm (zero_add _).symm

end Coeff

theorem actual_native_hofer_ambient_J_equals_horizontal_block
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (z : F) (hz : z∈(nativeHoferTargetExit (E:=E) anchor).source) :
    nativeHoferAmbientCoordinateJ α R J anchor z=
      nativeHoferCylindricalOfHorizontal (nativeHoferChartCovector α anchor z.2)
        (nativeHoferChartReeb R anchor z.2) (nativeHoferChartHorizontalAction α R J anchor z.2) := by
  let p := (extChartAt IE anchor).symm z.2
  let D := nativeHoferTargetDChart (E:=E) anchor p
  apply ContinuousLinearMap.ext
  intro w
  change nativeHoferTargetChartProduct (E:=E) anchor p
      (nativeCylindricalJAt α R J p (w.1,D.inverse w.2))=
    nativeHoferCylindricalOfHorizontal (nativeHoferChartCovector α anchor z.2)
      (nativeHoferChartReeb R anchor z.2) (nativeHoferChartHorizontalAction α R J anchor z.2) w
  rw [native_cylindrical_J_at_apply]
  apply Prod.ext
  · change -(Form.eval₁ α p (D.inverse w.2))= -(nativeHoferChartCovector α anchor z.2 w.2)
    rw [actual_native_hofer_chart_covector_value α anchor z.2 hz.2]
  · change D (w.1 • (show E from R.atPoint p)+J p (reebProjection α R p (D.inverse w.2)))=
      w.1 • D (R.atPoint p)+nativeHoferChartHorizontalAction α R J anchor z.2 w.2
    rw [map_add,map_smul,actual_native_hofer_same_horizontal_action_formula α R J anchor z.2 w.2 hz.2]

/-- A sufficient exact hypothesis on just the actual horizontal
action of the same chosen J, in the same chart, proves smoothness of
the original genuine cylindrical coefficient. -/
theorem actual_native_hofer_cylindrical_J_smooth_of_horizontal_action
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (hJ : ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α R J anchor) (extChartAt IE anchor).target) :
    ContDiffOn ℝ ∞ (nativeHoferAmbientCoordinateJ α R J anchor) (nativeHoferTargetExit (E:=E) anchor).source := by
  have h := native_hofer_cylindrical_of_horizontal_contDiffOn (nativeHoferChartCovector α anchor)
    (nativeHoferChartReeb R anchor) (nativeHoferChartHorizontalAction α R J anchor)
    (actual_native_hofer_chart_covector_contDiffOn α hα anchor) (actual_native_hofer_chart_Reeb_contDiffOn R anchor) hJ
  refine (h.comp (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffOn (fun _ hz=>hz.2)).congr ?_
  intro z hz
  exact actual_native_hofer_ambient_J_equals_horizontal_block α R J anchor z hz

theorem actual_native_hofer_cylindrical_J_smooth_of_J_in_chart
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (hJ : ContDiffOn ℝ ∞ (nativeHoferChartContactEndomorphism J anchor) (extChartAt IE anchor).target) :
    ContDiffOn ℝ ∞ (nativeHoferAmbientCoordinateJ α R J anchor) (nativeHoferTargetExit (E:=E) anchor).source :=
  actual_native_hofer_cylindrical_J_smooth_of_horizontal_action α hα R J anchor
    (hJ.clm_comp (actual_native_hofer_chart_horizontal_projection_contDiffOn α hα R anchor))

#print axioms actual_native_hofer_chart_smooth_Reeb_split
#print axioms actual_native_hofer_chart_projection_transport
#print axioms actual_native_hofer_same_horizontal_action_formula
#print axioms native_hofer_cylindrical_of_horizontal_contDiffOn
#print axioms actual_native_hofer_ambient_J_equals_horizontal_block
#print axioms actual_native_hofer_cylindrical_J_smooth_of_horizontal_action
#print axioms actual_native_hofer_cylindrical_J_smooth_of_J_in_chart
end CannasHarness.Smooth.Ch11HoferNativeBoundary
