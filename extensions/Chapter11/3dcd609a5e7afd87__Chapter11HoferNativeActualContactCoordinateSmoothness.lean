import CannasHarness.Chapter11HoferNativeSmoothAlignedRealSlice
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The original smooth contact covector and smooth Reeb section
supply the actual transported coordinates in the same extended chart.
No smoothness of the almost-complex endomorphism is inferred here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 600000
noncomputable section
open Set Function Manifold
open scoped ContDiff Topology Manifold Bundle
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def nativeHoferChartCovector (α : Form E M 1) (anchor : M) (y : E) : E→L[ℝ]ℝ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0:Fin 1)).symm (Form.inChart α anchor y)

def nativeHoferChartReeb (R : SmoothVectorField E M) (anchor : M) (y : E) : E :=
  let p := (extChartAt IE anchor).symm y
  nativeHoferTargetDChart (E:=E) anchor p (R.atPoint p)

omit [IsManifold IE ∞ M] in
theorem native_hofer_real_chart_target_eq (anchor : M) :
    (extChartAt IE anchor).target=(chartAt E anchor).target := by
  rw [extChartAt_target]
  simp [modelWithCornersSelf_coe]

omit [IsManifold IE ∞ M] in
theorem actual_native_hofer_chart_covector_contDiffOn
    (α : Form E M 1) (hα : α.IsSmooth) (anchor : M) :
    ContDiffOn ℝ ∞ (nativeHoferChartCovector α anchor) (extChartAt IE anchor).target := by
  rw [native_hofer_real_chart_target_eq]
  let T := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)).symm.toContinuousLinearEquiv
  exact T.contDiff.comp_contDiffOn (hα anchor)

theorem actual_native_hofer_coordinate_inverse_derivative (anchor : M) (y : E)
    (hy : y∈(extChartAt IE anchor).target) :
    (nativeHoferTargetDChart (E:=E) anchor ((extChartAt IE anchor).symm y)).inverse=
      mfderiv IE IE (extChartAt IE anchor).symm y := by
  have hp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I:=IE) hy
  have hm := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I:=IE) hy
  have hE := ContinuousLinearMap.inverse_eq hp hm
  have hRange : range (IE : E→E)=univ := by rw [modelWithCornersSelf_coe,range_id]
  change (mfderiv IE IE (extChartAt IE anchor) ((extChartAt IE anchor).symm y)).inverse=
    mfderiv IE IE (extChartAt IE anchor).symm y
  simpa only [hRange,mfderivWithin_univ] using hE

theorem actual_native_hofer_chart_covector_value
    (α : Form E M 1) (anchor : M) (y : E) (hy : y∈(extChartAt IE anchor).target) (w : E) :
    let p := (extChartAt IE anchor).symm y
    nativeHoferChartCovector α anchor y w=
      Form.eval₁ α p ((nativeHoferTargetDChart (E:=E) anchor p).inverse w) := by
  let c := extChartAt IE anchor
  let p := c.symm y
  have hInv : (nativeHoferTargetDChart (E:=E) anchor p).inverse=
      mfderiv IE IE c.symm y := actual_native_hofer_coordinate_inverse_derivative anchor y hy
  have hc : (c.symm : E→M)=(chartAt E anchor).symm := by
    rw [show c=extChartAt IE anchor from rfl,extChartAt_coe_symm,modelWithCornersSelf_coe_symm,Function.comp_id]
  change (Form.inChart α anchor y) (fun _=>w)=
    Form.eval₁ α p ((nativeHoferTargetDChart (E:=E) anchor p).inverse w)
  rw [hInv]
  unfold Form.inChart Form.pullback
  rw [←hc]
  change α p (fun _ : Fin 1=>mfderiv IE IE c.symm y w)=
    α p ![mfderiv IE IE c.symm y w]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The treated Reeb coordinate vector is the push of the given
smooth Reeb section by the derivative of the actual extended chart. -/
theorem actual_native_hofer_chart_Reeb_contDiffOn
    (R : SmoothVectorField E M) (anchor : M) :
    ContDiffOn ℝ ∞ (nativeHoferChartReeb R anchor) (extChartAt IE anchor).target := by
  let c := extChartAt IE anchor
  let I := IE
  let U := c.source
  let T := c.target
  let Rsec : M→TangentBundle I M := fun p=>⟨p,R.atPoint p⟩
  have hU : IsOpen U := isOpen_extChartAt_source anchor
  have hC : ContMDiffOn I I ∞ c U := by
    change ContMDiffOn IE IE ∞ c (extChartAt IE anchor).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hTan := hC.contMDiffOn_tangentMapWithin (m:=∞) (by simp) hU.uniqueMDiffOn
  have hSect : ContMDiffOn I I.tangent ∞ Rsec U := R.smooth.contMDiffOn
  have hComp : ContMDiffOn I I.tangent ∞ (tangentMap I I (c : M→E) ∘ Rsec) U := by
    have hw := hTan.comp hSect (fun _ hp=>hp)
    refine hw.congr ?_
    intro p hp
    change (⟨c p,mfderiv I I c p (R.atPoint p)⟩ : TangentBundle I E)=
      ⟨c p,mfderivWithin I I c U p (R.atPoint p)⟩
    rw [mfderivWithin_of_isOpen hU hp]
  have hS : ContMDiff I.tangent I ∞ (fun w : TangentBundle I E=>w.2) :=
    contMDiff_snd_tangentBundle_modelSpace E I
  have hCInv : ContMDiffOn I I ∞ c.symm T := contMDiffOn_extChartAt_symm anchor
  have hR : ContMDiffOn I I ∞ (fun p : M=>(tangentMap I I (c : M→E) (Rsec p)).2) U :=
    hS.comp_contMDiffOn hComp
  exact (hR.comp hCInv (fun _ h=>c.map_target h)).contDiffOn

#print axioms actual_native_hofer_chart_covector_contDiffOn
#print axioms actual_native_hofer_coordinate_inverse_derivative
#print axioms actual_native_hofer_chart_covector_value
#print axioms actual_native_hofer_chart_Reeb_contDiffOn
end CannasHarness.Smooth.Ch11HoferNativeBoundary
