import CannasHarness.Chapter11HoferNativeBoundaryCoordinateOperators

/-! The actual coefficient of the native cylindrical almost complex
structure in the nonlinear boundary chart. The ambient field must
be continuous on its genuine coordinate neighborhood to make a
claim about coefficients away from the real slice. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8800000
set_option synthInstance.maxHeartbeats 530000
noncomputable section
open Set Metric Function Manifold
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "Z" => P×P
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "F" => ℝ×E

def nativeHoferAmbientCoordinateJ
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (y : F) : F→L[ℝ]F :=
  nativeHoferChartedCylindricalJ α R J anchor ((nativeHoferTargetExit (E:=E) anchor y).2)

theorem native_hofer_ambient_coordinate_J_on_target
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (y : ℝ×M) (hy : y∈(nativeHoferTargetExit (E:=E) anchor).target) :
    nativeHoferAmbientCoordinateJ α R J anchor ((nativeHoferTargetExit (E:=E) anchor).symm y)=
      nativeHoferChartedCylindricalJ α R J anchor y.2 := by
  unfold nativeHoferAmbientCoordinateJ
  rw [(nativeHoferTargetExit (E:=E) anchor).right_inv hy]

theorem native_hofer_charted_cylinder_J_square
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (anchor p : M) (hp : p∈(extChartAt IE anchor).source) (v : F) :
    let C := nativeHoferChartedCylindricalJ α R J anchor p
    C (C v)=-v := by
  let B := nativeHoferTargetChartProduct (E:=E) anchor p
  let B' := nativeHoferTargetChartInverseProduct (E:=E) anchor p
  let C := nativeHoferChartedCylindricalJ α R J anchor p
  let j := nativeCylindricalJAt α R J p
  have hW : B (B' v)=v := actual_native_hofer_chart_product_right_inverse anchor p hp v
  have hC (w : F) : C (B w)=B (j w) := actual_native_hofer_chart_conjugates_cylinder_J α R J anchor p hp w
  change C (C v)=-v
  calc
    _=C (C (B (B' v))) := congrArg (fun t=>C (C t)) hW.symm
    _=B (j (j (B' v))) := by rw [hC,hC]
    _=-v := by rw [show j (j (B' v))= -(B' v) from
      native_cylindrical_J_at_square α R hR J hJ hJ₂ p _,map_neg,hW]

theorem native_hofer_boundary_center_intertwines
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P)
    (hp : ι p∈(extChartAt IE anchor).source) (v : Z) :
    let C := nativeHoferChartedCylindricalJ α R J anchor (ι p)
    let A := nativeHoferChartAdaptedMatrix α R J anchor ι height p
    C (A v)=A (nativeHoferBoundaryStandardJ v) := by
  let C := nativeHoferChartedCylindricalJ α R J anchor (ι p)
  let D := nativeHoferChartDiskDerivative (E:=E) anchor ι height p
  change C (D v.1+C (D v.2))=D (-v.2)+C (D v.1)
  have hC : C (C (D v.2))= -(D v.2) :=
    native_hofer_charted_cylinder_J_square α R hR J hJ hJ₂ anchor (ι p) hp (D v.2)
  rw [map_add,hC,map_neg,add_comm]

variable {r b : ℝ}

theorem actual_native_hofer_boundary_coordinate_J_square
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P)
    (q : NativeHoferControlledOpenBallChart (nativeHoferFrozenNormalChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b)
    {z : Z} (hz : z∈q.chart.source) (hy : q.chart z∈(nativeHoferTargetExit (E:=E) anchor).source)
    (v : Z) :
    let C : Z→(Z→L[ℝ]Z) := q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)
    C z (C z v)=-v := by
  let G := nativeHoferTargetExit (E:=E) anchor
  exact q.pulledOperator_square (nativeHoferAmbientCoordinateJ α R J anchor) hz
    (native_hofer_charted_cylinder_J_square α R hR J hJ hJ₂ anchor (G (q.chart z)).2
      (G.map_source hy).2) v

theorem actual_native_hofer_boundary_coordinate_J_continuousOn
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P)
    (q : NativeHoferControlledOpenBallChart (nativeHoferFrozenNormalChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b)
    (hJ : ContinuousOn (nativeHoferAmbientCoordinateJ α R J anchor)
       (nativeHoferTargetExit (E:=E) anchor).source)
    (hMaps : MapsTo q.chart q.chart.source (nativeHoferTargetExit (E:=E) anchor).source) :
    ContinuousOn ((q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor))) q.chart.source := by
  have hSub : q.chart.target⊆(nativeHoferTargetExit (E:=E) anchor).source := by
    intro y hy
    simpa only [q.chart.right_inv hy] using hMaps (q.chart.map_target hy)
  exact q.pulledOperator_continuousOn _ (hJ.mono hSub)

theorem native_hofer_boundary_ambient_J_at_center
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P)
    (q : NativeHoferControlledOpenBallChart (nativeHoferFrozenNormalChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b) (hp : ι p∈(extChartAt IE anchor).source) :
    nativeHoferAmbientCoordinateJ α R J anchor (q.chart 0)=
      nativeHoferChartedCylindricalJ α R J anchor (ι p) := by
  have h0 : q.chart 0=nativeHoferChartedHeightDisk (E:=E) anchor ι height p := by
    rw [q.map_eq]
    change nativeHoferFrozenNormalChart α R J anchor ι height p ((0:P),0)=_
    rw [native_hofer_frozen_normal_chart_slice,add_zero]
  unfold nativeHoferAmbientCoordinateJ
  rw [h0,native_hofer_target_exit_actual_height_disk anchor ι height p hp]

theorem actual_native_hofer_boundary_coordinate_J_at_center
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P)
    (q : NativeHoferControlledOpenBallChart (nativeHoferFrozenNormalChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b)
    (hp : ι p∈(extChartAt IE anchor).source) (hr : 0<r)
    (hD : fderiv ℝ q.chart 0=nativeHoferChartAdaptedMatrix α R J anchor ι height p) :
    (q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)) 0=nativeHoferBoundaryStandardJ := by
  have h0 : 0∈q.chart.source := q.source_eq.symm ▸ mem_ball_self hr
  apply ContinuousLinearMap.ext
  intro v
  apply (q.derivatives_inverse h0).1.injective
  change fderiv ℝ q.chart 0 (q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor) 0 v)=
    fderiv ℝ q.chart 0 (nativeHoferBoundaryStandardJ v)
  rw [q.pulledOperator_intertwines _ h0,native_hofer_boundary_ambient_J_at_center α R J anchor ι height p q hp,hD]
  exact native_hofer_boundary_center_intertwines α R hR J hJ hJ₂ anchor ι height p hp v

#print axioms native_hofer_ambient_coordinate_J_on_target
#print axioms native_hofer_charted_cylinder_J_square
#print axioms native_hofer_boundary_center_intertwines
#print axioms actual_native_hofer_boundary_coordinate_J_square
#print axioms actual_native_hofer_boundary_coordinate_J_continuousOn
#print axioms native_hofer_boundary_ambient_J_at_center
#print axioms actual_native_hofer_boundary_coordinate_J_at_center
end CannasHarness.Smooth.Ch11HoferNativeBoundary
