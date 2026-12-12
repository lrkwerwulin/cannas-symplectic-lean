import CannasHarness.Chapter11HoferNativeAmbientBoundaryCoordinateJ

/-! Original pseudoholomorphic equations exactly in the actual real
boundary coordinates. The derivative is that of the actual inverse
chart applied to the original lifted curve. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 530000
noncomputable section
open Set Function Metric Manifold
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Z" => P×P
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod IR IE
local notation "F" => ℝ×E

theorem actual_native_hofer_exit_inverse_lift_hasFDerivAt
    (anchor : M) (u : P→M) (a : P→ℝ) (z : P) (hu : MDifferentiableAt IP IE u z)
    (ha : DifferentiableAt ℝ a z) (hp : u z∈(extChartAt IE anchor).source) :
    HasFDerivAt (fun w=>(nativeHoferTargetExit (E:=E) anchor).symm (a w,u w))
      ((nativeHoferTargetChartProduct (E:=E) anchor (u z)).comp
        (mfderiv IP IC (fun w=>(a w,u w)) z)) z := by
  let c := (extChartAt IE anchor : M→E)
  let L := nativeHoferTargetDChart (E:=E) anchor (u z)
  let Lᵤ := mfderiv IP IE u z
  have hp' : u z∈(chartAt E anchor).source := by simpa only [extChartAt_source] using hp
  have hc : HasMFDerivAt IE IE c (u z) L :=
    (mdifferentiableAt_extChartAt (I:=IE) hp').hasMFDerivAt
  have hu' : HasFDerivAt (c∘u) (L.comp Lᵤ) z := (hc.comp z hu.hasMFDerivAt).hasFDerivAt
  have ha' : HasFDerivAt (fun w : P=>(a w,c (u w))) ((fderiv ℝ a z).prod (L.comp Lᵤ)) z :=
    ha.hasFDerivAt.prodMk hu'
  have heq : (fderiv ℝ a z).prod (L.comp Lᵤ)=
      (nativeHoferTargetChartProduct (E:=E) anchor (u z)).comp
        (mfderiv IP IC (fun w=>(a w,u w)) z) := by
    apply ContinuousLinearMap.ext
    intro v
    change (fderiv ℝ a z v,L (Lᵤ v))=
      nativeHoferTargetChartProduct (E:=E) anchor (u z) (mfderiv IP IC (fun w=>(a w,u w)) z v)
    rw [native_symplectization_product_actual_derivative u a z v hu ha]
    rfl
  exact heq ▸ ha'

variable {r b : ℝ}

/-- Transform the actual first-order equation in both directions;
no smoothness of the coefficients is needed for this pointwise
identity and no equation on the boundary is asserted. -/
theorem actual_native_hofer_real_boundary_coordinate_CR_iff
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P)
    (q : NativeHoferControlledOpenBallChart (nativeHoferFrozenNormalChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b)
    (u : P→M) (a : P→ℝ) (z : P) (hu : MDifferentiableAt IP IE u z) (ha : DifferentiableAt ℝ a z)
    (hy : (a z,u z)∈(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).target) :
    let G := nativeHoferTargetExit (E:=E) anchor
    let W := q.chart.trans G
    let v := fun w : P=>W.symm (a w,u w)
    let L := mfderiv IP IC (fun w=>(a w,u w)) z
    let B := nativeHoferTargetChartProduct (E:=E) anchor (u z)
    let T := fderiv ℝ q.chart.symm (G.symm (a z,u z))
    v z∈W.source ∧ fderiv ℝ v z=T.comp (B.comp L) ∧
      (CylindricalCRAt α R (J (u z)) u a z ↔
       fderiv ℝ v z domainT=(q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)) (v z) (fderiv ℝ v z domainS)) := by
  let G := nativeHoferTargetExit (E:=E) anchor
  let W := q.chart.trans G
  let v : P→Z := fun w=>W.symm (a w,u w)
  let y := (a z,u z)
  let L := mfderiv IP IC (fun w=>(a w,u w)) z
  let B := nativeHoferTargetChartProduct (E:=E) anchor (u z)
  let T := fderiv ℝ q.chart.symm (G.symm y)
  let C := (q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor))
  let j := nativeCylindricalJAt α R J (u z)
  have hy₁ : y∈G.target := hy.1
  have hy₂ : G.symm y∈q.chart.target := hy.2
  have hp : u z∈(extChartAt IE anchor).source := hy₁.2
  have hx : v z∈q.chart.source := q.chart.map_target hy₂
  have hxy : q.chart (v z)=G.symm y := q.chart.right_inv hy₂
  have hv₀ : HasFDerivAt (fun w=>G.symm (a w,u w)) (B.comp L) z :=
    actual_native_hofer_exit_inverse_lift_hasFDerivAt anchor u a z hu ha hp
  have hs := ((q.smooth_inverse (G.symm y) hy₂).contDiffAt (q.chart.open_target.mem_nhds hy₂)).differentiableAt (by simp)
  have hvAt : HasFDerivAt v (T.comp (B.comp L)) z := hs.hasFDerivAt.comp z hv₀
  have hv := hvAt.fderiv
  refine ⟨W.map_target hy,hv,?_⟩
  have hE (w : P) : fderiv ℝ v z w=T (B (L w)) := congrArg (fun F' : P→L[ℝ]Z=>F' w) hv
  have hInv : LeftInverse (fderiv ℝ q.chart (v z)) T := by
    rw [show T=fderiv ℝ q.chart.symm (G.symm y) from rfl,←hxy]
    exact (q.derivatives_inverse hx).2
  have hC : nativeHoferAmbientCoordinateJ α R J anchor (q.chart (v z))=
      nativeHoferChartedCylindricalJ α R J anchor (u z) := by
    rw [hxy]
    exact native_hofer_ambient_coordinate_J_on_target α R J anchor y hy₁
  have hH : C (v z) (fderiv ℝ v z domainS)=T (B (j (L domainS))) := by
    rw [hE]
    change fderiv ℝ q.chart.symm (q.chart (v z))
      (nativeHoferAmbientCoordinateJ α R J anchor (q.chart (v z))
        (fderiv ℝ q.chart (v z) (T (B (L domainS)))))=T (B (j (L domainS)))
    rw [hInv _,hC,actual_native_hofer_chart_conjugates_cylinder_J α R J anchor (u z) hp]
    rw [hxy]
  refine (actual_native_symplectization_CR_iff_product_equation α R hR J hJ u a z hu ha).trans ?_
  change L domainT=j (L domainS) ↔ fderiv ℝ v z domainT=C (v z) (fderiv ℝ v z domainS)
  rw [hE domainT,hH]
  have hBi : Injective B := (actual_native_hofer_chart_product_left_inverse anchor (u z) hp).injective
  exact ⟨congrArg (fun w=>T (B w)),fun h=>hBi (hInv.injective h)⟩

/-- When the actual boundary trace lies on the specific flattened
branch, its real-coordinate value is exactly the boundary parameter
difference and its normal component is zero. -/
theorem actual_native_hofer_real_boundary_coordinate_trace
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (anchor : M) (ι : P→M) (height : ℝ) (p : P)
    (q : NativeHoferControlledOpenBallChart (nativeHoferFrozenNormalChart α R J anchor ι height p)
      (nativeHoferChartAdaptedMatrix α R J anchor ι height p) r b)
    (u : P→M) (a : P→ℝ) (β : P→P)
    {Γ : Set P}
    (hSlice : ∀ s∈ball (0:P) r,
      (q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).symm (height,ι (p+s))=(s,0))
    (hβ : ∀ z∈Γ,β z-p∈ball (0:P) r)
    (hTrace : ∀ z∈Γ,(a z,u z)=(height,ι (β z))) :
    ∀ z∈Γ,(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).symm (a z,u z)=(β z-p,0) := by
  intro z hz
  rw [hTrace z hz]
  have h := hSlice (β z-p) (hβ z hz)
  rw [show p+(β z-p)=β z by abel] at h
  exact h

#print axioms actual_native_hofer_exit_inverse_lift_hasFDerivAt
#print axioms actual_native_hofer_real_boundary_coordinate_CR_iff
#print axioms actual_native_hofer_real_boundary_coordinate_trace
end CannasHarness.Smooth.Ch11HoferNativeBoundary
