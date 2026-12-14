import CannasHarness.Chapter30ActualNativePrincipalOddTopForm
import CannasHarness.Chapter30ActualLiteralLiouvilleSupport
import Mathlib.LinearAlgebra.Orientation

/-! A nowhere vanishing smooth native top form induces actual tangent
orientations with locally constant chart readouts, also in odd dimensions.
The signed coefficient ratio is the unique literal tensor multiplier. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Function Topology Manifold Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPrincipalOdd
open Ch30LiteralLiouville

variable {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
variable {d : ℕ}
local notation "IP" => 𝓘(ℝ,F)

def actualNativeTopOrient (W : Form F P d) (hW : ∀ z,W z≠0) (z : P) :
    Orientation ℝ (TangentSpace IP z) (Fin d) :=
  rayOfNeZero ℝ (W z).toAlternatingMap (fun h=>hW z (ContinuousAlternatingMap.toAlternatingMap_injective h))

def actualNativeTopChartTangentEquiv (p : P) (x : F) (hx : x∈(chartAt F p).target) :
    TangentSpace IP ((chartAt F p).symm x) ≃ₗ[ℝ]F :=
  (LinearEquiv.ofBijective
    (show F→L[ℝ]F from mfderiv IP IP (chartAt F p).symm x).toLinearMap
    (actual_original_inverse_chart_derivative_bijective p x hx)).symm

theorem actual_native_top_inChart_nonzero (W : Form F P d) (hW : ∀ z,W z≠0)
    (p : P) (x : F) (hx : x∈(chartAt F p).target) :
    Form.inChart W p x ≠ 0 := by
  intro h
  let c := (chartAt F p).symm
  let D : F→L[ℝ]F := mfderiv IP IP c x
  have hSurj : Surjective D := (actual_original_inverse_chart_derivative_bijective p x hx).2
  apply hW (c x)
  ext v
  choose u hu using fun j=>hSurj (v j)
  have hv : D∘u=v := funext hu
  have he := DFunLike.congr_fun h u
  change W (c x) (D∘u)=0 at he
  rwa [hv] at he

theorem actual_native_top_orientation_chart_readout (W : Form F P d)
    (hW : ∀ z,W z≠0) (p : P) (x : F) (hx : x∈(chartAt F p).target) :
    Orientation.map (Fin d) (actualNativeTopChartTangentEquiv p x hx)
      (actualNativeTopOrient W hW ((chartAt F p).symm x)) =
      rayOfNeZero ℝ (Form.inChart W p x).toAlternatingMap
        (fun h=>actual_native_top_inChart_nonzero W hW p x hx
          (ContinuousAlternatingMap.toAlternatingMap_injective h)) := by
  rw [actualNativeTopOrient,Orientation.map_apply]
  rfl

omit [FiniteDimensional ℝ F] in
theorem actual_native_top_equal_positive_ray
    (b : Basis (Fin d) ℝ F) (U V : F [⋀^Fin d]→ₗ[ℝ]ℝ)
    (hU : U≠0) (hV : V≠0) (hP : 0 < U b * V b) :
    rayOfNeZero ℝ U hU = rayOfNeZero ℝ V hV := by
  have hp : 0<U b/V b := div_pos_iff.mpr (mul_pos_iff.mp hP)
  have hV' : V b ≠ 0 := right_ne_zero_of_mul hP.ne'
  have he : U=(U b/V b) • V := by
    calc
      U = U b • b.det := U.eq_smul_basis_det b
      _ = (U b / V b) • (V b • b.det) := by rw [smul_smul,div_mul_cancel₀ _ hV']
      _ = _ := congrArg (fun C : F [⋀^Fin d]→ₗ[ℝ]ℝ => (U b / V b) • C)
        (V.eq_smul_basis_det b).symm
  apply (ray_eq_iff hU hV).mpr
  rw [he]
  exact SameRay.sameRay_pos_smul_left V hp

theorem actual_native_top_orientation_chart_locally_constant
    (hD : Module.finrank ℝ F=d) (W : Form F P d) (hW : ∀ z,W z≠0)
    (hS : W.IsSmooth) (p : P) (x : F) (hx : x∈(chartAt F p).target) :
    ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ ∃ hU : U⊆(chartAt F p).target,
      ∃ o : Orientation ℝ F (Fin d), ∀ y (hy : y∈U),
        Orientation.map (Fin d) (actualNativeTopChartTangentEquiv p y (hU hy))
          (actualNativeTopOrient W hW ((chartAt F p).symm y)) = o := by
  let b := Module.finBasisOfFinrankEq ℝ F hD
  let f := fun y => Form.inChart W p y b
  have hf : ContinuousAt f x :=
    ((continuous_eval_const (b : Fin d→F)).comp_continuousOn (hS p).continuousOn).continuousAt
      ((chartAt F p).open_target.mem_nhds hx)
  have hne : f x≠0 := ((Form.inChart W p x).toAlternatingMap.map_basis_ne_zero_iff b).mpr
    (fun h => actual_native_top_inChart_nonzero W hW p x hx
      (ContinuousAlternatingMap.toAlternatingMap_injective h))
  have hn : {y : F | 0 < f y * f x}∈𝓝 x :=
    (hf.mul continuousAt_const).preimage_mem_nhds (Ioi_mem_nhds (mul_self_pos.mpr hne))
  obtain ⟨U,hU,hO,hI⟩ := mem_nhds_iff.mp
    (inter_mem ((chartAt F p).open_target.mem_nhds hx) hn)
  let hT : U⊆(chartAt F p).target := fun y hy=>(hU hy).1
  refine ⟨U,hO,hI,hT,
    Orientation.map (Fin d) (actualNativeTopChartTangentEquiv p x hx)
      (actualNativeTopOrient W hW ((chartAt F p).symm x)),?_⟩
  intro y hy
  rw [actual_native_top_orientation_chart_readout,actual_native_top_orientation_chart_readout]
  exact actual_native_top_equal_positive_ray b _ _ _ _ (hU hy).2

/-- Dimension input pointwise permits the genuine empty reference level without
pretending its model always has the dimension of a nonempty level. -/
def actualNativeOrientedTopRatio (hD : ∀ _ : P, Module.finrank ℝ F=d)
    (W U : Form F P d) (z : P) : ℝ :=
  let b := Module.finBasisOfFinrankEq ℝ F (hD z)
  U z b / W z b

omit [IsManifold 𝓘(ℝ,F) ∞ P] in
theorem actual_native_top_ratio_eq_of_tensor
    (hD : ∀ _ : P,Module.finrank ℝ F=d) (W U : Form F P d) (hW : ∀ z,W z≠0)
    (z : P) (r : ℝ) (h : U z = r • W z) :
    actualNativeOrientedTopRatio hD W U z = r := by
  let b := Module.finBasisOfFinrankEq ℝ F (hD z)
  have hWt : W z b ≠ 0 :=
    ((W z).toAlternatingMap.map_basis_ne_zero_iff b).mpr
      (fun h0 => hW z (ContinuousAlternatingMap.toAlternatingMap_injective h0))
  change U z b / W z b=r
  rw [h,ContinuousAlternatingMap.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hWt]

omit [IsManifold 𝓘(ℝ,F) ∞ P] in
theorem actual_native_top_ratio_tensor
    (hD : ∀ _ : P,Module.finrank ℝ F=d) (W U : Form F P d) (hW : ∀ z,W z≠0) (z : P) :
    U z = actualNativeOrientedTopRatio hD W U z • W z := by
  let b := Module.finBasisOfFinrankEq ℝ F (hD z)
  have hWt : W z b ≠ 0 :=
    ((W z).toAlternatingMap.map_basis_ne_zero_iff b).mpr
      (fun h0 => hW z (ContinuousAlternatingMap.toAlternatingMap_injective h0))
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change (U z).toAlternatingMap = (U z b / W z b) • (W z).toAlternatingMap
  rw [(U z).toAlternatingMap.eq_smul_basis_det b,(W z).toAlternatingMap.eq_smul_basis_det b,
    smul_smul]
  change U z b • b.det = (U z b / W z b * W z b) • b.det
  rw [div_mul_cancel₀ _ hWt]

omit [IsManifold 𝓘(ℝ,F) ∞ P] in
theorem actual_native_top_ratio_chart_mul
    (hD : ∀ _ : P,Module.finrank ℝ F=d) (W U : Form F P d) (hW : ∀ z,W z≠0)
    (p : P) (y : F) (v : Fin d→F) :
    Form.inChart U p y v=
      actualNativeOrientedTopRatio hD W U ((chartAt F p).symm y)*Form.inChart W p y v := by
  let c := (chartAt F p).symm
  let D : F→L[ℝ]F := mfderiv IP IP c y
  change U (c y) (D∘v)=actualNativeOrientedTopRatio hD W U (c y)* W (c y) (D∘v)
  rw [actual_native_top_ratio_tensor hD W U hW (c y)]
  rfl

theorem actual_native_top_ratio_continuous
    (hD : ∀ _ : P,Module.finrank ℝ F=d) (W U : Form F P d) (hW : ∀ z,W z≠0)
    (hWs : W.IsSmooth) (hUs : U.IsSmooth) :
    Continuous (actualNativeOrientedTopRatio hD W U) := by
  rw [continuous_iff_continuousAt]
  intro x
  let b := Module.finBasisOfFinrankEq ℝ F (hD x)
  let c := chartAt F x
  let a := fun y=>Form.inChart U x y b
  let w := fun y=>Form.inChart W x y b
  let g := fun y=>a y/w y
  have hx : x∈c.source := mem_chart_source F x
  have hcx : c x∈c.target := c.map_source hx
  have ha : ContinuousOn a c.target :=
    (continuous_eval_const (b : Fin d→F)).comp_continuousOn (hUs x).continuousOn
  have hw : ContinuousOn w c.target :=
    (continuous_eval_const (b : Fin d→F)).comp_continuousOn (hWs x).continuousOn
  have hn (y : F) (hy : y∈c.target) : w y≠0 :=
    ((Form.inChart W x y).toAlternatingMap.map_basis_ne_zero_iff b).mpr
      (fun h0=>actual_native_top_inChart_nonzero W hW x y hy
        (ContinuousAlternatingMap.toAlternatingMap_injective h0))
  have hg : ContinuousOn g c.target := ha.div hw hn
  have hgc : ContinuousAt (g∘c) x :=
    (hg.continuousAt (c.open_target.mem_nhds hcx)).comp
      (c.continuousOn.continuousAt (c.open_source.mem_nhds hx))
  apply hgc.congr
  filter_upwards [c.open_source.mem_nhds hx] with z hz
  have hzA : a (c z)=actualNativeOrientedTopRatio hD W U (c.symm (c z))*w (c z) :=
    actual_native_top_ratio_chart_mul hD W U hW x (c z) b
  rw [c.left_inv hz] at hzA
  change a (c z) / w (c z) = _
  rw [hzA,mul_div_cancel_right₀ _ (hn _ (c.map_source hz))]

#print axioms actual_native_top_inChart_nonzero
#print axioms actual_native_top_orientation_chart_readout
#print axioms actual_native_top_equal_positive_ray
#print axioms actual_native_top_orientation_chart_locally_constant
#print axioms actual_native_top_ratio_eq_of_tensor
#print axioms actual_native_top_ratio_tensor
#print axioms actual_native_top_ratio_chart_mul
#print axioms actual_native_top_ratio_continuous
end CannasHarness.Smooth.Ch30ActualPrincipalOdd
