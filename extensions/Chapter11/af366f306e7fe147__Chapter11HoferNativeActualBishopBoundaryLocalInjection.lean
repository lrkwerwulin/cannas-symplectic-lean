import CannasHarness.Chapter11HoferNativeActualRoundBoundaryTransverseJet
import CannasHarness.Chapter11HoferNativeControlledOpenBallChart

/-! A genuine observation of the lifted map by height and one
fixed chart covector has the triangular boundary jet. Its actual
strict derivative gives local injectivity by a norm estimate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 27500000
set_option synthInstance.maxHeartbeats 1650000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

theorem native_hofer_actual_invertible_strict_real_derivative_gives_open_local_injectivity
    {f : P→P} {p : P} {L : P≃L[ℝ]P} (h : HasStrictFDerivAt f L.toContinuousLinearMap p) :
    ∃ V : Set P,IsOpen V ∧ p∈V ∧ InjOn f V := by
  let D := L.symm.toContinuousLinearMap
  let m := ‖D‖+1
  have hm : 0<m := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hDm : ‖D‖≤m := le_add_of_nonneg_right zero_le_one
  let ε := 1/(2*m)
  have hε : 0<ε := one_div_pos.mpr (mul_pos (by norm_num) hm)
  have hScale : m*ε=1/2 := by
    calc
      _=m*((2*m)⁻¹) := congrArg (fun v:ℝ=>m*v) (one_div _)
      _=(2:ℝ)⁻¹ := by rw [mul_inv_rev,←mul_assoc,mul_inv_cancel₀ hm.ne',one_mul]
      _=_ := (one_div _).symm
  have hNear := h.isLittleO.def hε
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨ball p δ,isOpen_ball,mem_ball_self hδ,?_⟩
  intro x hx y hy hf
  have hxy : (x,y)∈ball (p,p) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hx,hy⟩
  have hSmall := hBall hxy
  change ‖f x-f y-L (x-y)‖≤ε*‖x-y‖ at hSmall
  rw [hf,sub_self,zero_sub,norm_neg] at hSmall
  have hInv : ‖x-y‖≤m*‖L (x-y)‖ := by
    calc
      _=‖D (L (x-y))‖ := congrArg norm (L.symm_apply_apply (x-y)).symm
      _≤‖D‖*‖L (x-y)‖ := D.le_opNorm _
      _≤_ := mul_le_mul_of_nonneg_right hDm (norm_nonneg _)
  have hDone := hInv.trans (mul_le_mul_of_nonneg_left hSmall hm.le)
  rw [←mul_assoc,hScale] at hDone
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith only [hDone]) (norm_nonneg _)))

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem native_hofer_actual_pair_local_injectivity_from_chart_covector_jet
    {a : P→ℝ} {u : P→M} {p : P}
    (ha : ContDiffAt ℝ ∞ a p) (hu : ContMDiffAt IP IE ∞ u p)
    (c : E→L[ℝ]ℝ)
    (hD : Function.Injective ((fderiv ℝ a p).prod (c.comp (mfderiv IP IE u p)))) :
    ∃ V : Set P,IsOpen V ∧ p∈V ∧ InjOn (fun x=>(a x,u x)) V := by
  let χ := extChartAt IE (u p)
  let w : P→E := χ∘u
  let f : P→P := fun x=>(a x,c (w x))
  let D : P→L[ℝ]P := (fderiv ℝ a p).prod (c.comp (mfderiv IP IE u p))
  have hχ : ContMDiffAt IE IE ∞ χ (u p) := contMDiffAt_extChartAt
  have hw : ContDiffAt ℝ ∞ w p := (hχ.comp p hu).contDiffAt
  have hfd : ContDiffAt ℝ ∞ f p := ha.prodMk (c.contDiff.contDiffAt.comp p hw)
  have hχD : (show E→L[ℝ]E from mfderiv IE IE χ (u p))=ContinuousLinearMap.id ℝ E :=
    mfderiv_extChartAt_self
  have hWD : fderiv ℝ w p=mfderiv IP IE u p := by
    have hC : (show P→L[ℝ]E from mfderiv IP IE w p)=
        (show E→L[ℝ]E from mfderiv IE IE χ (u p)).comp
          (show P→L[ℝ]E from mfderiv IP IE u p) :=
      mfderiv_comp p (hχ.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
    have hFD : (show P→L[ℝ]E from mfderiv IP IE w p)=fderiv ℝ w p := mfderiv_eq_fderiv
    calc
      _=_ := hFD.symm
      _=_ := hC
      _=_ := by rw [hχD,ContinuousLinearMap.id_comp]
  have hwD : HasFDerivAt w (mfderiv IP IE u p) p := by
    rw [←hWD]
    exact (hw.differentiableAt (by simp)).hasFDerivAt
  have hfD : HasFDerivAt f D p :=
    (ha.differentiableAt (by simp)).hasFDerivAt.prodMk (c.hasFDerivAt.comp p hwD)
  have hDL : Function.Bijective D.toLinearMap :=
    ⟨hD,LinearMap.injective_iff_surjective.mp hD⟩
  let L := (LinearEquiv.ofBijective D.toLinearMap hDL).toContinuousLinearEquiv
  have hDL' : L.toContinuousLinearMap=D := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hStr : HasStrictFDerivAt f L.toContinuousLinearMap p := by
    rw [hDL']
    exact hfd.hasStrictFDerivAt' hfD (by simp)
  obtain ⟨V,hV,hp,hI⟩ := native_hofer_actual_invertible_strict_real_derivative_gives_open_local_injectivity hStr
  refine ⟨V,hV,hp,?_⟩
  intro x hx y hy hxy
  exact hI hx hy (congrArg (fun z : ℝ×M=>(z.1,c (χ z.2))) hxy)

variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_nonconstant_true_boundary_has_open_lift_local_injectivity
    [T2Space M] (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (F.height n x,F.projection n x)≠(F.height n y,F.projection n y))
    (p : P) (hp : p∈nativeRoundBoundary r) :
    ∃ V : Set P,IsOpen V ∧ p∈V ∧ InjOn (fun x=>(F.height n x,F.projection n x)) V := by
  have hU : p∈F.neighborhood n :=
    F.roundClosed_subset n (show nativeHoferRadiusSq p≤r^2 from (show nativeHoferRadiusSq p=r^2 from hp).le)
  have hNh := (F.isOpen_neighborhood n).mem_nhds hU
  exact native_hofer_actual_pair_local_injectivity_from_chart_covector_jet
    (((F.height_smooth n) p hU).contDiffAt hNh)
    (((F.projection_smooth n) p hU).contMDiffAt hNh)
    (nativeHoferContactCovector α (F.projection n p))
    (actual_native_bishop_closed_round_boundary_height_contact_pair_jet_injective F hr hα hX hPos n hNC p hp)

#print axioms native_hofer_actual_invertible_strict_real_derivative_gives_open_local_injectivity
#print axioms native_hofer_actual_pair_local_injectivity_from_chart_covector_jet
#print axioms actual_native_bishop_nonconstant_true_boundary_has_open_lift_local_injectivity
end CannasHarness.Smooth.Ch11HoferNativeBubble
