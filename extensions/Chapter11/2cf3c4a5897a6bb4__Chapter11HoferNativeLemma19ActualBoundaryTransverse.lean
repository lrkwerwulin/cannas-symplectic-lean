import CannasHarness.Chapter11HoferNativeLemma19StrictActualHeight
import CannasHarness.Chapter11HoferNativeBishopOriginalRoundOutwardFlux

/-! Boundary positivity, actual circle immersion, and transversality
in the image of the same smooth filling derivative. This uses the
positive angular convention, not boundary injectivity or winding. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "k" => nativeHoferTurn
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
def nativeHoferLemma19BoundaryDerivative (u : P→M) (r t : ℝ) : ℝ→L[ℝ]E :=
  mfderiv IR IE (u∘nativeHoferCircle r) t

theorem actual_native_bishop_original_boundary_pointwise_positive_turn_identity
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (n : ℕ) (t : ℝ) :
    Form.eval₁ α (F.projection n (nativeHoferCircle r t))
        (nativeHoferLemma19BoundaryDerivative (E:=E) (F.projection n) r t 1)=
      (k*r)*nativeHoferOriginalOutwardHeightJet r (F.height n) (nativeHoferCircle r t) := by
  let x := nativeHoferCircle r t
  let ν := nativeHoferRoundOutwardUnit r x
  have hx : x∈nativeRoundBoundary r := native_hofer_circle_radius_sq r t
  have hIn : x∈F.neighborhood n := F.roundClosed_subset n (native_hofer_circle_in_closed_disk r t)
  have hVel : nativeHoferCircleVelocity r t=(k*r) • nativeHoferQuarterTurn ν := by
    change nativeHoferQuarterTurn (k • x)=(k*r) • nativeHoferQuarterTurn (r⁻¹ • x)
    apply Prod.ext
    · change -(k*x.2)=(k*r)*(-(r⁻¹*x.2))
      field_simp [hr.ne']
    · change k*x.1=(k*r)*(r⁻¹*x.1)
      field_simp [hr.ne']
  change Form.eval₁ α (F.projection n x) (mfderiv IR IE (F.projection n∘nativeHoferCircle r) t (1:ℝ))=
    (k*r)*nativeHoferOriginalOutwardHeightJet r (F.height n) x
  rw [native_hofer_disk_boundary_actual_column (F.projection n) (F.isOpen_neighborhood n)
    (F.projection_smooth n) r t hIn,hVel]
  let C : P→L[ℝ]ℝ := (nativeHoferContactCovector α (F.projection n x)).comp
    (nativeCharacteristicDiskDerivative (E:=E) (F.projection n) x)
  have hC (v : P) : C v=Form.eval₁ α (F.projection n x) (mfderiv IP IE (F.projection n) x v) :=
    native_hofer_contact_covector_apply _ _ _
  change Form.eval₁ α (F.projection n x) (mfderiv IP IE (F.projection n) x ((k*r) • nativeHoferQuarterTurn ν))=
    (k*r)*fderiv ℝ (F.height n) x ν
  rw [←hC,map_smul,smul_eq_mul,hC,←actual_native_bishop_signed_real_identity_on_original_circle F hr hα n x ν hx]

theorem actual_native_bishop_nonconstant_original_boundary_contact_strict_and_immersed
    [T2Space M] (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (F.height n x,F.projection n x)≠(F.height n y,F.projection n y))
    (t : ℝ) :
    let x := nativeHoferCircle r t
    let B := nativeHoferLemma19BoundaryDerivative (E:=E) (F.projection n) r t
    0<Form.eval₁ α (F.projection n x) (B 1) ∧ Function.Injective B := by
  intro x B
  let C := nativeHoferContactCovector α (F.projection n x)
  have hp : 0<C (B 1) := by
    change 0<nativeHoferContactCovector α (F.projection n (nativeHoferCircle r t))
      (nativeHoferLemma19BoundaryDerivative (E:=E) (F.projection n) r t 1)
    rw [native_hofer_contact_covector_apply]
    rw [actual_native_bishop_original_boundary_pointwise_positive_turn_identity F hr hα n t]
    exact mul_pos (mul_pos native_hofer_turn_pos hr)
      (actual_native_bishop_nonconstant_original_round_strict_outward_height F hr hα hX hPos n hNC
        x (native_hofer_circle_radius_sq r t))
  have hL (p : ℝ) : C (B p)=p*C (B 1) := by
    calc
      _=C (B (p • (1:ℝ))) := by rw [smul_eq_mul,mul_one]
      _=_ := by rw [map_smul,map_smul,smul_eq_mul]
  have hpA : 0<Form.eval₁ α (F.projection n x) (B 1) := by
    rw [←native_hofer_contact_covector_apply]
    exact hp
  refine ⟨hpA,?_⟩
  intro a b hab
  have hab' : a*C (B 1)=b*C (B 1) := (hL a).symm.trans ((congrArg C hab).trans (hL b))
  exact mul_right_cancel₀ hp.ne' hab'

theorem actual_native_bishop_original_boundary_derivative_in_actual_filling_image
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V) (hKV : K⊆V)
    (n : ℕ) (t : ℝ) :
    let x := nativeHoferCircle r t
    let B := nativeHoferLemma19BoundaryDerivative (E:=E) (F.projection n) r t
    B 1∈LinearMap.range (nativeCharacteristicDiskDerivative (E:=E) ι (F.filling n x)).toLinearMap := by
  intro x B
  let v := F.filling n
  let γ := nativeHoferCircle r
  let g := v∘γ
  have hC : x∈nativeHoferRoundClosedDisk r := native_hofer_circle_in_closed_disk r t
  have hN : x∈F.neighborhood n := F.roundClosed_subset n hC
  have hI : g t∈V := hKV (F.filling_image n hC)
  have hM : MDifferentiableAt IP IE ι (g t) :=
    ((hι _ hI).contMDiffAt (hV.mem_nhds hI)).mdifferentiableAt (by simp)
  have hvD : DifferentiableAt ℝ v x :=
    (((F.filling_smooth n) _ hN).contDiffAt ((F.isOpen_neighborhood n).mem_nhds hN)).differentiableAt (by simp)
  have hγD : DifferentiableAt ℝ γ t := (native_hofer_circle_velocity_hasDerivAt r t).differentiableAt
  have hG : MDifferentiableAt IR IP g t := (hvD.comp t hγD).mdifferentiableAt
  have hEq : F.projection n∘γ=ι∘g := by
    funext t'
    exact F.boundary_filling n (γ t') (native_hofer_circle_radius_sq r t')
  have hEq' := congrArg (fun p : ℝ→M=>(show E from mfderiv IR IE p t (1:ℝ))) hEq
  have hChain : (show E from mfderiv IR IE (ι∘g) t (1:ℝ))=
      nativeCharacteristicDiskDerivative (E:=E) ι (v x) (mfderiv IR IP g t (1:ℝ)) :=
    mfderiv_comp_apply t hM hG (1:ℝ)
  exact ⟨mfderiv IR IP g t (1:ℝ),hChain.symm.trans hEq'.symm⟩

theorem actual_native_bishop_nonconstant_original_boundary_transverse_to_characteristic_filling
    [T2Space M] (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V) (hKV : K⊆V)
    (n : ℕ)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (F.height n x,F.projection n x)≠(F.height n y,F.projection n y))
    (t : ℝ) :
    let x := nativeHoferCircle r t
    let B := nativeHoferLemma19BoundaryDerivative (E:=E) (F.projection n) r t
    let T := LinearMap.range (nativeCharacteristicDiskDerivative (E:=E) ι (F.filling n x)).toLinearMap
    let c := nativeHoferContactCovector α (F.projection n x)
    B 1∈T ∧ 0<c (B 1) ∧
      ∀ w∈T, ∃ s : ℝ, ∃ z∈T,c z=0 ∧ w=s • B 1+z := by
  intro x B T c
  have hBT : B 1∈T :=
    actual_native_bishop_original_boundary_derivative_in_actual_filling_image F hV hι hKV n t
  have hP : 0<c (B 1) := by
    change 0<nativeHoferContactCovector α (F.projection n x) (B 1)
    rw [native_hofer_contact_covector_apply]
    exact (actual_native_bishop_nonconstant_original_boundary_contact_strict_and_immersed F hr hα hX hPos n hNC t).1
  refine ⟨hBT,hP,?_⟩
  intro w hw
  let s := c w / c (B 1)
  refine ⟨s,w-s • B 1,T.sub_mem hw (T.smul_mem s hBT),?_,?_⟩
  · rw [map_sub,map_smul,smul_eq_mul]
    change c w-c w / c (B 1)*c (B 1)=0
    rw [div_mul_cancel₀ _ hP.ne',sub_self]
  · rw [add_comm,sub_add_cancel]

#print axioms actual_native_bishop_original_boundary_pointwise_positive_turn_identity
#print axioms actual_native_bishop_nonconstant_original_boundary_contact_strict_and_immersed
#print axioms actual_native_bishop_original_boundary_derivative_in_actual_filling_image
#print axioms actual_native_bishop_nonconstant_original_boundary_transverse_to_characteristic_filling
end CannasHarness.Smooth.Ch11HoferNativeBoundary
