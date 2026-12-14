import CannasHarness.Chapter11HoferNativeActualClosedCollarHeightIsolation
import CannasHarness.Chapter11HoferNativeBishopOriginalRoundOutwardFlux

/-! Real, signed native boundary data furnish a two-dimensional
transverse jet: height measures the normal, the actual contact
covector measures the tangent, and height has zero tangent jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26500000
set_option synthInstance.maxHeartbeats 1650000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "k" => nativeHoferTurn
local notation "Q" => nativeHoferQuarterTurn

theorem native_hofer_true_circle_velocity_is_positive_scaled_normal_tangent
    {r : ℝ} (hr : 0<r) (t : ℝ) :
    nativeHoferCircleVelocity r t=(k*r) • Q (nativeHoferRoundOutwardUnit r (nativeHoferCircle r t)) := by
  let x := nativeHoferCircle r t
  change Q (k • x)=(k*r) • Q (r⁻¹ • x)
  apply Prod.ext
  · change -(k*x.2)=(k*r)*(-(r⁻¹*x.2))
    field_simp [hr.ne']
  · change k*x.1=(k*r)*(r⁻¹*x.1)
    field_simp [hr.ne']

theorem native_hofer_true_round_outward_unit_cartesian_radius_sq
    {r : ℝ} (hr : 0<r) {x : P} (hx : x∈nativeRoundBoundary r) :
    nativeHoferRadiusSq (nativeHoferRoundOutwardUnit r x)=1 := by
  change (r⁻¹*x.1)^2+(r⁻¹*x.2)^2=1
  have h : x.1^2+x.2^2=r^2 := hx
  calc
    _=(r⁻¹)^2*(x.1^2+x.2^2) := by ring
    _=1 := by rw [h,←mul_pow,inv_mul_cancel₀ hr.ne',one_pow]

theorem native_hofer_actual_unit_vector_normal_tangent_expansion
    {n : P} (hn : nativeHoferRadiusSq n=1) (w : P) :
    (n.1*w.1+n.2*w.2) • n+(n.1*w.2-n.2*w.1) • Q n=w := by
  have h : n.1^2+n.2^2=1 := hn
  apply Prod.ext
  · change (n.1*w.1+n.2*w.2)*n.1+(n.1*w.2-n.2*w.1)*(-n.2)=w.1
    calc
      _=w.1*(n.1^2+n.2^2) := by ring
      _=_ := by rw [h,mul_one]
  · change (n.1*w.1+n.2*w.2)*n.2+(n.1*w.2-n.2*w.1)*n.1=w.2
    calc
      _=w.2*(n.1^2+n.2^2) := by ring
      _=_ := by rw [h,mul_one]

theorem native_hofer_actual_unit_triangular_height_contact_pair_jet_injective
    (A B : P→L[ℝ]ℝ) {n : P} (hn : nativeHoferRadiusSq n=1) (ha : 0<A n)
    (hT : A (Q n)=0) (hb : 0<B (Q n)) :
    Function.Injective (A.prod B) := by
  have hK (w : P) (hw : (A.prod B) w=0) : w=0 := by
    let s := n.1*w.1+n.2*w.2
    let t := n.1*w.2-n.2*w.1
    have hW : w=s • n+t • Q n := (native_hofer_actual_unit_vector_normal_tangent_expansion hn w).symm
    have hA : A w=0 := congrArg (Prod.fst : P→ℝ) hw
    have hB : B w=0 := congrArg (Prod.snd : P→ℝ) hw
    rw [hW,map_add,map_smul,map_smul,hT,smul_zero,add_zero,smul_eq_mul] at hA
    have hs : s=0 := (mul_eq_zero.mp hA).resolve_right ha.ne'
    have hWt : w=t • Q n := by simpa only [hs,zero_smul,zero_add] using hW
    rw [hWt,map_smul,smul_eq_mul] at hB
    have ht : t=0 := (mul_eq_zero.mp hB).resolve_right hb.ne'
    rw [hWt,ht,zero_smul]
  intro x y hxy
  exact sub_eq_zero.mp (hK (x-y) (by rw [map_sub,hxy,sub_self]))

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_constant_boundary_height_jet_kills_true_round_tangent
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (n : ℕ) (x : P) (hx : x∈nativeRoundBoundary r) :
    fderiv ℝ (F.height n) x (Q (nativeHoferRoundOutwardUnit r x))=0 := by
  obtain ⟨t,_,ht⟩ := native_hofer_actual_round_boundary_has_one_turn_parameter hr hx
  subst x
  let x := nativeHoferCircle r t
  let a := F.height n
  let u := F.neighborhood n
  have hxU : x∈u := F.roundClosed_subset n (native_hofer_circle_in_closed_disk r t)
  have ha : DifferentiableAt ℝ a x :=
    (((F.height_smooth n) x hxU).contDiffAt ((F.isOpen_neighborhood n).mem_nhds hxU)).differentiableAt (by simp)
  have hDer : HasDerivAt (a∘nativeHoferCircle r) (fderiv ℝ a x (nativeHoferCircleVelocity r t)) t :=
    ha.hasFDerivAt.comp_hasDerivAt t (native_hofer_circle_velocity_hasDerivAt r t)
  have hCon : a∘nativeHoferCircle r=(fun _ : ℝ=>F.boundaryHeight n) :=
    funext (fun s=>F.disk_constant_height n (nativeHoferCircle r s) (native_hofer_circle_radius_sq r s))
  have he : HasDerivAt (a∘nativeHoferCircle r) 0 t := by
    rw [hCon]
    exact hasDerivAt_const _ _
  have hV := hDer.unique he
  rw [native_hofer_true_circle_velocity_is_positive_scaled_normal_tangent hr t,map_smul,smul_eq_mul] at hV
  exact (mul_eq_zero.mp hV).resolve_left (mul_pos native_hofer_turn_pos hr).ne'

theorem actual_native_bishop_closed_round_boundary_height_contact_pair_jet_injective
    [T2Space M] (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (F.height n x,F.projection n x)≠(F.height n y,F.projection n y))
    (x : P) (hx : x∈nativeRoundBoundary r) :
    Function.Injective ((fderiv ℝ (F.height n) x).prod
      ((nativeHoferContactCovector α (F.projection n x)).comp
        (nativeCharacteristicDiskDerivative (E:=E) (F.projection n) x))) := by
  let ν := nativeHoferRoundOutwardUnit r x
  let A := fderiv ℝ (F.height n) x
  let B := (nativeHoferContactCovector α (F.projection n x)).comp
    (nativeCharacteristicDiskDerivative (E:=E) (F.projection n) x)
  have hA : 0<A ν := actual_native_bishop_nonconstant_original_round_strict_outward_height F hr hα hX hPos n hNC x hx
  have hAT : A (Q ν)=0 := actual_native_bishop_constant_boundary_height_jet_kills_true_round_tangent F hr n x hx
  have hE : B (Q ν)=Form.eval₁ α (F.projection n x) (mfderiv IP IE (F.projection n) x (Q ν)) :=
    native_hofer_contact_covector_apply _ _ _
  have hB : 0<B (Q ν) := by
    rw [hE,←actual_native_bishop_signed_real_identity_on_original_circle F hr hα n x ν hx]
    exact hA
  exact native_hofer_actual_unit_triangular_height_contact_pair_jet_injective A B
    (native_hofer_true_round_outward_unit_cartesian_radius_sq hr hx) hA hAT hB

#print axioms native_hofer_true_circle_velocity_is_positive_scaled_normal_tangent
#print axioms native_hofer_true_round_outward_unit_cartesian_radius_sq
#print axioms native_hofer_actual_unit_vector_normal_tangent_expansion
#print axioms native_hofer_actual_unit_triangular_height_contact_pair_jet_injective
#print axioms actual_native_bishop_constant_boundary_height_jet_kills_true_round_tangent
#print axioms actual_native_bishop_closed_round_boundary_height_contact_pair_jet_injective
end CannasHarness.Smooth.Ch11HoferNativeBubble
