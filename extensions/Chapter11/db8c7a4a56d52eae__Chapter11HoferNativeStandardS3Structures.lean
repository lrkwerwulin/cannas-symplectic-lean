import CannasHarness.Chapter11HoferNativeSphereTangentLift
import CannasHarness.Chapter11ViterboActualR4ComplexStructure
import CannasHarness.Chapter11HoferNativeEntirePlaneZeroHorizontalConstancy

/-! The literal earlier standard contact form, not a rescaled
substitute. Its native Reeb field is lifted from 2Jp and its
compatible complex structure from the exact ambient J. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
set_option synthInstance.maxHeartbeats 480000
noncomputable section
open Set Filter Function Metric Topology Manifold Bundle
open scoped ContDiff Manifold RealInnerProductSpace ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeStandardS3
open Ch11ActualStandardS3Radial Ch11ViterboActualR4ComplexStructure
open Ch11ActualRadialLiouville Ch27NativePullback Ch16LocalExteriorCalculus
open Ch11HoferNativeSphereTangentLift Ch11HoferEnergy
local notation "S" => NativeWeinsteinS3
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IA" => 𝓘(ℝ,E₄)
local notation "J₀" => actualViterboStandardJ
local notation "α₀" => actualWeinsteinStandardAlphaS3
local notation "D" => nativeHoferSpherePush (n:=3)

def nativeHoferS3DistinguishedPoint : S :=
  ⟨EuclideanSpace.single (2:Fin 4) (1:ℝ),by
    rw [mem_sphere_zero_iff_norm]
    change ‖(PiLp.single (2:ENNReal) (β:=fun _ : Fin 4=>ℝ) (2:Fin 4) (1:ℝ) : E₄)‖=1
    rw [PiLp.norm_single,norm_one]⟩

local notation "o" => nativeHoferS3DistinguishedPoint

theorem native_hofer_S3_standard_J_skew (v w : E₄) :
    inner ℝ v (J₀ w) = -inner ℝ (J₀ v) w := by
  rw [real_inner_comm (J₀ w) v,actual_viterbo_standard_J_symplectic_pairing,
    actual_viterbo_standard_J_symplectic_pairing,actual_weinstein_omega_R4_eval,actual_weinstein_omega_R4_eval]
  ring

theorem native_hofer_S3_standard_J_orthogonal (v : E₄) : inner ℝ v (J₀ v)=0 := by
  have h := native_hofer_S3_standard_J_skew v v
  have hcomm : inner ℝ (J₀ v) v=inner ℝ v (J₀ v) := real_inner_comm v (J₀ v)
  rw [hcomm] at h
  linarith

theorem native_hofer_S3_standard_J_inner (v w : E₄) :
    inner ℝ (J₀ v) (J₀ w)=inner ℝ v w := by
  calc
    inner ℝ (J₀ v) (J₀ w) = -inner ℝ (J₀ (J₀ v)) w := native_hofer_S3_standard_J_skew (J₀ v) w
    _ = _ := by rw [actual_viterbo_standard_J_square,inner_neg_left,neg_neg]

theorem native_hofer_S3_standard_alpha_smooth : actualWeinsteinStandardAlphaS3.IsSmooth :=
  native_pullback_smooth ((↑):S→E₄) (contMDiff_coe_sphere (n:=3)) _
    (actual_weinstein_liouville_smooth actualWeinsteinOmegaR4)

theorem native_hofer_S3_standard_alpha_eval (p : S) (u : E₃) :
    Form.eval₁ α₀ p u=(1/2:ℝ)*inner ℝ (J₀ p.val) (D p u) := by
  have h : Form.eval₁ α₀ p u=Form.eval₁ (actualWeinsteinLiouville actualWeinsteinOmegaR4) p.val (D p u) := by
    change actualWeinsteinLiouville actualWeinsteinOmegaR4 p.val
      (fun i=>(D p) (![u] i))=actualWeinsteinLiouville actualWeinsteinOmegaR4 p.val ![D p u]
    apply congrArg (actualWeinsteinLiouville actualWeinsteinOmegaR4 p.val)
    funext i
    fin_cases i
    rfl
  rw [h,actual_weinstein_liouville_eval,actual_viterbo_standard_J_symplectic_pairing]

theorem native_hofer_S3_standard_exterior_eval (p : S) (u v : E₃) :
    Form.eval₂ (Form.exteriorDerivative α₀) p u v=inner ℝ (J₀ (D p u)) (D p v) := by
  let i : S→E₄ := Subtype.val
  let L := actualWeinsteinLiouville actualWeinsteinOmegaR4
  have hi : ContMDiff IS IA ∞ i := contMDiff_coe_sphere (n:=3)
  have h := exteriorDerivative_pullback_onOpen i isOpen_univ hi.contMDiffOn L
    (actual_weinstein_liouville_smooth actualWeinsteinOmegaR4) p (mem_univ p)
  change Form.exteriorDerivative α₀ p=
    (Form.exteriorDerivative L p.val).compContinuousLinearMap (D p) at h
  rw [show Form.exteriorDerivative L p.val=actualWeinsteinOmegaR4 from
    actual_weinstein_liouville_exterior _ _] at h
  rw [actual_viterbo_standard_J_symplectic_pairing]
  change (Form.exteriorDerivative α₀ p) (![u,v] : Fin 2→E₃)=actualWeinsteinOmegaR4 ![D p u,D p v]
  rw [h]
  change actualWeinsteinOmegaR4 (fun j=>D p (![u,v] j))=_
  apply congrArg actualWeinsteinOmegaR4
  funext j
  fin_cases j <;> rfl

def nativeHoferStandardS3Reeb : SmoothVectorField E₃ S where
  atPoint p := nativeHoferSphereLift (n:=3) o p ((2:ℝ) • J₀ p.val)
  smooth := native_hofer_sphere_lift_section_smooth (n:=3) o (fun p=>(2:ℝ) • J₀ p.val)
    (((2:ℝ) • J₀ : E₄→L[ℝ]E₄).contDiff.contMDiff.comp (contMDiff_coe_sphere (n:=3)))

local notation "R₀" => nativeHoferStandardS3Reeb

theorem native_hofer_S3_reeb_push (p : S) : D p (nativeHoferStandardS3Reeb.atPoint p)=(2:ℝ) • J₀ p.val := by
  change D p (nativeHoferSphereLift (n:=3) o p ((2:ℝ) • J₀ p.val))=_
  apply native_hofer_sphere_push_lift_of_orthogonal
  rw [real_inner_smul_right,native_hofer_S3_standard_J_orthogonal,mul_zero]

theorem native_hofer_S3_standard_is_normalized_Reeb : IsReebVectorField α₀ R₀ := by
  intro p
  constructor
  · rw [native_hofer_S3_standard_alpha_eval,native_hofer_S3_reeb_push,real_inner_smul_right,
      native_hofer_S3_standard_J_inner,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp p.property]
    norm_num
  · intro v
    rw [native_hofer_S3_standard_exterior_eval,native_hofer_S3_reeb_push,map_smul,
      actual_viterbo_standard_J_square,real_inner_smul_left,inner_neg_left,
      native_hofer_sphere_push_orthogonal p v,neg_zero,mul_zero]

def nativeHoferStandardS3J : S→E₃→L[ℝ]E₃ :=
  nativeHoferSphereLiftedEndomorphism (n:=3) o J₀

local notation "J" => nativeHoferStandardS3J

theorem native_hofer_S3_standard_J_bundle_continuous :
    Continuous (fun w : TangentBundle IS S=>
      (⟨w.proj,J w.proj w.2⟩ : TangentBundle IS S)) :=
  native_hofer_sphere_lifted_endomorphism_continuous (n:=3) o J₀

theorem native_hofer_S3_J_push_of_horizontal (p : S) (v : E₃)
    (hv : Form.eval₁ α₀ p v=0) : D p (J p v)=J₀ (D p v) := by
  change D p (nativeHoferSphereLift (n:=3) o p (J₀ (D p v)))=J₀ (D p v)
  apply native_hofer_sphere_push_lift_of_orthogonal
  rw [native_hofer_S3_standard_J_skew]
  rw [native_hofer_S3_standard_alpha_eval] at hv
  linarith

theorem native_hofer_S3_J_horizontal (p : S) (v : E₃)
    (hv : Form.eval₁ α₀ p v=0) : Form.eval₁ α₀ p (J p v)=0 := by
  rw [native_hofer_S3_standard_alpha_eval,native_hofer_S3_J_push_of_horizontal p v hv,
    native_hofer_S3_standard_J_inner,native_hofer_sphere_push_orthogonal p v,mul_zero]

theorem native_hofer_S3_J_square (p : S) (v : E₃)
    (hv : Form.eval₁ α₀ p v=0) : J p (J p v)=-v := by
  apply mfderiv_coe_sphere_injective (n:=3) p
  change D p (J p (J p v))=D p (-v)
  rw [native_hofer_S3_J_push_of_horizontal p _ (native_hofer_S3_J_horizontal p v hv),
    native_hofer_S3_J_push_of_horizontal p _ hv,actual_viterbo_standard_J_square,map_neg]

theorem native_hofer_S3_J_strict_positive (p : S) (v : E₃)
    (hv : Form.eval₁ α₀ p v=0) (h0 : v≠0) :
    0<Form.eval₂ (Form.exteriorDerivative α₀) p v (J p v) := by
  rw [native_hofer_S3_standard_exterior_eval,native_hofer_S3_J_push_of_horizontal p _ hv,
    real_inner_self_eq_norm_sq,actual_viterbo_standard_J_norm]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro he
  apply h0
  apply mfderiv_coe_sphere_injective (n:=3) p
  change D p v=D p 0
  rw [he,map_zero]

#print axioms native_hofer_S3_standard_alpha_eval
#print axioms native_hofer_S3_standard_exterior_eval
#print axioms native_hofer_S3_standard_is_normalized_Reeb
#print axioms native_hofer_S3_standard_J_bundle_continuous
#print axioms native_hofer_S3_J_square
#print axioms native_hofer_S3_J_strict_positive
end CannasHarness.Smooth.Ch11HoferNativeStandardS3
