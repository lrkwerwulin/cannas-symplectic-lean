import CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Every actual common eigenline gives a TRUE continuous Circle character.
The scalar, group law, unit modulus and continuity are all DERIVED;
no continuous character is input. Finite/disconnected groups allowed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section
open Set
open scoped InnerProductSpace
namespace CannasHarness.Chapter28NativeContinuousEigencharacters
open CannasHarness.Chapter28CommutingUnitaryCommonEigenbasis
variable {H V : Type*} [Group H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (rho : H→*(V≃ₗᵢ[ℂ]V))

/-- Actual Rayleigh scalar of the unchanged full action. -/
def nativeEigenvalue (v : V) (h : H) : ℂ :=
  inner ℂ v (rho h v)/inner ℂ v v

/-- The actual scalar reconstructs the original action on the whole line. -/
theorem nativeEigenvalue_action {v : V} (hv : v∈nativeCommonEigenvectors rho) (h : H) :
    rho h v=nativeEigenvalue rho v h•v := by
  rcases hv.2 with ⟨chi,hchi⟩
  change rho h v=(_/_ : ℂ)•v
  have he : rho h v=chi h•v := hchi h
  rw [he,inner_smul_right,mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hv.1)]

/-- Identity is derived from action identity and the nonzero actual line. -/
theorem nativeEigenvalue_one {v : V} (hv : v∈nativeCommonEigenvectors rho) :
    nativeEigenvalue rho v 1=1 := by
  apply smul_left_injective ℂ hv.1
  dsimp only
  rw [← nativeEigenvalue_action rho hv, map_one]
  exact (one_smul ℂ v).symm

/-- Multiplicativity is derived from the original action group law. -/
theorem nativeEigenvalue_mul {v : V} (hv : v∈nativeCommonEigenvectors rho) (h k : H) :
    nativeEigenvalue rho v (h*k)=nativeEigenvalue rho v h*nativeEigenvalue rho v k := by
  apply smul_left_injective ℂ hv.1
  dsimp only
  rw [← nativeEigenvalue_action rho hv, map_mul]
  change rho h (rho k v)=(_*_)•v
  rw [nativeEigenvalue_action rho hv k, map_smul,nativeEigenvalue_action rho hv h,smul_smul,mul_comm]

/-- Unit modulus is a consequence of actual Hermitian isometry. -/
theorem nativeEigenvalue_norm {v : V} (hv : v∈nativeCommonEigenvectors rho) (h : H) :
    ‖nativeEigenvalue rho v h‖=1 := by
  have he := (rho h).norm_map v
  rw [nativeEigenvalue_action rho hv,norm_smul] at he
  apply (mul_right_cancel₀ (norm_ne_zero_iff.mpr hv.1))
  simpa only [one_mul] using he

variable [TopologicalSpace H]

/-- Actual continuity, without a presumed continuous scalar/eigencharacter. -/
theorem nativeEigenvalue_continuous (v : V)
    (hc : Continuous (fun h : H ↦ rho h v)) :
    Continuous (nativeEigenvalue rho v) :=
  (continuous_const.inner hc).div_const _

/-- GENUINE continuous Circle-valued monoid hom of the entire group. -/
def nativeEigencharacter (v : V) (hv : v∈nativeCommonEigenvectors rho)
    (hc : Continuous (fun h : H ↦ rho h v)) : H→ₜ*Circle where
  toFun h := ⟨nativeEigenvalue rho v h,mem_sphere_zero_iff_norm.mpr (nativeEigenvalue_norm rho hv h)⟩
  map_one' := Circle.ext (nativeEigenvalue_one rho hv)
  map_mul' h k := Circle.ext (nativeEigenvalue_mul rho hv h k)
  continuous_toFun := (nativeEigenvalue_continuous rho v hc).subtype_mk _

theorem nativeEigencharacter_value (v : V) (hv : v∈nativeCommonEigenvectors rho)
    (hc : Continuous (fun h : H ↦ rho h v)) (h : H) :
    (nativeEigencharacter rho v hv hc h : ℂ)=inner ℂ v (rho h v)/inner ℂ v v := rfl

theorem nativeEigencharacter_action (v : V) (hv : v∈nativeCommonEigenvectors rho)
    (hc : Continuous (fun h : H ↦ rho h v)) (h : H) :
    rho h v=(nativeEigencharacter rho v hv hc h : ℂ)•v := nativeEigenvalue_action rho hv h

end CannasHarness.Chapter28NativeContinuousEigencharacters
