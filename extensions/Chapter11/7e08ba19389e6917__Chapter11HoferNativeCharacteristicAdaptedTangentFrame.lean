import CannasHarness.Chapter11HoferNativeActualCharacteristicBoundaryPatch
import Mathlib.LinearAlgebra.Projection

/-! At a genuinely regular boundary point, exact continuous linear
target coordinates put its actual boundary tangent in the real
plane and make the actual cylindrical J the standard quarter-turn.
Applied separately to every inherited Cayley boundary trace. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble

section Frame
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def nativeTotallyRealTangentFrame (L : Submodule ℝ F) (J : F→L[ℝ]F)
    (hJi : Injective J) (hL : IsCompl L (L.map J.toLinearMap)) : (L×L)≃L[ℝ]F :=
  (((LinearEquiv.refl ℝ L).prodCongr (Submodule.equivMapOfInjective J.toLinearMap hJi L)).trans
    (Submodule.prodEquivOfIsCompl L (L.map J.toLinearMap) hL)).toContinuousLinearEquiv

theorem native_totally_real_tangent_frame_apply (L : Submodule ℝ F) (J : F→L[ℝ]F)
    (hJi : Injective J) (hL : IsCompl L (L.map J.toLinearMap)) (v : L×L) :
    nativeTotallyRealTangentFrame L J hJi hL v=(v.1:F)+J v.2 := rfl

theorem native_totally_real_tangent_frame_quarter_turn (L : Submodule ℝ F) (J : F→L[ℝ]F)
    (hJi : Injective J) (hL : IsCompl L (L.map J.toLinearMap))
    (hJ₂ : ∀ v,J (J v)=-v) (v : L×L) :
    J (nativeTotallyRealTangentFrame L J hJi hL v)=
      nativeTotallyRealTangentFrame L J hJi hL (-v.2,v.1) := by
  rw [native_totally_real_tangent_frame_apply,native_totally_real_tangent_frame_apply,map_add,hJ₂]
  exact add_comm _ _

theorem native_totally_real_tangent_frame_real_part (L : Submodule ℝ F) (J : F→L[ℝ]F)
    (hJi : Injective J) (hL : IsCompl L (L.map J.toLinearMap)) (v : L×L) :
    nativeTotallyRealTangentFrame L J hJi hL v∈L ↔ v.2=0 := by
  let A := nativeTotallyRealTangentFrame L J hJi hL
  change A v∈L ↔ v.2=0
  constructor
  · intro h
    let w : L := ⟨A v,h⟩
    have hV : A (w,0)=A v := by
      rw [show A (w,0)=((w:F)+J (0:F)) from native_totally_real_tangent_frame_apply _ _ _ _ _,
        map_zero,add_zero]
    exact congrArg Prod.snd (A.injective hV).symm
  · intro h
    have hV := native_totally_real_tangent_frame_apply L J hJi hL v
    change A v=(v.1:F)+J v.2 at hV
    rw [h,Submodule.coe_zero,map_zero,add_zero] at hV
    rw [hV]
    exact v.1.2
end Frame

local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_native_characteristic_adapted_tangent_frame
    (he : Module.finrank ℝ E=3) (α : Form E M 1)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (ι : P→M) (height : ℝ) (p : P) (hι : MDifferentiableAt IP IE ι p)
    (hInj : Injective (mfderiv IP IE ι p))
    (hReg : ∃ v : P,Form.eval₁ α (ι p) (mfderiv IP IE ι p v)≠0) :
    let L := nativeHeightDiskTangent (E:=E) ι height p
    let C := nativeCylindricalJAt α R J (ι p)
    ∃ A : (L×L)≃L[ℝ](ℝ×E),
      (∀ v : L×L,A v=(v.1:ℝ×E)+C v.2) ∧
      (∀ v : L×L,C (A v)=A (-v.2,v.1)) ∧
      (∀ v : L×L,A v∈L ↔ v.2=0) := by
  let L := nativeHeightDiskTangent (E:=E) ι height p
  let C := nativeCylindricalJAt α R J (ι p)
  have hL : IsCompl L (L.map C.toLinearMap) :=
    (actual_native_characteristic_disk_slice_totally_real_iff he α R hR J hJ hJ₂ ι height p hι hInj).mpr hReg
  have hSq : ∀ v,C (C v)=-v := native_cylindrical_J_at_square α R hR J hJ hJ₂ (ι p)
  have hCi : Injective C := by
    intro v w e
    apply neg_injective
    simpa only [hSq] using congrArg C e
  exact ⟨nativeTotallyRealTangentFrame L C hCi hL,
    native_totally_real_tangent_frame_apply L C hCi hL,
    native_totally_real_tangent_frame_quarter_turn L C hCi hL hSq,
    native_totally_real_tangent_frame_real_part L C hCi hL⟩

/-- The real edge of the actual reparametrized disk has the specific
height-slice coordinates whenever its given characteristic trace is
a genuine regular point, not universally across singular points. -/
theorem actual_native_cayley_regular_boundary_target_frame
    (he : Module.finrank ℝ E=3) (α : Form E M 1)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (u ι : P→M) (v : P→P) (a : P→ℝ) {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    (q : ℂ) (hq : ‖q‖=1) (height shift : ℝ) {U K : Set P}
    (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hInj : ∀ x∈U,Injective (mfderiv IP IE ι x))
    (hK : MapsTo v (nativeHoferRoundClosedDisk r) K)
    (hHeight : ∀ w∈nativeRoundBoundary r,a w=height)
    (hTrace : ∀ w∈nativeRoundBoundary r,u w=ι (v w))
    (z : P) (hz : z.1=0)
    (hReg : v (nativeCayleyDiskChart r ρ q z)∈nativeCharacteristicRegularPatch α ι U) :
    let w := nativeCayleyDiskChart r ρ q z
    let p := v w
    let L := nativeHeightDiskTangent (E:=E) ι (height-shift) p
    let C := nativeCylindricalJAt α R J (ι p)
    (a w-shift,u w)=nativeHeightDiskLift ι (height-shift) p ∧
    p∈K ∧
    ∃ A : (L×L)≃L[ℝ](ℝ×E),
      (∀ v : L×L,A v=(v.1:ℝ×E)+C v.2) ∧
      (∀ v : L×L,C (A v)=A (-v.2,v.1)) ∧
      (∀ v : L×L,A v∈L ↔ v.2=0) := by
  let p := v (nativeCayleyDiskChart r ρ q z)
  obtain ⟨_,ha,hu,hp⟩ := actual_native_cayley_boundary_trace hr hρ q hq u ι v a
    height shift K hK hHeight hTrace z hz
  have hd := ((hι p hReg.1).contMDiffAt (hU.mem_nhds hReg.1)).mdifferentiableAt (by simp)
  exact ⟨Prod.ext ha hu,hp,actual_native_characteristic_adapted_tangent_frame he α R hR J
    hJ hJ₂ ι (height-shift) p hd (hInj p hReg.1) hReg.2⟩

#print axioms native_totally_real_tangent_frame_quarter_turn
#print axioms native_totally_real_tangent_frame_real_part
#print axioms actual_native_characteristic_adapted_tangent_frame
#print axioms actual_native_cayley_regular_boundary_target_frame
end CannasHarness.Smooth.Ch11HoferNativeBoundary
