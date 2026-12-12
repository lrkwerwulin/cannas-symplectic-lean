import CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice
import CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
import CannasHarness.Chapter28ActualMatchedComplexSliceReindex
import Mathlib.Data.Complex.BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open LinearMap (BilinForm)
open scoped ContDiff Manifold InnerProductSpace ComplexConjugate
namespace CannasHarness.Chapter28ActualMarkedOriginalCharacterFrame
open CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex

variable {W H D : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Group H] [IsMulCommutative H]
  [TopologicalSpace H] [ChartedSpace D H] [CompactSpace H] [IsTopologicalGroup H]
variable (ρ : H→*(W≃L[ℝ]W)) (hρ : Continuous (fun g : H↦(ρ g).toContinuousLinearMap))
variable (B : BilinForm ℝ W) (ha : B.IsAlt) (hn : B.Nondegenerate)
variable (hB : ∀ (g : H)(u v : W),B (ρ g u) (ρ g v)=B u v)
variable (hρS : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,W→L[ℝ]W) ∞ (fun g : H↦(ρ g).toContinuousLinearMap))
local notation "U" => NativeHermitianModel (actualMarkedHaarHermitianData ρ hρ B ha hn)
local notation "Q" => actualMarkedNativeUnitaryRep ρ hρ B ha hn hB
local notation "c" => actualMarkedHermitianOriginalCoordinates ρ hρ B ha hn
local notation "K" => Fin (finrank ℂ U)
local notation "hQ" => (fun v : U↦(actualMarkedNativeUnitaryRep_orbit_contMDiff ρ hρ B ha hn hB hρS v).continuous)

/-- True orthonormal basis for the actual whole group representation,
chosen within its genuine full character eigenspaces, including
repeated eigenspaces without collapsing their multiplicity. -/
def actualMarkedNativeOrthonormalBasis : OrthonormalBasis K ℂ U :=
  nativeTrueCharacterOrthonormalBasis Q hQ

local notation "b" => actualMarkedNativeOrthonormalBasis ρ hρ B ha hn hB hρS

def actualMarkedNativeOrthonormalCharacter (i : K) : H→ₜ*Circle :=
  nativeOrthonormalCharacter Q hQ i

local notation "χ" => actualMarkedNativeOrthonormalCharacter ρ hρ B ha hn hB hρS

theorem actualMarkedNativeOrthonormalCharacter_action (g : H) (i : K) :
    Q g (b i)=(χ i g:ℂ)•b i :=
  nativeTrueCharacterOrthonormalBasis_action Q hQ g i

/-- Literal normalized Rayleigh formula for the actual character;
there is no independently prescribed smooth parameterization. -/
theorem actualMarkedNativeOrthonormalCharacter_rayleigh (g : H) (i : K) :
    (χ i g:ℂ)=⟪b i,Q g (b i)⟫_ℂ := by
  rw [actualMarkedNativeOrthonormalCharacter_action ρ hρ B ha hn hB hρS g i,
    inner_smul_right,inner_self_eq_norm_sq_to_K,OrthonormalBasis.norm_eq_one]
  simp

theorem actualMarkedNativeOrthonormalCharacter_contMDiff (i : K) :
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℂ) ∞ (fun g : H↦(χ i g:ℂ)) := by
  let f : U→L[ℝ]ℂ := (innerSL ℂ (b i)).restrictScalars ℝ
  have he : (fun g : H↦(χ i g:ℂ))= f ∘ (fun g : H↦Q g (b i)) :=
    funext (fun g↦actualMarkedNativeOrthonormalCharacter_rayleigh ρ hρ B ha hn hB hρS g i)
  rw [he]
  exact f.contMDiff.comp (actualMarkedNativeUnitaryRep_orbit_contMDiff ρ hρ B ha hn hB hρS (b i))

/-- Actual real continuous linear coordinates of the SAME W,
through the genuine orthonormal simultaneous character basis. -/
def actualMarkedOriginalCharacterFrame : W≃L[ℝ](K→ℂ) :=
  (c).symm.trans ((((b).repr.toLinearEquiv.trans
    (WithLp.linearEquiv 2 ℂ (K→ℂ))).restrictScalars ℝ).toContinuousLinearEquiv)

local notation "F" => actualMarkedOriginalCharacterFrame ρ hρ B ha hn hB hρS

theorem actualMarkedOriginalCharacterFrame_action (g : H) (u : W) (i : K) :
    F (ρ g u) i=(χ i g:ℂ)*F u i := by
  have h : (c).symm (ρ g u)=Q g ((c).symm u) := by
    apply (c).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,actualMarkedNativeUnitaryRep_original ρ hρ B ha hn hB,
      ContinuousLinearEquiv.apply_symm_apply]
  change ((b).repr ((c).symm (ρ g u))) i=(χ i g:ℂ)*((b).repr ((c).symm u)) i
  rw [h]
  exact nativeOrthonormalCoordinates_action Q hQ g ((c).symm u) i

/-- The full old restricted symplectic form, with its original
sign, is exactly the canonical coordinate area of the SAME
actual simultaneous character frame. -/
theorem actualMarkedOriginalCharacterFrame_form (u v : W) :
    actualStandardSlicePair (F u) (F v)=B u v := by
  let x := (c).symm u
  let y := (c).symm v
  calc
    actualStandardSlicePair (F u) (F v)= (inner ℂ ((b).repr x) ((b).repr y)).im := by
      rw [PiLp.inner_apply,Complex.im_sum]
      apply Finset.sum_congr rfl
      intro i _
      let a := (b).repr x i
      let d := (b).repr y i
      change a.re*d.im-a.im*d.re=(d*conj a).im
      rw [Complex.mul_im,Complex.conj_re,Complex.conj_im]
      ring
    _=(inner ℂ x y).im :=
      congrArg Complex.im ((b).repr.inner_map_map x y)
    _=B u v := by
      rw [actualMarkedHermitian_imag_original ρ hρ B ha hn]
      change B ((c) ((c).symm u)) ((c) ((c).symm v))=_
      rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

end CannasHarness.Chapter28ActualMarkedOriginalCharacterFrame
