import CannasHarness.Chapter28ActualNativeHermitianCharacter
import CannasHarness.Chapter29StandardCircleProductManifold
import Mathlib.Geometry.Manifold.Algebra.Monoid

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeCharacterSmoothReadout
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualNativeHermitianCharacter

variable {I H E:Type} [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "T" => (I→Circle)
local notation "Iᴛ" => 𝓘(ℝ,CircleProductModel I)
local notation "Iₑ" => 𝓘(ℝ,E)
local notation "Iʀ" => 𝓘(ℝ,ℝ)
local notation "Iᴄ" => 𝓘(ℝ,ℂ)
local instance actualMarkAtlas : ChartedSpace (CircleProductModel I) T := standardCircleProductChartedSpace I

/-- The actual complex character coefficient is C∞ on the true
stock mark when the original real operator orbit is C∞ there.
The coefficient is evaluated using the original real continuous
linear maps; there is no substitution of a Hermitian topology. -/
theorem actualNativeLineEigenScalar_marked_contMDiff (P:NativeCompatibleHermitianData E)
    (ρ:H→E→E) (u:T→H) (v:E)
    (hf:ContMDiff Iᴛ Iₑ ∞ (fun t:T↦ρ (u t) v)) :
    ContMDiff Iᴛ Iᴄ ∞ (fun t:T↦actualNativeLineEigenScalar P ρ v (u t)) := by
  let d := P.B v (P.J v)
  let L : E→ₗ[ℝ]ℂ :=
    { toFun:=fun x↦⟨P.B v (P.J x)/d,P.B v x/d⟩
      map_add':=by
        intro x y
        apply Complex.ext
        · change P.B v (P.J (x+y))/d=P.B v (P.J x)/d+P.B v (P.J y)/d
          rw [map_add,map_add,add_div]
        · change P.B v (x+y)/d=P.B v x/d+P.B v y/d
          rw [map_add,add_div]
      map_smul':=by
        intro a x
        apply Complex.ext
        · rw [Complex.smul_re]
          change P.B v (P.J (a • x))/d=a*(P.B v (P.J x)/d)
          rw [map_smul,map_smul,smul_eq_mul]
          ring
        · rw [Complex.smul_im]
          change P.B v (a • x)/d=a*(P.B v x/d)
          rw [map_smul,smul_eq_mul]
          ring }
  exact L.toContinuousLinearMap.contMDiff.comp hf

/-- A genuine character on an actual complex eigenline is smooth
on the original stock mark because its values equal the proved
real-native coefficient, not because continuity is assumed smooth. -/
theorem actualNativeCircleCharacter_marked_contMDiff (P:NativeCompatibleHermitianData E)
    (ρ:H→E→E) (u:T→H) (v:E) (hv:v≠0) (φ:H→Circle)
    (hf:ContMDiff Iᴛ Iₑ ∞ (fun t:T↦ρ (u t) v)) :
    letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
    (∀h:H,ρ h v=(φ h:ℂ) • v) →
    ContMDiff Iᴛ Iᴄ ∞ (fun t:T↦(φ (u t):ℂ)) := by
  letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
  intro h
  apply (actualNativeLineEigenScalar_marked_contMDiff P ρ u v hf).congr
  intro t
  exact (actualNativeLineEigenScalar_value P ρ v hv (u t) _ (h (u t))).symm

#print axioms actualNativeLineEigenScalar_marked_contMDiff
#print axioms actualNativeCircleCharacter_marked_contMDiff
end CannasHarness.Chapter28ActualNativeCharacterSmoothReadout
