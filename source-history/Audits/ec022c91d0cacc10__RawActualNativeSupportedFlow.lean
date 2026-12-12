import CannasHarness.Chapter28ActualSupportedEquivariantIsotopy
import CannasHarness.Chapter28ActualNativeFlowFirstIntegral

set_option autoImplicit false
set_option warningAsError true
open Set Bundle
open scoped Manifold ContDiff
namespace CannasHarness.RawActualNativeSupportedFlow
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualSupportedEquivariantIsotopy
open CannasHarness.Chapter28ActualNativeFlowFirstIntegral

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (ModelWithCorners.prod IR IR)

theorem actualZeroClockIdentityFlow :
    ∃ θ:Isotopy ℝ ℝ,∀t p:ℝ,θ.atTime t p=p := by
  let W : ℝ→ℝ→ℝ := fun _ _↦0
  let ψ : ℝ→ℝ→ℝ := fun _ p↦p
  have hz : ContMDiff IP (IP).tangent ∞
      (fun z:ℝ×ℝ↦(⟨z,(0,W z.1 z.2)⟩:TangentBundle IP (ℝ×ℝ))) :=
    contMDiff_zeroSection ℝ (TangentSpace IP)
  obtain ⟨θ,_,_,_,_,_,hFix,_,_,_⟩ :=
    exists_actualSupportedEquivariantIsotopy W W hz ∅ isCompact_empty
      (fun _ _ _↦rfl) (fun _ _ _↦rfl) ψ (fun _↦contMDiff_id)
      (fun g _ p↦by
        let d : ℝ→L[ℝ]ℝ := mfderiv IR IR (ψ g) p
        exact (map_zero d).symm) univ univ isOpen_univ (Subset.rfl)
      (fun _ _ _↦mem_univ _) (fun _ _ _↦rfl) (fun _ _ _ _↦rfl)
  exact ⟨θ,fun t p↦hFix p (mem_univ p) t⟩

theorem actualConstantPathFirstIntegral (a:ℝ) :
    ∀t∈Icc (0:ℝ) 1,(fun x:ℝ↦x^2) a=(fun x:ℝ↦x^2) a := by
  let R : ℝ→ℝ := fun _↦a
  let H : ℝ→ℝ := fun x↦x^2
  have hR : ContMDiff IR IR ∞ R := contMDiff_const
  have hH : ContMDiff IR IR ∞ H := (contDiff_id.pow 2).contMDiff
  exact actualNativeFirstIntegral_preserved R hR H hH (fun _ _↦0)
    (fun t _↦by change (mfderiv IR IR (fun _:ℝ↦a) t:ℝ→L[ℝ]ℝ) (1:ℝ)=0; rw [mfderiv_const]; rfl)
    (fun t _↦by let d : ℝ→L[ℝ]ℝ := mfderiv IR IR H (R t); exact map_zero d)

#print axioms actualZeroClockIdentityFlow
#print axioms actualConstantPathFirstIntegral
end CannasHarness.RawActualNativeSupportedFlow
