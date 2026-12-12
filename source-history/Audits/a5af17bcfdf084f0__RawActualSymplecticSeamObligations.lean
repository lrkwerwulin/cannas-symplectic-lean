import CannasHarness.Chapter28ActualGlobalNativeGlueFromRelativeSeams
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold
namespace RawActualSymplecticSeamObligations
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeOpenSymplecticGerms

def rawOpenInner : TopologicalSpace.Opens ℝ := ⟨Ioo (-1) 1,isOpen_Ioo⟩
def rawOpenOuter : TopologicalSpace.Opens ℝ := ⟨Ioo (-3) 3,isOpen_Ioo⟩

theorem rawOpenInner_le_outer : rawOpenInner≤rawOpenOuter := by
  intro x hx
  change x∈Ioo (-1:ℝ) 1 at hx
  change x∈Ioo (-3:ℝ) 3
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- Real proper nested opens, checking the native inclusion derivative
on a nonzero signed physical tangent. -/
theorem raw_nested_inclusion_signed_tangent :
    let p : rawOpenInner := ⟨0,by norm_num [rawOpenInner]⟩
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (TopologicalSpace.Opens.inclusion rawOpenInner_le_outer : rawOpenInner → rawOpenOuter) p : ℝ→L[ℝ]ℝ)
      (-2:ℝ)=(-2:ℝ) := by
  dsimp only
  exact congrArg (fun L : ℝ→L[ℝ]ℝ↦L (-2:ℝ))
    (actualNativeOpensInclusion_mfderiv rawOpenInner_le_outer ⟨0,by norm_num [rawOpenInner]⟩)

example (Ω Ψ : Form ℝ ℝ 1)
    (hEq : Form.pullback (E:=ℝ) (F:=ℝ) (id : ℝ→ℝ) Ω (0:ℝ) =
      Form.pullback (E:=ℝ) (F:=ℝ) (id : ℝ→ℝ) Ψ (0:ℝ)) : Ω 0=Ψ 0 := by
  have hD : Surjective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (id : ℝ→ℝ) (0:ℝ) : ℝ→L[ℝ]ℝ) := by
    rw [mfderiv_id]
    exact surjective_id
  exact actualNativeForm_at_eq_of_surjective_pullback id 0 Ω Ψ hD hEq
end RawActualSymplecticSeamObligations

#print axioms CannasHarness.Chapter28ActualGlobalNativeGlueFromRelativeSeams.exists_actual_global_native_symplectic_moment_glue_of_relative_seams
#print axioms CannasHarness.Chapter28ActualNativeOpenSymplecticGerms.actualNativeOpensInclusion_mfderiv
#print axioms CannasHarness.Chapter28ActualNativeOpenSymplecticGerms.actualNativeOpenPatchDiffeomorph_ambientDerivative_surjective
#print axioms CannasHarness.Chapter28ActualNativeOpenSymplecticGerms.actualNativeForm_at_eq_of_surjective_pullback
#print axioms CannasHarness.Chapter28ActualRelativeSeamCocycleDerivation.actualRelativeSeamCocycle_of_freeInterior
#print axioms CannasHarness.Chapter28ActualSymplecticSeamPhaseSymmetry.actualSymplecticSeam_nativeGauge_preserves
#print axioms RawActualSymplecticSeamObligations.raw_nested_inclusion_signed_tangent
