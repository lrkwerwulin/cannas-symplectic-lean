import CannasHarness.Chapter28ActualGlobalNativeSymplecticMomentGlue
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold
namespace RawActualGlobalNativeSymplecticGlue
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeLocalFormTransport
open CannasHarness.Chapter28ActualGlobalNativeSymplecticMomentGlue

def rawActualOpenInterval : TopologicalSpace.Opens ℝ := ⟨Ioo (-1) 1,isOpen_Ioo⟩

/-- Real open native subtype, with genuine literal ambient derivative
on a nonzero tangent vector. -/
theorem raw_actual_open_inclusion_at_three :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : rawActualOpenInterval→ℝ)
      ⟨0,by norm_num [rawActualOpenInterval]⟩ (3:ℝ)=(3:ℝ) := by
  let z : rawActualOpenInterval := ⟨0,by norm_num [rawActualOpenInterval]⟩
  change (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : rawActualOpenInterval→ℝ) z : ℝ→L[ℝ]ℝ) (3:ℝ)=(3:ℝ)
  exact congrArg (fun L : ℝ→L[ℝ]ℝ↦L 3) (actualNativeOpenSubtype_mfderiv rawActualOpenInterval z)

example (ob : Form ℝ ℝ 1) :
    Form.pullback (E:=ℝ) (F:=ℝ) ((fun x : ℝ↦x^2) ∘ (fun x : ℝ↦2*x)) ob (1:ℝ) =
      Form.pullback (E:=ℝ) (F:=ℝ) (fun x : ℝ↦2*x)
        (Form.pullback (E:=ℝ) (F:=ℝ) (fun x : ℝ↦x^2) ob) (1:ℝ) := by
  have hf : ContDiff ℝ ∞ (fun x : ℝ↦2*x) := contDiff_const.mul contDiff_id
  have hg : ContDiff ℝ ∞ (fun x : ℝ↦x^2) := contDiff_id.pow 2
  exact actualNativeForm_pullback_comp_at (fun x : ℝ↦2*x) (fun x : ℝ↦x^2) ob 1
    (hf.contMDiff.mdifferentiableAt (by simp)) (hg.contMDiff.mdifferentiableAt (by simp))

example (ob : Form ℝ ℝ 2) (x : rawActualOpenInterval) :
    Form.pullback (E:=ℝ) (F:=ℝ) (Subtype.val : rawActualOpenInterval→ℝ) ob x = ob x :=
  actualNativeForm_openSubtype_pullback rawActualOpenInterval x ob
end RawActualGlobalNativeSymplecticGlue

#print axioms CannasHarness.Chapter28ActualGlobalNativeSymplecticMomentGlue.exists_actual_global_native_symplectic_moment_glue
#print axioms CannasHarness.Chapter28ActualNativeLocalFormTransport.actualNativeOpenSubtype_mfderiv
#print axioms CannasHarness.Chapter28ActualNativeLocalFormTransport.actualNativeForm_openSubtype_pullback
#print axioms CannasHarness.Chapter28ActualNativeLocalFormTransport.actualNativeForm_pullback_comp_at
#print axioms RawActualGlobalNativeSymplecticGlue.raw_actual_open_inclusion_at_three
