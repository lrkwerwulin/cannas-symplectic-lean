import CannasHarness.Chapter28ActualNativeLocalFormTransport
import Mathlib.Geometry.Manifold.LocalDiffeomorph
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 23000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeOpenSymplecticGerms
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeLocalFormTransport

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴺ" => 𝓘(ℝ,F)

theorem actualNativeOpensInclusion_mfderiv {U V : TopologicalSpace.Opens M} (hUV : U≤V) (x : U) :
    (mfderiv Iᴹ Iᴹ (TopologicalSpace.Opens.inclusion hUV : U→V) x : E→L[ℝ]E)=
      ContinuousLinearMap.id ℝ E := by
  let j : U→V := TopologicalSpace.Opens.inclusion hUV
  have hj : MDifferentiableAt Iᴹ Iᴹ j x :=
    ((contMDiff_inclusion (I:=Iᴹ) (n:=∞) hUV) x).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt Iᴹ Iᴹ (Subtype.val : V→M) (j x) :=
    (contMDiff_subtype_val (I:=Iᴹ) (n:=∞) (j x)).mdifferentiableAt (by simp)
  have h := mfderiv_comp x hi hj
  have hE : (Subtype.val : V→M) ∘ j=(Subtype.val : U→M) := rfl
  rw [hE,actualNativeOpenSubtype_mfderiv U x,actualNativeOpenSubtype_mfderiv V (j x)] at h
  exact (h.trans (ContinuousLinearMap.id_comp _)).symm

/-- Differential of a genuine open-patch diffeomorphism framed by
the two exact open inclusions. The ambient restriction is still
surjective on the original native tangent model. -/
theorem actualNativeOpenPatchDiffeomorph_ambientDerivative_surjective
    {U V : TopologicalSpace.Opens M} {W : TopologicalSpace.Opens N} (hUV : U≤V)
    (e : Diffeomorph Iᴹ Iᴺ V W ∞) (x : U) :
    Surjective (mfderiv Iᴹ Iᴺ
      (fun y : U↦(e (TopologicalSpace.Opens.inclusion hUV y):N)) x : E→L[ℝ]F) := by
  let j : U→V := TopologicalSpace.Opens.inclusion hUV
  have hj : MDifferentiableAt Iᴹ Iᴹ j x :=
    ((contMDiff_inclusion (I:=Iᴹ) (n:=∞) hUV) x).mdifferentiableAt (by simp)
  have he : MDifferentiableAt Iᴹ Iᴺ e (j x) := e.contMDiff.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt Iᴺ Iᴺ (Subtype.val : W→N) (e (j x)) :=
    (contMDiff_subtype_val (I:=Iᴺ) (n:=∞) (e (j x))).mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp x hi (he.comp x hj)
  have h₂ := mfderiv_comp x he hj
  change mfderiv Iᴹ Iᴺ ((Subtype.val : W→N) ∘ e ∘ j) x =
    (mfderiv Iᴺ Iᴺ (Subtype.val : W→N) (e (j x))).comp (mfderiv Iᴹ Iᴺ (e∘j) x) at h₁
  rw [actualNativeOpenSubtype_mfderiv W (e (j x)),h₂,actualNativeOpensInclusion_mfderiv hUV x] at h₁
  let B : E→L[ℝ]F := mfderiv Iᴹ Iᴺ e (j x)
  change (mfderiv Iᴹ Iᴺ ((Subtype.val : W→N) ∘ e ∘ j) x : E→L[ℝ]F) =
    (ContinuousLinearMap.id ℝ F).comp (B.comp (ContinuousLinearMap.id ℝ E)) at h₁
  rw [ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp] at h₁
  change Surjective (mfderiv Iᴹ Iᴺ ((Subtype.val : W→N) ∘ (e ∘ j)) x : E→L[ℝ]F)
  rw [h₁]
  exact (e.mfderivToContinuousLinearEquiv (by simp : (∞:ℕ∞ω)≠0) (j x)).surjective

/-- Descend literal local-form equality through an actual native
surjective tangent map. No supplied linear inverse or extension. -/
theorem actualNativeForm_at_eq_of_surjective_pullback {k : ℕ} (f : M→N) (x : M)
    (Ω Ψ : Form F N k) (hD : Surjective (mfderiv Iᴹ Iᴺ f x : E→L[ℝ]F))
    (hEq : Form.pullback (E:=E) (F:=F) f Ω x=Form.pullback (E:=E) (F:=F) f Ψ x) :
    Ω (f x)=Ψ (f x) := by
  classical
  apply ContinuousAlternatingMap.ext
  intro w
  let u : Fin k→E := fun j↦Classical.choose (hD (w j))
  have hu : (mfderiv Iᴹ Iᴺ f x : E→L[ℝ]F)∘u=w :=
    funext fun j↦Classical.choose_spec (hD (w j))
  have h := congrArg (fun B : E [⋀^Fin k]→L[ℝ] ℝ↦B u) hEq
  change Ω (f x) ((mfderiv Iᴹ Iᴺ f x : E→L[ℝ]F)∘u) =
      Ψ (f x) ((mfderiv Iᴹ Iᴺ f x : E→L[ℝ]F)∘u) at h
  rwa [hu] at h
end CannasHarness.Chapter28ActualNativeOpenSymplecticGerms
