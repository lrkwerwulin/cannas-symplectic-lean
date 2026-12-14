import CannasHarness.Chapter18ActualLieInsertionIntrinsic
import Mathlib.Tactic.NormNum

/-! Independent reading of the unnumbered Cannas §18.3 exercise.
The equality uses the actual manifold map and the directions in its actual
native tangent space; it is not an equation for assumed Lie derivatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section
open Set Filter ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff Manifold Topology
open CannasHarness.Ch18ActualLieInsertion

namespace RawOriginalLieInsertion

universe u v
variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem rawAllDegreesActualNativeCommutator (k : ℕ)
    (F : (q : M) → (TangentSpace IE q) [⋀^Fin (k+1)]→L[ℝ] ℝ)
    (Y : (q : M) → TangentSpace IE q)
    (hY : ContMDiff IE (IE).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle IE M)))
    (hF : ∀ q : M, ContDiffOn ℝ ∞
      (fun z : E => (F ((chartAt E q).symm z)).compContinuousLinearMap
        (mfderiv IE IE (chartAt E q).symm z)) (chartAt E q).target)
    (ρ : ℝ × M → M) (p : M) (s : Set (ℝ × M)) (hs : IsOpen s)
    (hρ : ContMDiffOn ((IR).prod IE) IE ∞ ρ s) (hp : (0,p) ∈ s)
    (hid : ∀ᶠ q in 𝓝 p, ρ (0,q) = q) (v : Fin k → TangentSpace IE p) :
    let X (q : M) : TangentSpace IE q := mfderiv IR IE (fun t : ℝ => ρ (t,q)) 0 (1:ℝ)
    let S (t : ℝ) : E →L[ℝ] E := mfderiv IE IE (fun q : M => ρ (t,q)) p
    let b (t : ℝ) : AlternatingForm E (k+1) := (F (ρ (t,p))).compContinuousLinearMap (S t)
    let c (t : ℝ) := ((show AlternatingForm E (k+1) from F (ρ (t,p))).curryLeft
      (show E from Y (ρ (t,p)))).compContinuousLinearMap (show E →L[ℝ] E from S t)
    (deriv c 0) v - (show AlternatingForm E (k+1) from deriv b 0).curryLeft (Y p) v =
      (show AlternatingForm E (k+1) from F p).curryLeft (VectorField.mlieBracket IE X Y p) v := by
  intro X S b c
  have hpc := (chartAt E p).map_source (mem_chart_source E p)
  have hB := (((hF p) _ hpc).contDiffAt ((chartAt E p).open_target.mem_nhds hpc)).differentiableAt
    (by simp)
  have h := original_lie_insert_commutator F Y p (hY.of_le (show (1 : ℕ∞ω) ≤ ∞ by decide))
    hB hs hp (hρ.of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)) hid
  have hX : X = nativeInitialVelocity (E := E) ρ := by
    funext q
    rfl
  have hb : b = (show ℝ → AlternatingForm E (k+1) from nativePullback ρ F p) := by
    funext t
    rfl
  have hc : c = (show ℝ → AlternatingForm E k from nativePullback ρ (nativeInsert Y F) p) := by
    funext t
    rfl
  rw [hX,hb,hc]
  change (nativeLie ρ (nativeInsert Y F) p) v - (nativeInsert Y (nativeLie ρ F) p) v =
    (nativeInsert (VectorField.mlieBracket IE (nativeInitialVelocity ρ) Y) F p) v
  have hh := congrArg (fun L : (TangentSpace IE p) [⋀^Fin k]→L[ℝ] ℝ => L v) h
  simpa only [ContinuousAlternatingMap.sub_apply] using hh

/-- The scalar test detects the sign (not just equality of zero terms).
For translation X=1, Y=x and the genuine constant dx the result is +1. -/
theorem rawTranslationInsertionPositive :
    let ρ : ℝ × ℝ → ℝ := fun z => z.1 + z.2
    let A : ℝ → AlternatingForm ℝ 1 := fun _ =>
      ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (.id ℝ ℝ)
    let Y : ℝ → ℝ := id
    (actualLie ρ (insertField Y A) 0 - (actualLie ρ A 0).curryLeft (Y 0)) Fin.elim0 = 1 := by
  intro ρ A Y
  have hρ : ContDiffAt ℝ 2 ρ (0,0) := by
    dsimp only [ρ]
    fun_prop
  have h0 : (fun y : ℝ => ρ (0,y)) =ᶠ[𝓝 0] id :=
    Filter.Eventually.of_forall fun y => zero_add y
  have hA : DifferentiableAt ℝ A 0 := differentiableAt_const _
  have hY : DifferentiableAt ℝ Y 0 := differentiableAt_id
  have Xone : initialVelocity ρ = fun _ : ℝ => (1 : ℝ) := by
    funext x
    have hf : HasFDerivAt ρ
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (0,x) :=
      hasFDerivAt_fst.add hasFDerivAt_snd
    rw [initialVelocity,hf.fderiv]
    simp
  have hB : VectorField.lieBracket ℝ (initialVelocity ρ) Y 0 = 1 := by
    dsimp only [Y]
    simp [VectorField.lieBracket, Xone]
  have h := actual_lie_insert_commutator hρ h0 hA hY
  rw [hB] at h
  have hh := congrArg (fun L : AlternatingForm ℝ 0 => L Fin.elim0) h
  exact hh

#print axioms rawAllDegreesActualNativeCommutator
#print axioms rawTranslationInsertionPositive

end RawOriginalLieInsertion
