import CannasHarness.Chapter25NativeTwoFormThreeWayDirectSum
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! The three genuine continuous alternating two-form projections
preserve smooth native chart fields. This is the smooth-section step
behind the direct sum, not an asserted property of every raw field. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Smooth.Ch25NativeDirectSum
open ContinuousAlternatingMap
variable {X E W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "One" => E [⋀^Fin 1]→L[ℝ] W
local notation "Two" => E [⋀^Fin 2]→L[ℝ] W
local notation "End" => E →L[ℝ] E

omit [FiniteDimensional ℝ E] in
private theorem nativeOneForm_comp_smoothOn {s : Set X} {a : X → One} {P : X → End}
    (ha : ContDiffOn ℝ ∞ a s) (hp : ContDiffOn ℝ ∞ P s) :
    ContDiffOn ℝ ∞ (fun x => (a x).compContinuousLinearMap (P x)) s := by
  let e : (E →L[ℝ] W) ≃L[ℝ] One :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=W) (0:Fin 1)).toContinuousLinearEquiv
  let q (x : X) : E →L[ℝ] W := (e.symm (a x)).comp (P x)
  have hq : ContDiffOn ℝ ∞ q s := (e.symm.contDiff.comp_contDiffOn ha).clm_comp hp
  have hs : ContDiffOn ℝ ∞ (fun x => e (q x)) s := e.contDiff.comp_contDiffOn hq
  refine hs.congr fun x _ => ?_
  apply ContinuousAlternatingMap.ext
  intro z
  change a x (P x ∘ z) = a x (fun _ : Fin 1 => P x (z 0))
  exact congrArg (a x) (funext fun i => by simp only [Function.comp_apply,Subsingleton.elim i (0:Fin 1)])

theorem nativeTwoForm_comp_smoothOn {s : Set X} {a : X → Two} {P : X → End}
    (ha : ContDiffOn ℝ ∞ a s) (hp : ContDiffOn ℝ ∞ P s) :
    ContDiffOn ℝ ∞ (fun x => (a x).compContinuousLinearMap (P x)) s := by
  let c : Two →ₗᵢ[ℝ] (E →L[ℝ] One) := ContinuousAlternatingMap.curryLeftLI
  let cb (x : X) : E →L[ℝ] One := ((a x).compContinuousLinearMap (P x)).curryLeft
  have cdc : ContDiff ℝ ∞ (fun w : Two => c w) :=
    LinearIsometry.contDiff (𝕜:=ℝ) (E:=Two) (F:=E →L[ℝ] One) (n:=∞) c
  have hc : ContDiffOn ℝ ∞ (fun x => c (a x)) s := cdc.comp_contDiffOn ha
  have hcb : ContDiffOn ℝ ∞ cb s := by
    apply contDiffOn_clm_apply.mpr
    intro u
    have hPu : ContDiffOn ℝ ∞ (fun x => P x u) s := hp.clm_apply contDiffOn_const
    have hu : ContDiffOn ℝ ∞ (fun x => c (a x) (P x u)) s := hc.clm_apply hPu
    apply (nativeOneForm_comp_smoothOn hu hp).congr
    intro x _
    exact ContinuousAlternatingMap.curryLeft_compContinuousLinearMap (a x) (P x) u
  let alt₀ : (E →L[ℝ] One) →L[ℝ] Two := alternatizeUncurryFinCLM ℝ E W
  have hs : ContDiffOn ℝ ∞ (fun x => (1/2:ℝ) • alt₀ (cb x)) s :=
    (alt₀.contDiff.comp_contDiffOn hcb).const_smul _
  refine hs.congr fun x _ => ?_
  change (a x).compContinuousLinearMap (P x) = (1/2:ℝ) •
    alternatizeUncurryFin (((a x).compContinuousLinearMap (P x)).curryLeft)
  rw [alternatizeUncurryFin_curryLeft]
  simp only [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

theorem nativeTwoForm_threeProjections_smoothOn {s : Set X} {a : X → Two} {P : X → End}
    (ha : ContDiffOn ℝ ∞ a s) (hp : ContDiffOn ℝ ∞ P s) :
    (ContDiffOn ℝ ∞ (fun x => vertTwoProjection (P x) (a x)) s) ∧
    (ContDiffOn ℝ ∞ (fun x => mixedTwoProjection (P x) (a x)) s) ∧
    (ContDiffOn ℝ ∞ (fun x => horizTwoProjection (P x) (a x)) s) := by
  have hh : ContDiffOn ℝ ∞ (fun x => horizontalComplement (P x)) s := contDiffOn_const.sub hp
  have hv : ContDiffOn ℝ ∞ (fun x => vertTwoProjection (P x) (a x)) s :=
    nativeTwoForm_comp_smoothOn ha hp
  have hH : ContDiffOn ℝ ∞ (fun x => horizTwoProjection (P x) (a x)) s :=
    nativeTwoForm_comp_smoothOn ha hh
  exact ⟨hv,(ha.sub hv).sub hH,hH⟩

#print axioms nativeTwoForm_comp_smoothOn
#print axioms nativeTwoForm_threeProjections_smoothOn
end CannasHarness.Smooth.Ch25NativeDirectSum
