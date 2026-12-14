import CannasHarness.Chapter21ActualUnitarySpecialSliceOverlap
import CannasHarness.Chapter21ActualUnitarySpecialSliceTangent

/-!
The true transition between two literal determinant-zero slice
patches intertwines their actual differentiable inclusions into the
unchanged native U(n). Its derivative is the first component of the
second ambient chart differential, with literal zero second row.
No inverse-derivative theorem or global SU(n) smooth structure is
installed here.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Filter Set
open scoped Topology Manifold ContDiff Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualUnitarySpecialSliceOverlapTangent

section TypedRules

variable {F E K0 N : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup K0] [NormedSpace ℝ K0]
  [TopologicalSpace N] [ChartedSpace K0 N]

private theorem model_native_chain {T : F → E} {P : E → N} {Q : F → N} {x : F}
    (hT : DifferentiableAt ℝ T x) (hP : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,K0) P (T x))
    (he : P ∘ T =ᶠ[𝓝 x] Q) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,K0) P (T x)).comp (fderiv ℝ T x) =
      mfderiv 𝓘(ℝ,F) 𝓘(ℝ,K0) Q x := by
  have hd := mfderiv_comp x hP hT.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hd
  exact hd.symm.trans (he.mfderiv_eq (I := 𝓘(ℝ,F)) (I' := 𝓘(ℝ,K0)))

end TypedRules

open Smooth.Ch26FullUnitary
open Chapter21ActualUnitaryOneNativeCircle Chapter21ActualUnitaryDeterminantSplit
  Chapter21ActualUnitaryDeterminantCoordinates Chapter21ActualUnitaryDeterminantOpenChart
  Chapter21ActualUnitarySpecialSlice Chapter21ActualUnitarySpecialSliceTangent
  Chapter21ActualUnitarySpecialSliceOverlap

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "IK" => 𝓘(ℝ,K)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

/-- The actual Fréchet differential of the original first-component
transition between the two literal kernel models. -/
def specialSliceTransitionDeriv (j k : n) (g h : UG) (hg : unitaryDet g = 1)
    (hh : unitaryDet h = 1) (w : NativeDetKernel g) :
    NativeDetKernel g →L[ℝ] NativeDetKernel h :=
  fderiv ℝ (specialSliceTransition j k g h hg hh) w

/-- Differentiate the actual equal-representative relation on its
true open overlap. Both sides land in the same original native
ambient tangent, without identifying any historical SU atlas. -/
theorem specialSliceTransitionDeriv_inclusion (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) {w : NativeDetKernel g}
    (hw : w ∈ specialSliceOverlap j k g h hg hh) :
    (specialSliceTangent k h hh (specialSliceTransition j k g h hg hh w)).comp
      (specialSliceTransitionDeriv j k g h hg hh w) = specialSliceTangent j g hg w := by
  let F := NativeDetKernel g
  let E := NativeDetKernel h
  let T : F → E := specialSliceTransition j k g h hg hh
  have hy : T w ∈ specialSliceTarget k h hh :=
    (specialSliceTransition_maps j k g h hg hh hw).1
  have ht : DifferentiableAt ℝ T w :=
    ((specialSliceTransition_contDiffOn j k g h hg hh).contDiffAt
      ((specialSliceOverlap_open j k g h hg hh).mem_nhds hw)).differentiableAt (by simp)
  have hp : MDifferentiableAt 𝓘(ℝ,E) IK (specialSliceParam k h hh) (T w) :=
    ((specialSliceParam_contMDiffOn k h hh).contMDiffAt
      ((specialSliceTarget_open k h hh).mem_nhds hy)).mdifferentiableAt (by simp)
  have he : (specialSliceParam k h hh ∘ T) =ᶠ[𝓝 w] specialSliceParam j g hg := by
    filter_upwards [(specialSliceOverlap_open j k g h hg hh).mem_nhds hw] with x hx
    exact specialSliceTransition_representative j k g h hg hh hx
  exact model_native_chain ht hp he

/-- In the second genuine ambient determinant chart the differential
has first row dT and literal second row zero. This identifies the
sign and the actual coordinate expression, not an abstract isomorphism. -/
theorem specialSliceTransitionDeriv_ambient_readout (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) {w : NativeDetKernel g}
    (hw : w ∈ specialSliceOverlap j k g h hg hh) :
    (mfderiv IK 𝓘(ℝ,NativeDetKernel h × ℝ) (nativeDetOpenChart k h hh)
      (specialSliceParam j g hg w)).comp (specialSliceTangent j g hg w) =
        (ContinuousLinearMap.inl ℝ (NativeDetKernel h) ℝ).comp
          (specialSliceTransitionDeriv j k g h hg hh w) := by
  let E := NativeDetKernel h
  let F := NativeDetKernel g
  let B := E × ℝ
  let i : E →L[ℝ] B := ContinuousLinearMap.inl ℝ E ℝ
  let y := specialSliceTransition j k g h hg hh w
  let q := specialSliceParam j g hg w
  let A : K →L[ℝ] B :=
    mfderiv IK 𝓘(ℝ,B) (nativeDetOpenChart k h hh) q
  let P : E →L[ℝ] K := specialSliceTangent k h hh y
  let Q : F →L[ℝ] K := specialSliceTangent j g hg w
  let L : F →L[ℝ] E := specialSliceTransitionDeriv j k g h hg hh w
  have hy : y ∈ specialSliceTarget k h hh :=
    (specialSliceTransition_maps j k g h hg hh hw).1
  have hq : specialSliceParam k h hh y = q :=
    specialSliceTransition_representative j k g h hg hh hw
  have hA : (mfderiv IK 𝓘(ℝ,B) (nativeDetOpenChart k h hh)
      (specialSliceParam k h hh y) : K →L[ℝ] B) = A :=
    mfderiv_congr_point (I := IK) (I' := 𝓘(ℝ,B))
      (f := (nativeDetOpenChart k h hh : UG → B)) hq
  have hAP : A.comp P = i :=
    (congrArg (fun Z : K →L[ℝ] B => Z.comp P) hA.symm).trans
      (specialSliceTangent_exact k h hh hy).1
  have hPL : P.comp L = Q := specialSliceTransitionDeriv_inclusion j k g h hg hh hw
  change A.comp Q = i.comp L
  apply ContinuousLinearMap.ext
  intro v
  change A (Q v) = i (L v)
  have h₁ : P (L v) = Q v := DFunLike.congr_fun hPL v
  have h₂ : A (P (L v)) = i (L v) := DFunLike.congr_fun hAP (L v)
  exact (congrArg A h₁.symm).trans h₂

theorem specialSliceTransitionDeriv_first (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) {w : NativeDetKernel g}
    (hw : w ∈ specialSliceOverlap j k g h hg hh) (v : NativeDetKernel g) :
    specialSliceTransitionDeriv j k g h hg hh w v =
      (mfderiv IK 𝓘(ℝ,NativeDetKernel h × ℝ) (nativeDetOpenChart k h hh)
        (specialSliceParam j g hg w) (specialSliceTangent j g hg w v)).1 :=
  congrArg Prod.fst
    (DFunLike.congr_fun (specialSliceTransitionDeriv_ambient_readout j k g h hg hh hw).symm v)

#print axioms specialSliceTransitionDeriv_inclusion
#print axioms specialSliceTransitionDeriv_ambient_readout
#print axioms specialSliceTransitionDeriv_first
end CannasHarness.Chapter21ActualUnitarySpecialSliceOverlapTangent
