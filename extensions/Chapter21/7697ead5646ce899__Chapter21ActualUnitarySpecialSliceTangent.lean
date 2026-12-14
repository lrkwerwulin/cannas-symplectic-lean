import CannasHarness.Chapter21ActualUnitarySpecialSlice

/-!
Intrinsic inclusion tangent comparison on the literal open SU slice.
We differentiate the existing ambient parametrization and its native
U(n) chart, not a selected ambient matrix velocity or a transferred
smooth structure on all of SU(n).
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Function Filter Set
open scoped Topology Manifold ContDiff Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualUnitarySpecialSliceTangent

open Smooth.Ch26FullUnitary
open Chapter21ActualUnitaryOneCircle Chapter21ActualUnitaryOneNativeCircle
  Chapter21ActualUnitaryDeterminantSplit Chapter21ActualUnitaryDeterminantCoordinates
  Chapter21ActualUnitaryDeterminantOpenChart Chapter21ActualUnitarySpecialSlice

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "IK" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,ℝ)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

/-- Tangent map of the actual inclusion in the native slice chart. -/
def specialSliceTangent (j : n) (g : UG) (hg : unitaryDet g = 1)
    (w : NativeDetKernel g) : NativeDetKernel g →L[ℝ] K :=
  mfderiv 𝓘(ℝ,NativeDetKernel g) IK (specialSliceParam j g hg) w

/-- The genuine chart at a U(1) point is differentiable at that point. -/
private theorem unitaryCutDifferentiableAt (z : U1) :
    MDifferentiableAt IR IR (chartAt ℝ z) z := by
  have he : ((extChartAt IR z) : U1 → ℝ) = chartAt ℝ z := by
    rw [extChartAt_coe, modelWithCornersSelf_coe, id_comp]
  rw [← he]
  have hn : (chartAt ℝ z).source ∈ 𝓝 z :=
    (chartAt ℝ z).open_source.mem_nhds (mem_chart_source ℝ z)
  have hh := (contMDiffOn_extChartAt (I := IR) (n := ∞) (x := z)).contMDiffAt hn
  exact hh.mdifferentiableAt (by simp)

/-- At every point of the original open chart the actual tangent
composes with the native ambient chart differential to exactly
the positive inclusion v ↦ (v,0); its image is the true determinant
differential kernel at that point, not merely the center's kernel. -/
theorem specialSliceTangent_exact (j : n) (g : UG) (hg : unitaryDet g = 1)
    {w : NativeDetKernel g} (hw : w ∈ specialSliceTarget j g hg) :
    (mfderiv IK 𝓘(ℝ,NativeDetKernel g × ℝ) (nativeDetOpenChart j g hg)
      (specialSliceParam j g hg w)).comp (specialSliceTangent j g hg w) =
        ContinuousLinearMap.inl ℝ (NativeDetKernel g) ℝ ∧
      (specialSliceTangent j g hg w).range = (nativeDetDeriv (specialSliceParam j g hg w)).ker := by
  let D := NativeDetKernel g
  let B := D × ℝ
  let φ : OpenPartialHomeomorph UG B := nativeDetOpenChart j g hg
  let q := specialSliceParam j g hg w
  let u : B := (w, 0)
  let i : D →L[ℝ] B := ContinuousLinearMap.inl ℝ D ℝ
  let r : B →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ D ℝ
  let A : K →L[ℝ] B := mfderiv IK 𝓘(ℝ,B) (φ : UG → B) q
  let C : B →L[ℝ] K := mfderiv 𝓘(ℝ,B) IK (φ.symm : B → UG) u
  let E : D →L[ℝ] K := specialSliceTangent j g hg w
  have hq : q ∈ φ.source := specialSliceParam_mem_source j g hg hw
  have hu : u ∈ φ.target := hw
  have hφq : φ q = u := specialSliceParam_full_readout j g hg hw
  have hψu : φ.symm u = q := rfl
  have hdF : MDifferentiableAt IK 𝓘(ℝ,B) (φ : UG → B) q :=
    ((nativeDetOpenChart_forward_smoothOn j g hg).contMDiffAt
      (φ.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hdG : MDifferentiableAt 𝓘(ℝ,B) IK (φ.symm : B → UG) u :=
    ((nativeDetOpenChart_inverse_smoothOn j g hg).contMDiffAt
      (φ.open_target.mem_nhds hu)).mdifferentiableAt (by simp)
  have evL : ((φ.symm : B → UG) ∘ (φ : UG → B)) =ᶠ[𝓝 q] id := by
    filter_upwards [φ.open_source.mem_nhds hq] with x hx
    exact φ.left_inv hx
  have evR : ((φ : UG → B) ∘ (φ.symm : B → UG)) =ᶠ[𝓝 u] id := by
    filter_upwards [φ.open_target.mem_nhds hu] with x hx
    exact φ.right_inv hx
  have hCQ : (mfderiv 𝓘(ℝ,B) IK (φ.symm : B → UG) (φ q) : B →L[ℝ] K) = C :=
    mfderiv_congr_point (I := 𝓘(ℝ,B)) (I' := IK) (f := (φ.symm : B → UG)) hφq
  have hAU : (mfderiv IK 𝓘(ℝ,B) (φ : UG → B) (φ.symm u) : K →L[ℝ] B) = A :=
    mfderiv_congr_point (I := IK) (I' := 𝓘(ℝ,B)) (f := (φ : UG → B)) hψu
  have hCA : C.comp A = ContinuousLinearMap.id ℝ K := calc
    _ = mfderiv IK IK ((φ.symm : B → UG) ∘ (φ : UG → B)) q :=
      (congrArg (fun L : B →L[ℝ] K => L.comp A) hCQ.symm).trans
        (mfderiv_comp_of_eq hdG hdF hφq).symm
    _ = _ := (evL.mfderiv_eq (I := IK) (I' := IK)).trans mfderiv_id
  have hAC : A.comp C = ContinuousLinearMap.id ℝ B := calc
    _ = mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) ((φ : UG → B) ∘ (φ.symm : B → UG)) u :=
      (congrArg (fun L : K →L[ℝ] B => L.comp C) hAU.symm).trans
        (mfderiv_comp_of_eq hdF hdG hψu).symm
    _ = _ := (evR.mfderiv_eq (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))).trans mfderiv_id
  have hdi : HasFDerivAt (i : D → B) i w :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := D) (F := B) i
  have he : E = C.comp i := by
    change mfderiv 𝓘(ℝ,D) IK ((φ.symm : B → UG) ∘ (i : D → B)) w = _
    rw [mfderiv_comp_of_eq hdG hdi.hasMFDerivAt.mdifferentiableAt (show i w = u from rfl),
      mfderiv_eq_fderiv, hdi.fderiv, show i w = u from rfl]
  have hδq : unitaryDet q = 1 :=
    (unitaryDet_eq_one_iff_special q).mpr (specialSliceParam_mem_special j g hg hw)
  have hdδ : MDifferentiableAt IK IR (unitaryDet : UG → U1) q :=
    unitaryDet_smooth.mdifferentiable (by simp) q
  let θ : U1 → ℝ := chartAt ℝ (unitaryDet g)
  have hdθ : MDifferentiableAt IR IR θ (unitaryDet q) := by
    change MDifferentiableAt IR IR (chartAt ℝ (unitaryDet g)) (unitaryDet q)
    rw [hδq, ← hg]
    exact unitaryCutDifferentiableAt _
  have hscalar : ((r : B → ℝ) ∘ (φ : UG → B)) =ᶠ[𝓝 q] θ ∘ (unitaryDet : UG → U1) := by
    filter_upwards [φ.open_source.mem_nhds hq] with x hx
    exact nativeDetOpenChart_snd j g hg hx
  have hdr : HasFDerivAt (r : B → ℝ) r (φ q) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := B) (F := ℝ) r
  have hscalar' :
      r.comp A = (mfderiv IR IR θ (unitaryDet q)).comp (nativeDetDeriv q) := by
    have h := hscalar.mfderiv_eq (I := IK) (I' := IR)
    rwa [mfderiv_comp q hdr.hasMFDerivAt.mdifferentiableAt hdF, mfderiv_eq_fderiv, hdr.fderiv,
      mfderiv_comp q hdθ hdδ] at h
  have hparam : MDifferentiableAt 𝓘(ℝ,D) IK (specialSliceParam j g hg) w :=
    ((specialSliceParam_contMDiffOn j g hg).contMDiffAt
      ((specialSliceTarget_open j g hg).mem_nhds hw)).mdifferentiableAt (by simp)
  have evδ : ((unitaryDet : UG → U1) ∘ specialSliceParam j g hg) =ᶠ[𝓝 w]
      (fun _ : D => (1 : U1)) := by
    filter_upwards [(specialSliceTarget_open j g hg).mem_nhds hw] with y hy
    exact (unitaryDet_eq_one_iff_special (specialSliceParam j g hg y)).mpr
      (specialSliceParam_mem_special j g hg hy)
  have hδE : (nativeDetDeriv q).comp E = 0 := calc
    _ = mfderiv 𝓘(ℝ,D) IR ((unitaryDet : UG → U1) ∘ specialSliceParam j g hg) w :=
      (mfderiv_comp w hdδ hparam).symm
    _ = _ := (evδ.mfderiv_eq (I := 𝓘(ℝ,D)) (I' := IR)).trans mfderiv_const
  change A.comp E = i ∧ E.range = (nativeDetDeriv q).ker
  refine ⟨?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    simp only [he, ContinuousLinearMap.comp_apply]
    exact DFunLike.congr_fun hAC (i x)
  · ext v
    constructor
    · rintro ⟨a, rfl⟩
      exact DFunLike.congr_fun hδE a
    · intro hv
      have hz : nativeDetDeriv q v = 0 := hv
      have hz' : (A v).2 = 0 := by
        have H := DFunLike.congr_fun hscalar' v
        change (A v).2 = mfderiv IR IR θ (unitaryDet q) (nativeDetDeriv q v) at H
        rwa [hz, map_zero] at H
      refine ⟨(A v).1, ?_⟩
      rw [he]
      change C ((A v).1, 0) = v
      rw [← hz', Prod.eta]
      exact DFunLike.congr_fun hCA v

/-- In particular the genuine local inclusion has injective tangent,
without any global manifold structure on the subgroup. -/
theorem specialSliceTangent_injective (j : n) (g : UG) (hg : unitaryDet g = 1)
    {w : NativeDetKernel g} (hw : w ∈ specialSliceTarget j g hg) :
    Function.Injective (specialSliceTangent j g hg w) := by
  intro a b h
  let A : K →L[ℝ] NativeDetKernel g × ℝ :=
    mfderiv IK 𝓘(ℝ,NativeDetKernel g × ℝ) (nativeDetOpenChart j g hg)
      (specialSliceParam j g hg w)
  have hA (x : NativeDetKernel g) : A (specialSliceTangent j g hg w x) = (x,0) :=
    DFunLike.congr_fun (specialSliceTangent_exact j g hg hw).1 x
  have hh : (a, (0 : ℝ)) = (b, (0 : ℝ)) := by rw [← hA a, ← hA b, h]
  exact congrArg Prod.fst hh

#print axioms specialSliceTangent_exact
#print axioms specialSliceTangent_injective
end CannasHarness.Chapter21ActualUnitarySpecialSliceTangent
