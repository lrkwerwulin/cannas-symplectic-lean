import CannasHarness.Chapter25NativeActualTangentChartOverlap
import CannasHarness.Chapter25NativeTwoFormSplittingSmooth
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch25NativeDirectSum
variable {E M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "IM" => 𝓘(ℝ,E)
local notation "Tan" => TangentSpace IM
local instance tangentModelNormedAdd (z : M) : NormedAddCommGroup (Tan z) :=
  inferInstanceAs (NormedAddCommGroup E)
local instance tangentModelNormedSpace (z : M) : NormedSpace ℝ (Tan z) :=
  ‹NormedSpace ℝ E›
abbrev NativeTwoSectionOnTangent := (z : M) → Tan z [⋀^Fin 2]→L[ℝ] W
abbrev NativeProjectionOnTangent := (z : M) → Tan z →L[ℝ] Tan z
local notation "TwoS" => (NativeTwoSectionOnTangent (E:=E) (M:=M) (W:=W))
local notation "Proj" => (NativeProjectionOnTangent (E:=E) (M:=M))
def nativePreferredChartTwoField (x : M) (a : TwoS) (q : E) : E [⋀^Fin 2]→L[ℝ] W :=
  nativeInChartTwoForm x ((extChartAt IM x).symm q) (a ((extChartAt IM x).symm q))
def nativePreferredChartProjField (x : M) (P : Proj) (q : E) : E →L[ℝ] E :=
  nativeInChartProjection x ((extChartAt IM x).symm q) (P ((extChartAt IM x).symm q))
def nativeSmoothTwoSection (a : TwoS) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (nativePreferredChartTwoField x a) (extChartAt IM x).target
def nativeSmoothTangentProjection (P : Proj) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (nativePreferredChartProjField x P) (extChartAt IM x).target
def nativeIntrinsicVertTwoField (P : Proj) (a : TwoS) : TwoS := fun z => vertTwoProjection (P z) (a z)
def nativeIntrinsicMixedTwoField (P : Proj) (a : TwoS) : TwoS := fun z => mixedTwoProjection (P z) (a z)
def nativeIntrinsicHorizTwoField (P : Proj) (a : TwoS) : TwoS := fun z => horizTwoProjection (P z) (a z)
private theorem native_unframe_intertwines_intrinsic {x z : M} (hx : z ∈ (chartAt E x).source)
    (P : Tan z →L[ℝ] Tan z) :
    (nativeTangentUnframe x z).comp (nativeInChartProjection x z P) = P.comp (nativeTangentUnframe x z) := by
  apply ContinuousLinearMap.ext
  intro u
  have hz : z ∈ (trivializationAt E Tan x).baseSet := by rwa [TangentBundle.trivializationAt_baseSet]
  change (trivializationAt E Tan x).symmL ℝ z
    ((trivializationAt E Tan x).continuousLinearMapAt ℝ z (P (nativeTangentUnframe x z u))) =
      P (nativeTangentUnframe x z u)
  exact (trivializationAt E Tan x).symmL_continuousLinearMapAt (R:=ℝ) hz _
theorem native_intrinsic_chart_component_identification {x z : M}
    (hx : z ∈ (chartAt E x).source) (P : Proj) (a : TwoS) :
    nativeInChartTwoForm x z (nativeIntrinsicVertTwoField P a z) =
      vertTwoProjection (nativeInChartProjection x z (P z)) (nativeInChartTwoForm x z (a z)) ∧
    nativeInChartTwoForm x z (nativeIntrinsicMixedTwoField P a z) =
      mixedTwoProjection (nativeInChartProjection x z (P z)) (nativeInChartTwoForm x z (a z)) ∧
    nativeInChartTwoForm x z (nativeIntrinsicHorizTwoField P a z) =
      horizTwoProjection (nativeInChartProjection x z (P z)) (nativeInChartTwoForm x z (a z)) := by
  have ht := native_unframe_intertwines_intrinsic hx (P z)
  exact ⟨(vertTwoProjection_pullback (nativeTangentUnframe x z)
    (nativeInChartProjection x z (P z)) (P z) ht (a z)).symm,
    (mixedTwoProjection_pullback (nativeTangentUnframe x z)
      (nativeInChartProjection x z (P z)) (P z) ht (a z)).symm,
    (horizTwoProjection_pullback (nativeTangentUnframe x z)
      (nativeInChartProjection x z (P z)) (P z) ht (a z)).symm⟩
variable [FiniteDimensional ℝ E]
theorem native_intrinsic_component_fields_smooth (P : Proj) (a : TwoS)
    (hP : nativeSmoothTangentProjection P) (ha : nativeSmoothTwoSection a) :
    nativeSmoothTwoSection (nativeIntrinsicVertTwoField P a) ∧
      nativeSmoothTwoSection (nativeIntrinsicMixedTwoField P a) ∧
      nativeSmoothTwoSection (nativeIntrinsicHorizTwoField P a) := by
  have he (x : M) :
      ContDiffOn ℝ ∞ (nativePreferredChartTwoField x (nativeIntrinsicVertTwoField P a))
        (extChartAt IM x).target ∧
      ContDiffOn ℝ ∞ (nativePreferredChartTwoField x (nativeIntrinsicMixedTwoField P a))
        (extChartAt IM x).target ∧
      ContDiffOn ℝ ∞ (nativePreferredChartTwoField x (nativeIntrinsicHorizTwoField P a))
        (extChartAt IM x).target := by
    obtain ⟨hv,hm,hh⟩ := nativeTwoForm_threeProjections_smoothOn (ha x) (hP x)
    have hs {q : E} (hq : q ∈ (extChartAt IM x).target) :
        (extChartAt IM x).symm q ∈ (chartAt E x).source := by
      rw [← extChartAt_source IM]
      exact (extChartAt IM x).map_target hq
    exact ⟨hv.congr (fun q hq => (native_intrinsic_chart_component_identification (hs hq) P a).1),
      hm.congr (fun q hq => (native_intrinsic_chart_component_identification (hs hq) P a).2.1),
      hh.congr (fun q hq => (native_intrinsic_chart_component_identification (hs hq) P a).2.2)⟩
  exact ⟨fun x => (he x).1,fun x => (he x).2.1,fun x => (he x).2.2⟩
theorem native_global_smooth_twoForm_field_unique_splitting (P : Proj) (a : TwoS)
    (hP : nativeSmoothTangentProjection P) (ha : nativeSmoothTwoSection a)
    (hI : ∀ z, (P z).comp (P z) = P z) :
    ∃! t : TwoS × TwoS × TwoS,
      nativeSmoothTwoSection t.1 ∧ nativeSmoothTwoSection t.2.1 ∧ nativeSmoothTwoSection t.2.2 ∧
      (∀ z, vertTwoProjection (P z) (t.1 z) = t.1 z) ∧
      (∀ z, mixedTwoProjection (P z) (t.2.1 z) = t.2.1 z) ∧
      (∀ z, horizTwoProjection (P z) (t.2.2 z) = t.2.2 z) ∧
      ∀ z, t.1 z + t.2.1 z + t.2.2 z = a z := by
  let v := nativeIntrinsicVertTwoField P a
  let m := nativeIntrinsicMixedTwoField P a
  let h := nativeIntrinsicHorizTwoField P a
  obtain ⟨hv,hm,hh⟩ := native_intrinsic_component_fields_smooth P a hP ha
  refine ⟨(v,m,h),⟨hv,hm,hh,
    fun z => vertTwoProjection_idempotent (P z) (hI z) (a z),
    fun z => mixedTwoProjection_idempotent (P z) (hI z) (a z),
    fun z => horizTwoProjection_idempotent (P z) (hI z) (a z),?_⟩,?_⟩
  · intro z
    exact (nativeTwoFormThreeWayEquiv (P z) (hI z)).symm_apply_apply (a z)
  · rintro ⟨V,U,H⟩ ⟨_,_,_,hV,hU,hH,hall⟩
    have hx (z : M) : V z = v z ∧ U z = m z ∧ H z = h z := by
      let T := nativeTwoFormThreeWayEquiv (W:=W) (P z) (hI z)
      let r : LinearMap.range (vertTwoProjection (W:=W) (P z)) ×
          LinearMap.range (mixedTwoProjection (W:=W) (P z)) ×
            LinearMap.range (horizTwoProjection (W:=W) (P z)) :=
        (⟨V z,⟨V z,hV z⟩⟩,⟨U z,⟨U z,hU z⟩⟩,⟨H z,⟨H z,hH z⟩⟩)
      have hr : T.symm r = a z := hall z
      have he : r = T (a z) := T.symm.injective (hr.trans (T.symm_apply_apply (a z)).symm)
      exact ⟨congrArg Subtype.val (congrArg Prod.fst he),
        congrArg Subtype.val (congrArg Prod.fst (congrArg Prod.snd he)),
        congrArg Subtype.val (congrArg Prod.snd (congrArg Prod.snd he))⟩
    exact Prod.ext (funext fun z => (hx z).1)
      (Prod.ext (funext fun z => (hx z).2.1) (funext fun z => (hx z).2.2))
#print axioms native_intrinsic_chart_component_identification
#print axioms native_intrinsic_component_fields_smooth
#print axioms native_global_smooth_twoForm_field_unique_splitting
end CannasHarness.Smooth.Ch25NativeDirectSum
