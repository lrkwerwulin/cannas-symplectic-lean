import CannasHarness.CodexAIGCChapter13SymplecticBundle
import CannasHarness.Chapter13NativeMetricOperator
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-! # A metric on the actual arbitrary real smooth vector bundle
The metric is constructed by the native convex-section/partition-of-unity
 theorem; metric gluing is not a hypothesis of the final book result.
The finite-dimensional base model is the textbook manifold convention. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch13BundleMetricConstruction
open Ch13NativeMetricOperator

abbrev BilinModel (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  F →L[ℝ] F →L[ℝ] ℝ
abbrev BilinBundle {M : Type*} (B : M → Type*) [∀ x, NormedAddCommGroup (B x)]
    [∀ x, NormedSpace ℝ (B x)] := fun x => B x →L[ℝ] B x →L[ℝ] ℝ

def PositiveMetric {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  (∀ u v, g u v = g v u) ∧ ∀ u, u ≠ 0 → 0 < g u u

theorem positiveMetric_convex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    Convex ℝ {g : V →L[ℝ] V →L[ℝ] ℝ | PositiveMetric g} := by
  intro g hg h hh a b ha hb hab
  constructor
  · intro u v
    change a * g u v + b * h u v = a * g v u + b * h v u
    rw [hg.1 u v,hh.1 u v]
  · intro u hu
    change 0 < a * g u u + b * h u u
    have hg0 := hg.2 u hu
    have hh0 := hh.2 u hu
    have hab0 : 0 < a ∨ 0 < b := by
      by_contra! hn
      linarith
    rcases hab0 with ha0 | hb0
    · exact add_pos_of_pos_of_nonneg (mul_pos ha0 hg0) (mul_nonneg hb hh0.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hg0.le) (mul_pos hb0 hh0)

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
variable (B : M → Type*) [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)]
  [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℝ F B]
local notation "IE" => 𝓘(ℝ,E)

def referenceMetric : BilinModel F :=
  (innerSL ℝ (E := Hilbert F)).bilinearComp
    (modelEquiv (E := F)).toContinuousLinearMap (modelEquiv (E := F)).toContinuousLinearMap

theorem referenceMetric_positive : PositiveMetric (referenceMetric (F := F)) := by
  constructor
  · intro u v
    change inner ℝ ((modelEquiv (E := F)) u) ((modelEquiv (E := F)) v) =
      inner ℝ ((modelEquiv (E := F)) v) ((modelEquiv (E := F)) u)
    exact real_inner_comm _ _
  · intro u hu
    change 0 < inner ℝ ((modelEquiv (E := F)) u) ((modelEquiv (E := F)) u)
    exact real_inner_self_pos.mpr (fun h => hu ((modelEquiv (E := F)).injective
      (h.trans (map_zero _).symm)))

/-- Pull the fixed positive model pairing to the original varying fibers. -/
def localMetric (a : M) (x : M) : BilinBundle B x :=
  let e := trivializationAt F B a
  (referenceMetric (F := F)).bilinearComp
    (e.continuousLinearMapAt ℝ x) (e.continuousLinearMapAt ℝ x)

theorem localMetric_positive (a x : M) (hx : x ∈ (trivializationAt F B a).baseSet) :
    PositiveMetric (localMetric (F := F) B a x) := by
  let e := trivializationAt F B a
  have hi : Function.Injective (e.continuousLinearMapAt ℝ x) := by
    rw [← e.coe_continuousLinearEquivAt_eq hx]
    exact (e.continuousLinearEquivAt ℝ x hx).injective
  constructor
  · intro u v
    exact (referenceMetric_positive (F := F)).1 _ _
  · intro u hu
    exact (referenceMetric_positive (F := F)).2 _
      (fun h => hu (hi (h.trans (map_zero _).symm)))

variable [IsManifold 𝓘(ℝ,E) ∞ M] [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]

omit [FiniteDimensional ℝ F] in
/-- The double-Hom bundle's actual trivialization coefficients equal the
literal bilinear pullback on its original fibers. -/
theorem bilin_trivialization_eval (g : ∀ x, BilinBundle B x) (a x : M)
    (hx : x ∈ (trivializationAt F B a).baseSet) (u v : F) :
    ((trivializationAt (BilinModel F) (BilinBundle B) a)
      (TotalSpace.mk' (BilinModel F) x (g x))).2 u v =
      g x ((trivializationAt F B a).symmL ℝ x u)
        ((trivializationAt F B a).symmL ℝ x v) := by
  rw [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hx hx (by simp)]
  change (Bundle.Trivial.trivialization M ℝ).linearMapAt ℝ x
    (g x ((trivializationAt F B a).symmL ℝ x u)
      ((trivializationAt F B a).symmL ℝ x v)) = _
  rw [Bundle.Trivial.linearMapAt_trivialization]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Each local positive metric is an actual smooth section of the
bilinear-form bundle on its native atlas neighborhood. -/
theorem localMetric_smooth (a : M) :
    ContMDiffOn IE (ModelWithCorners.prod IE 𝓘(ℝ,BilinModel F)) ∞
      (fun x => TotalSpace.mk' (BilinModel F) x (localMetric (F := F) B a x))
      (trivializationAt F B a).baseSet := by
  let e := trivializationAt F B a
  let eh := trivializationAt (BilinModel F) (BilinBundle B) a
  have hbase : eh.baseSet = e.baseSet := by
    ext x
    simp [eh,e,hom_trivializationAt]
  apply (eh.contMDiffOn_section_iff e.open_baseSet (by rw [hbase])).mpr
  apply (contMDiffOn_const (c := referenceMetric (F := F))).congr
  intro x hx
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [bilin_trivialization_eval B _ a x hx]
  change referenceMetric (e.continuousLinearMapAt ℝ x (e.symmL ℝ x u))
    (e.continuousLinearMapAt ℝ x (e.symmL ℝ x v)) = referenceMetric u v
  rw [e.continuousLinearMapAt_symmL hx,e.continuousLinearMapAt_symmL hx]

/-- Smooth positive metrics on the actual vector bundle, not the tangent
bundle and not a supplied model-space coefficient family. -/
structure SmoothBundleMetric where
  pairing : ∀ x, BilinBundle B x
  positive : ∀ x, PositiveMetric (pairing x)
  smooth : ContMDiff IE (ModelWithCorners.prod IE 𝓘(ℝ,BilinModel F)) ∞
    (fun x => TotalSpace.mk' (BilinModel F) x (pairing x))

variable [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M]

/-- Native smooth convex-section gluing discharges the metric-existence
step for every real finite-rank smooth vector bundle in the book. -/
theorem smoothBundleMetric_exists : Nonempty (SmoothBundleMetric (E := E) (F := F) B) := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H := E) (M := M)
  letI : SigmaCompactSpace M := inferInstance
  obtain ⟨g,hg⟩ := exists_contMDiffSection_forall_mem_convex_of_local IE
    (BilinBundle B) (fun _ => {b | PositiveMetric b}) (fun _ => positiveMetric_convex) (by
      intro a
      refine ⟨(trivializationAt F B a).baseSet,
        (trivializationAt F B a).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' a),
        localMetric (F := F) B a,localMetric_smooth B a,?_⟩
      intro x hx
      exact localMetric_positive B a x hx)
  exact ⟨⟨g,hg,g.contMDiff⟩⟩

end CannasHarness.Smooth.Ch13BundleMetricConstruction
