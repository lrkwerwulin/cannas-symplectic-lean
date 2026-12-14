import CannasHarness.Chapter21ActualOrthogonalGramOverlap
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
Cannas da Silva §21.2, PDF136 printed p.128 b003. Install the already
verified actual same-carrier Gram charts as a native smooth atlas on
the full real O(n). The preferred actual chart identifies its matrix
inclusion derivative with X ↦ QX. Group operations are not proved here.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

noncomputable section
open Set Function Matrix Topology
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold

namespace CannasHarness.Chapter21ActualOrthogonalGramAtlas
open CannasHarness.Chapter21ActualOrthogonalGramChart
open CannasHarness.Chapter21ActualOrthogonalGramOverlap
open CannasHarness.Chapter21ActualOrthogonalSignSheets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "O" => Matrix.orthogonalGroup ι ℝ
local notation "K" => GramSkew (ι := ι)
local notation "I" => 𝓘(ℝ,K)
local notation "J" => 𝓘(ℝ,M)
local notation "e" => actualOrthogonalGramChart

/-- The named atlas uses the exact previously checked local Gram charts
on the original full O(n), without changing the stock subtype topology. -/
@[implicit_reducible]
def nativeOrthogonalChartedSpace : ChartedSpace K O where
  atlas := Set.range e
  chartAt := e
  mem_chart_source Q := (actualOrthogonalGramChart_at_center Q).1
  chart_mem_atlas Q := mem_range_self Q

attribute [local instance] nativeOrthogonalChartedSpace

theorem nativeOrthogonal_chartAt (Q : O) : chartAt K Q = e Q := rfl

theorem nativeOrthogonal_atlas : atlas K O = Set.range e := rfl

theorem nativeOrthogonal_coverage :
    (⋃ Q : O, (chartAt K Q).source) = Set.univ := by
  ext Q
  exact ⟨fun _ => mem_univ _,fun _ => mem_iUnion.mpr
    ⟨Q,(actualOrthogonalGramChart_at_center Q).1⟩⟩

/-- Both sign sheets are included in this one actual smooth atlas. -/
theorem nativeOrthogonal_isManifold : IsManifold I ∞ O := by
  apply isManifold_of_contDiffOn I ∞ O
  rintro _ _ ⟨Q,rfl⟩ ⟨R,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,
    ModelWithCorners.range_eq_univ,range_id,preimage_id,inter_univ,
    actualOrthogonalGramTransition] using actualOrthogonalGramTransition_smooth Q R

attribute [local instance] nativeOrthogonal_isManifold

theorem nativeOrthogonal_hausdorff : T2Space O := inferInstance

theorem nativeOrthogonal_secondCountable : SecondCountableTopology O := by
  letI : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))
  infer_instance

/-- This is the actual Mathlib extended chart, not a second model
placed on the original orthogonal group. -/
theorem nativeOrthogonal_extChartAt (Q : O) : extChartAt I Q = (e Q).toPartialEquiv := by
  simp only [extChartAt,nativeOrthogonal_chartAt,OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv,PartialEquiv.trans_refl]

theorem nativeOrthogonal_inclusion_smooth : ContMDiff I J ∞ ((↑) : O → M) := by
  apply contMDiff_iff.mpr
  refine ⟨continuous_subtype_val,?_⟩
  intro Q A
  rw [nativeOrthogonal_extChartAt,extChartAt_model_space_eq_id]
  simp only [PartialEquiv.refl_source,preimage_univ,inter_univ,PartialEquiv.refl_coe,id_comp]
  change ContDiffOn ℝ ∞ (fun X : K => ((e Q).symm X).val) (e Q).target
  exact actualOrthogonalGramChart_inverse_smooth Q

theorem nativeOrthogonal_inclusion_hasMFDerivAt (Q : O) :
    HasMFDerivAt I J ((↑) : O → M) Q (orthogonalGramTangent Q) := by
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  have hQ : (e Q).toPartialEquiv Q = 0 := (actualOrthogonalGramChart_at_center Q).2
  rw [writtenInExtChartAt,nativeOrthogonal_extChartAt,extChartAt_model_space_eq_id,
    hQ,ModelWithCorners.range_eq_univ,PartialEquiv.refl_coe,id_comp]
  exact (actualOrthogonalGramChart_inverse_hasFDerivAt_zero Q).hasFDerivWithinAt

theorem nativeOrthogonal_inclusion_mfderiv (Q : O) :
    mfderiv I J ((↑) : O → M) Q = orthogonalGramTangent Q :=
  (nativeOrthogonal_inclusion_hasMFDerivAt Q).mfderiv

theorem nativeOrthogonal_inclusion_mfderiv_apply (Q : O) (X : K) :
    mfderiv I J ((↑) : O → M) Q X = Q.val * X.val := by
  exact (congrArg (fun L : K →L[ℝ] M => L X) (nativeOrthogonal_inclusion_mfderiv Q)).trans
    (orthogonalGramTangent_eval Q X)

theorem nativeOrthogonal_inclusion_mfderiv_injective (Q : O) :
    Function.Injective (mfderiv I J ((↑) : O → M) Q) := by
  rw [nativeOrthogonal_inclusion_mfderiv]
  intro X Y hXY
  apply Subtype.ext
  apply (orthogonalCentering Q).symm.injective
  exact hXY

/-- In positive dimension the atlas really contains a preferred
chart at each literal coordinate reflection, in the negative sheet. -/
theorem nativeOrthogonal_reflection_chart (i : ι) :
    (coordinateReflection i).val.det = -1 ∧
    coordinateReflection i ∈ (chartAt K (coordinateReflection i)).source ∧
    ∀ A : O, A ∈ (chartAt K (coordinateReflection i)).source → A.val.det = -1 := by
  have hd : (coordinateReflection i).val.det = -1 := reflectionMatrix_det i
  refine ⟨hd,mem_chart_source K _,?_⟩
  intro A hA
  rw [nativeOrthogonal_chartAt] at hA
  exact (actualOrthogonalGramChart_source_same_det (coordinateReflection i) A hA).trans hd

#print axioms nativeOrthogonal_chartAt
#print axioms nativeOrthogonal_atlas
#print axioms nativeOrthogonal_coverage
#print axioms nativeOrthogonal_isManifold
#print axioms nativeOrthogonal_hausdorff
#print axioms nativeOrthogonal_secondCountable
#print axioms nativeOrthogonal_extChartAt
#print axioms nativeOrthogonal_inclusion_smooth
#print axioms nativeOrthogonal_inclusion_mfderiv
#print axioms nativeOrthogonal_inclusion_mfderiv_injective
#print axioms nativeOrthogonal_reflection_chart

end CannasHarness.Chapter21ActualOrthogonalGramAtlas
