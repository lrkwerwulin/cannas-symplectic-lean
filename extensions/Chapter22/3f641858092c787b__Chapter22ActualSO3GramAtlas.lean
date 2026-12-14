import CannasHarness.Chapter22ActualSO3GramIdentityChart
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Cannas da Silva §22.4, actual SO(3) group carrier.
The already constructed Gram identity chart covers the original group
by genuine left translations. Their full native overlap maps are smooth.
No Lie-group smoothness is asserted merely by installing this atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3GramAtlas

open Chapter22ActualSO3GramIdentityChart
local notation "IS" => (𝓘(ℝ,Skew))

/-- Actual left multiplication with precisely the inherited matrix topology. -/
def so3LeftHomeomorph (g : SO3) : SO3 ≃ₜ SO3 where
  toEquiv := Equiv.mulLeft g
  continuous_toFun := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun h : SO3 ↦ g.val * h.val)
    exact continuous_const.mul continuous_subtype_val
  continuous_invFun := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun h : SO3 ↦ (g⁻¹).val * h.val)
    exact continuous_const.mul continuous_subtype_val

@[simp] theorem so3LeftHomeomorph_apply (g h : SO3) :
    so3LeftHomeomorph g h = g*h := rfl

@[simp] theorem so3LeftHomeomorph_symm_apply (g h : SO3) :
    (so3LeftHomeomorph g).symm h = g⁻¹*h := rfl

/-- The original Gram chart at the identity, moved to the actual rotation g. -/
def translatedGramChart (g : SO3) : OpenPartialHomeomorph SO3 Skew :=
  ((so3LeftHomeomorph g⁻¹).toOpenPartialHomeomorph).trans actualSO3IdentityGramChart

theorem translatedGramChart_apply (g h : SO3) :
    translatedGramChart g h = actualSO3IdentityGramChart (g⁻¹*h) := rfl

theorem translatedGramChart_symm_apply (g : SO3) (X : Skew) :
    (translatedGramChart g).symm X = g * actualSO3IdentityGramChart.symm X := by
  change g⁻¹⁻¹ * actualSO3IdentityGramChart.symm X = _
  rw [inv_inv]

theorem translatedGramChart_source (g : SO3) :
    (translatedGramChart g).source =
      {h : SO3 | g⁻¹*h ∈ actualSO3IdentityGramChart.source} := by
  rw [translatedGramChart,OpenPartialHomeomorph.trans_source]
  change (univ : Set SO3) ∩ ((fun h : SO3 ↦ g⁻¹*h) ⁻¹' actualSO3IdentityGramChart.source) = _
  rw [univ_inter]
  rfl

theorem translatedGramChart_target (g : SO3) :
    (translatedGramChart g).target = actualSO3IdentityGramChart.target := by
  rw [translatedGramChart,OpenPartialHomeomorph.trans_target]
  change actualSO3IdentityGramChart.target ∩ (actualSO3IdentityGramChart.symm ⁻¹' univ) = _
  rw [preimage_univ,inter_univ]

theorem translatedGramChart_center (g : SO3) :
    g ∈ (translatedGramChart g).source ∧ translatedGramChart g g = 0 := by
  constructor
  · rw [translatedGramChart_source]
    change g⁻¹*g ∈ actualSO3IdentityGramChart.source
    rw [inv_mul_cancel]
    exact actualSO3IdentityGramChart_at_one.1
  · rw [translatedGramChart_apply,inv_mul_cancel]
    exact actualSO3IdentityGramChart_at_one.2

theorem translatedGramChart_at_one :
    translatedGramChart (1:SO3) = actualSO3IdentityGramChart := by
  apply OpenPartialHomeomorph.toPartialEquiv_injective
  apply PartialEquiv.ext
  · intro g
    change translatedGramChart (1:SO3) g = actualSO3IdentityGramChart g
    rw [translatedGramChart_apply,inv_one,one_mul]
  · intro X
    change (translatedGramChart (1:SO3)).symm X = actualSO3IdentityGramChart.symm X
    rw [translatedGramChart_symm_apply,one_mul]
  · rw [translatedGramChart_source]
    ext g
    change ((1:SO3)⁻¹*g ∈ actualSO3IdentityGramChart.source) ↔
      g ∈ actualSO3IdentityGramChart.source
    rw [inv_one,one_mul]

theorem translatedGramChart_cover :
    (⋃ g : SO3, (translatedGramChart g).source) = univ := by
  ext g
  exact ⟨fun _ ↦ mem_univ _,fun _ ↦ mem_iUnion.mpr ⟨g,(translatedGramChart_center g).1⟩⟩

/-- Chart changes use the actual fixed matrix h⁻¹g, not a second chart model. -/
def translatedGramChange (g h : SO3) : OpenPartialHomeomorph Skew Skew :=
  (translatedGramChart g).symm.trans (translatedGramChart h)

theorem translatedGramChange_source (g h : SO3) (X : Skew) :
    X ∈ (translatedGramChange g h).source ↔
      X ∈ actualSO3IdentityGramChart.target ∧
        (h⁻¹*g)*actualSO3IdentityGramChart.symm X ∈ actualSO3IdentityGramChart.source := by
  rw [translatedGramChange,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,translatedGramChart_target]
  simp only [mem_inter_iff,mem_preimage,translatedGramChart_source,mem_setOf_eq,
    translatedGramChart_symm_apply,mul_assoc]

theorem translatedGramChange_formula (g h : SO3) (X : Skew) :
    translatedGramChange g h X = nativeForwardExtension
      ((h⁻¹*g).val * (actualSO3IdentityGramChart.symm X).val) := by
  rw [translatedGramChange,OpenPartialHomeomorph.trans_apply,translatedGramChart_apply,
    translatedGramChart_symm_apply,← mul_assoc]
  rfl

theorem translatedGramChart_inverse_ambient_smooth (g : SO3) :
    ContDiffOn ℝ ∞ (fun X : Skew ↦ ((translatedGramChart g).symm X).val)
      (translatedGramChart g).target := by
  rw [translatedGramChart_target]
  have hs : ContDiffOn ℝ ∞ (fun X : Skew ↦ g.val *
      (actualSO3IdentityGramChart.symm X).val) actualSO3IdentityGramChart.target :=
    contDiffOn_const.mul actualSO3IdentityGramChart_inverse_smooth
  exact hs.congr (fun X _ ↦ congrArg Subtype.val (translatedGramChart_symm_apply g X))

/-- Smooth on the entire actual overlap domain, in each direction by
interchanging the two original charts. -/
theorem translatedGramChange_smooth (g h : SO3) :
    ContDiffOn ℝ ∞ (translatedGramChange g h : Skew → Skew) (translatedGramChange g h).source := by
  have hM : ContDiffOn ℝ ∞ (fun X : Skew ↦ (h⁻¹*g).val *
      (actualSO3IdentityGramChart.symm X).val) actualSO3IdentityGramChart.target :=
    contDiffOn_const.mul actualSO3IdentityGramChart_inverse_smooth
  have hf := nativeForwardExtension_smooth.comp_contDiffOn hM
  exact hf.congr_mono (fun X _ ↦ translatedGramChange_formula g h X)
    (fun X hX ↦ ((translatedGramChange_source g h X).mp hX).1)

@[reducible] def actualSO3GramChartedSpace : ChartedSpace Skew SO3 where
  atlas := range translatedGramChart
  chartAt := translatedGramChart
  mem_chart_source g := (translatedGramChart_center g).1
  chart_mem_atlas g := mem_range_self g

attribute [local instance] actualSO3GramChartedSpace

theorem actualSO3Gram_chartAt (g : SO3) : chartAt Skew g = translatedGramChart g := rfl

theorem actualSO3Gram_isManifold : IsManifold IS ∞ SO3 := by
  apply isManifold_of_contDiffOn IS ∞ SO3
  rintro _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,
    ModelWithCorners.range_eq_univ,range_id,preimage_id,inter_univ,translatedGramChange]
    using translatedGramChange_smooth g h

#print axioms so3LeftHomeomorph
#print axioms translatedGramChart_at_one
#print axioms translatedGramChart_cover
#print axioms translatedGramChart_inverse_ambient_smooth
#print axioms translatedGramChange_source
#print axioms translatedGramChange_smooth
#print axioms actualSO3GramChartedSpace
#print axioms actualSO3Gram_isManifold
end CannasHarness.Chapter22ActualSO3GramAtlas
