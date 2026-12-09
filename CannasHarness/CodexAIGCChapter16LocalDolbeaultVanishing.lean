import CannasHarness.CodexAIGCDolbeault

/-! Cannas da Silva §16.2, printed p. 94 / PDF 102:b006:
local vanishing of positive-antiholomorphic-degree Dolbeault cohomology. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped ContDiff Manifold

namespace CannasHarness.Smooth

open TopologicalSpace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The canonical chart on an open subtype is a restriction of the
ambient chart, so the open inclusion has identity tangent map. -/
theorem mfderiv_openInclusion (U : Opens M) (x : U) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) x =
      ContinuousLinearMap.id ℝ E := by
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) x :=
    contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [mfderiv, if_pos hd, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  change fderiv ℝ
    (fun y ↦ chartAt E x.val ((chartAt E x).symm y).val)
    (chartAt E x x) = _
  have h := U.chartAt_subtype_val_symm_eventuallyEq (H := E) (x := x)
  have h' : (fun y ↦ chartAt E x.val ((chartAt E x).symm y).val) =ᶠ[
      nhds (chartAt E x.val x.val)] id := by
    filter_upwards [h, (chartAt E x.val).open_target.mem_nhds
      ((chartAt E x.val).map_source (mem_chart_source E x.val))] with y hy hyt
    change (chartAt E x.val).symm y = ((chartAt E x).symm y).val at hy
    rw [← hy, (chartAt E x.val).right_inv hyt]
    rfl
  change fderiv ℝ _ (chartAt E x.val x.val) = _
  rw [h'.fderiv_eq, fderiv_id]

/-- The smooth almost complex structure on an actual open submanifold
is the restriction when its endomorphisms intertwine with the tangent
map of the inclusion. -/
def IsOpenRestrictionOf (U : Opens M) (J : AlmostComplexStructure E M)
    (JU : AlmostComplexStructure E U) : Prop :=
  ∀ (x : U) (v : TangentSpace 𝓘(ℝ, E) x),
    let di := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) x
    di (JU.endomorphism x v) = J.endomorphism x.val (di v)

omit [FiniteDimensional ℝ E] in
/-- The restriction condition is the pointwise restriction of the
ambient field, not an arbitrary smooth almost complex structure. -/
theorem isOpenRestrictionOf_iff (U : Opens M) (J : AlmostComplexStructure E M)
    (JU : AlmostComplexStructure E U) :
    IsOpenRestrictionOf U J JU ↔
      ∀ (x : U) (v : TangentSpace 𝓘(ℝ, E) x),
        JU.endomorphism x v = J.endomorphism x.val v := by
  unfold IsOpenRestrictionOf
  simp only [mfderiv_openInclusion]
  rfl

/-- One open neighborhood works for all nonnegative first degrees and
positive second degrees. Its cohomology uses the actual smooth forms,
bidegree, exterior derivative and Dolbeault quotient on the open subtype. -/
def localDolbeaultVanishingStatement (J : AlmostComplexStructure E M) : Prop :=
  HasInducingComplexAtlas J → ∀ p : M, ∃ (U : Opens M) (JU : AlmostComplexStructure E U),
    p ∈ U ∧ IsOpenRestrictionOf U J JU ∧
      ∀ (r s : ℕ), 0 < s → Subsingleton (DolbeaultCohomology JU r s)

#print axioms mfderiv_openInclusion
#print axioms IsOpenRestrictionOf
#print axioms isOpenRestrictionOf_iff
#print axioms localDolbeaultVanishingStatement

end CannasHarness.Smooth
