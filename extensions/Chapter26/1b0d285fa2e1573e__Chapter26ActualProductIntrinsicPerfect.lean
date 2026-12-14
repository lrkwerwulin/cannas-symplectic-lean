import CannasHarness.Chapter26ActualProductInvariantFields
import CannasHarness.Chapter26RealLieIdealDerivedSpan
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The true tangent Lie bracket of the actual group product and genuine
perfection of that product. This is independent of the older algebra-only
mixed classical product. No Lie structure is posited on the product. -/

namespace CannasHarness.Smooth.Ch26LieGroupProduct

open Set Function Filter Topology IsManifold VectorField Ch26LieProduct
open scoped Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem vectorField_prodMap_bracket
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u v : E → E) (r s : F → F) (p : E × F)
    (hu : DifferentiableAt ℝ u p.1) (hv : DifferentiableAt ℝ v p.1)
    (hr : DifferentiableAt ℝ r p.2) (hs : DifferentiableAt ℝ s p.2) :
    VectorField.lieBracket ℝ (Prod.map u r) (Prod.map v s) p =
      Prod.map (VectorField.lieBracket ℝ u v) (VectorField.lieBracket ℝ r s) p := by
  have h₁ := (HasFDerivAt.prodMap p hu.hasFDerivAt hr.hasFDerivAt).fderiv
  have h₂ := (HasFDerivAt.prodMap p hv.hasFDerivAt hs.hasFDerivAt).fderiv
  change (fderiv ℝ (Prod.map v s) p) (Prod.map u r p) -
    (fderiv ℝ (Prod.map u r) p) (Prod.map v s p) = _
  exact (congrArg₂ (fun A B : (E × F) →L[ℝ] (E × F) =>
    A (Prod.map u r p) - B (Prod.map v s p)) h₂ h₁).trans rfl

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] [TopologicalSpace G] [Group G] [ChartedSpace H G]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless] [LieGroup I ∞ G]

local instance productNativeFirstThree : LieGroup I (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

local instance productNativeFirstTwo : IsManifold I 2 G :=
  IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

theorem groupUnitChartField_differentiable (u : GroupLieAlgebra I G) :
    DifferentiableAt ℝ (groupUnitChartField I u) (extChartAt I (1:G) (1:G)) := by
  have h := mdifferentiableAt_mulInvariantVectorField (I := I) (g := (1:G)) u
  have hf := (h.mdifferentiableWithinAt (s := (Set.univ : Set G))).differentiableWithinAt_mpullbackWithin_vectorField
  simpa only [groupUnitChartField,Set.preimage_univ,Set.univ_inter,ModelWithCorners.range_eq_univ,
    differentiableWithinAt_univ,mpullbackWithin_univ] using hf

omit [CompleteSpace E] in
theorem groupTangentBracket_chart_formula (u v : GroupLieAlgebra I G) :
    (show E from (⁅u,v⁆ : GroupLieAlgebra I G)) =
      VectorField.lieBracket ℝ (groupUnitChartField I u) (groupUnitChartField I v)
        (extChartAt I (1:G) (1:G)) := by
  rw [GroupLieAlgebra.bracket_def,← mlieBracketWithin_univ,mlieBracketWithin_apply]
  simp only [groupUnitChartField,mfderiv_extChartAt_self,ContinuousLinearMap.inverse_id,
    Set.preimage_univ,Set.univ_inter,ModelWithCorners.range_eq_univ,
    lieBracketWithin_univ,mpullbackWithin_univ]
  rfl

variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace K] [TopologicalSpace N] [Group N] [ChartedSpace K N]
  (J : ModelWithCorners ℝ F K) [J.Boundaryless] [LieGroup J ∞ N]
local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔥" => GroupLieAlgebra J N
local notation "𝔭" => GroupLieAlgebra (I.prod J) (G × N)

local instance productNativeSecondThree : LieGroup J (minSmoothness ℝ 3) N := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

local instance productNativeProductThree : LieGroup (I.prod J) (minSmoothness ℝ 3) (G × N) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

/-- The actual native binary product bracket is coordinatewise, derived
from the actual product invariant vector fields and their local bracket. -/
theorem native_product_tangentBracket (u v : 𝔭) :
    (show E × F from (⁅u,v⁆ : 𝔭)) =
      ( (show E from (⁅(show 𝔤 from (show E × F from u).1),
          (show 𝔤 from (show E × F from v).1)⁆ : 𝔤)),
        (show F from (⁅(show 𝔥 from (show E × F from u).2),
          (show 𝔥 from (show E × F from v).2)⁆ : 𝔥)) ) := by
  let p := (extChartAt I (1:G) (1:G),extChartAt J (1:N) (1:N))
  have hp : extChartAt (I.prod J) (1:G × N) (1:G × N) = p := by
    rw [extChartAt_prod]
    rfl
  have hn : (extChartAt I (1:G)).target ×ˢ (extChartAt J (1:N)).target ∈ 𝓝 p := by
    change _ ∈ 𝓝 (extChartAt I (1:G) (1:G),extChartAt J (1:N) (1:N))
    rw [nhds_prod_eq]
    exact prod_mem_prod (extChartAt_target_mem_nhds (I := I) (1:G))
      (extChartAt_target_mem_nhds (I := J) (1:N))
  let L (w : 𝔭) : E → E := groupUnitChartField I (show 𝔤 from (show E × F from w).1)
  let R (w : 𝔭) : F → F := groupUnitChartField J (show 𝔥 from (show E × F from w).2)
  have he (w : 𝔭) : groupUnitChartField (I.prod J) w =ᶠ[𝓝 p] Prod.map (L w) (R w) := by
    filter_upwards [hn] with x hx
    exact native_product_unitChartField I J w x hx.1 hx.2
  have hsplit := vectorField_prodMap_bracket (L u) (L v) (R u) (R v) p
    (groupUnitChartField_differentiable I _) (groupUnitChartField_differentiable I _)
    (groupUnitChartField_differentiable J _) (groupUnitChartField_differentiable J _)
  rw [groupTangentBracket_chart_formula (I.prod J),hp]
  rw [groupTangentBracket_chart_formula I,groupTangentBracket_chart_formula J]
  exact ((he u).lieBracket_vectorField_eq (he v)).trans hsplit

/-- Perfectness for the original native Lie algebra of a product of
two actual smooth real groups. The coordinate proof needs no separate
LieRing instance on the raw pair of tangent spaces. -/
theorem native_product_intrinsic_perfect (hG : bracketSpan 𝔤 = ⊤) (hN : bracketSpan 𝔥 = ⊤) :
    bracketSpan 𝔭 = ⊤ := by
  let S := bracketSpan 𝔭
  let L : 𝔤 →ₗ[ℝ] 𝔭 := LinearMap.inl ℝ E F
  let R : 𝔥 →ₗ[ℝ] 𝔭 := LinearMap.inr ℝ E F
  have hL (a b : 𝔤) : (⁅L a,L b⁆ : 𝔭) = L ⁅a,b⁆ := by
    have he := native_product_tangentBracket I J (L a) (L b)
    change (show E × F from (⁅L a,L b⁆ : 𝔭)) =
      ( (show E from (⁅a,b⁆ : 𝔤)), (show F from (⁅(0:𝔥),0⁆ : 𝔥)) ) at he
    rw [zero_lie] at he
    exact he
  have hR (a b : 𝔥) : (⁅R a,R b⁆ : 𝔭) = R ⁅a,b⁆ := by
    have he := native_product_tangentBracket I J (R a) (R b)
    change (show E × F from (⁅R a,R b⁆ : 𝔭)) =
      ( (show E from (⁅(0:𝔤),0⁆ : 𝔤)), (show F from (⁅a,b⁆ : 𝔥)) ) at he
    rw [zero_lie] at he
    exact he
  have hl : (bracketSpan 𝔤).map L ≤ S := by
    rw [bracketSpan,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro z ⟨_,⟨⟨a,b⟩,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨(L a,L b),hL a b⟩
  have hr : (bracketSpan 𝔥).map R ≤ S := by
    rw [bracketSpan,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro z ⟨_,⟨⟨a,b⟩,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨(R a,R b),hR a b⟩
  apply top_unique
  intro v _
  let x : 𝔤 := (show E × F from v).1
  let y : 𝔥 := (show E × F from v).2
  have hx : L x ∈ S := hl (Submodule.mem_map.mpr ⟨x,hG ▸ Submodule.mem_top,rfl⟩)
  have hy : R y ∈ S := hr (Submodule.mem_map.mpr ⟨y,hN ▸ Submodule.mem_top,rfl⟩)
  have hv : L x + R y = v := by
    change ((show E from x),(0:F)) + ((0:E),(show F from y)) = (show E × F from v)
    exact Prod.ext (add_zero _) (zero_add _)
  exact hv ▸ S.add_mem hx hy

#print axioms native_product_tangentBracket
#print axioms native_product_intrinsic_perfect

end
end CannasHarness.Smooth.Ch26LieGroupProduct
