import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Genuine left-invariant fields in the actual binary product of
smooth real groups. All charts and differentials are the chosen native
Mathlib product ones; no abstract algebra bracket is inserted. -/

namespace CannasHarness.Smooth.Ch26LieGroupProduct

open Set Function Filter Topology IsManifold VectorField
open scoped Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem clm_prodMap_inverse
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] X) (B : Y →L[ℝ] Y) (hA : A.IsInvertible) (hB : B.IsInvertible) :
    (A.prodMap B).inverse = A.inverse.prodMap B.inverse := by
  apply ContinuousLinearMap.inverse_eq
  · apply ContinuousLinearMap.ext
    intro x
    change (A (A.inverse x.1), B (B.inverse x.2)) = x
    exact Prod.ext (hA.self_apply_inverse _) (hB.self_apply_inverse _)
  · apply ContinuousLinearMap.ext
    intro x
    change (A.inverse (A x.1), B.inverse (B x.2)) = x
    exact Prod.ext (hA.inverse_apply_self _) (hB.inverse_apply_self _)

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [Group G] [ChartedSpace H G]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless] [LieGroup I ∞ G]

/-- The genuine associated invariant field expressed in the actual
unit chart, on its boundaryless model vector space. -/
def groupUnitChartField (v : GroupLieAlgebra I G) : E → E :=
  mpullback 𝓘(ℝ,E) I (extChartAt I (1:G)).symm (mulInvariantVectorField v)

variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] [TopologicalSpace N] [Group N] [ChartedSpace K N]
  (J : ModelWithCorners ℝ F K) [J.Boundaryless] [LieGroup J ∞ N]

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔥" => GroupLieAlgebra J N
local notation "𝔭" => GroupLieAlgebra (I.prod J) (G × N)

omit [I.Boundaryless] [J.Boundaryless] in
/-- Left multiplication on the actual product is the product of left
multiplications, so its genuine derivative splits. -/
theorem native_product_invariantField (v : 𝔭) (p : G × N) :
    (show E × F from mulInvariantVectorField v p) =
      ( (show E from mulInvariantVectorField (I := I) (show 𝔤 from (show E × F from v).1) p.1),
        (show F from mulInvariantVectorField (I := J) (show 𝔥 from (show E × F from v).2) p.2) ) := by
  have hl : MDifferentiableAt I I (p.1 * ·) (1:G) :=
    (contMDiff_mul_left (I := I) (n := ∞) (a := p.1)).contMDiffAt.mdifferentiableAt (by simp)
  have hr : MDifferentiableAt J J (p.2 * ·) (1:N) :=
    (contMDiff_mul_left (I := J) (n := ∞) (a := p.2)).contMDiffAt.mdifferentiableAt (by simp)
  have hd : mfderiv (I.prod J) (I.prod J) (p * ·) (1:G × N) =
      (mfderiv I I (p.1 * ·) (1:G)).prodMap (mfderiv J J (p.2 * ·) (1:N)) :=
    mfderiv_prodMap hl hr
  change (mfderiv (I.prod J) (I.prod J) (p * ·) (1:G × N)) v = _
  rw [hd]
  rfl

/-- Pull back the actual product invariant field to the unit product
chart. On its genuine open target it splits into the two true fields. -/
theorem native_product_unitChartField (v : 𝔭) (x : E × F)
    (hx : x.1 ∈ (extChartAt I (1:G)).target) (hy : x.2 ∈ (extChartAt J (1:N)).target) :
    groupUnitChartField (I.prod J) v x =
      Prod.map (groupUnitChartField I (show 𝔤 from (show E × F from v).1))
        (groupUnitChartField J (show 𝔥 from (show E × F from v).2)) x := by
  let e := extChartAt I (1:G)
  let f := extChartAt J (1:N)
  let q := extChartAt (I.prod J) (1:G × N)
  have hq : (q.symm : E × F → G × N) = Prod.map e.symm f.symm := by
    change ((extChartAt (I.prod J) (1:G × N)).symm : E × F → G × N) = _
    rw [extChartAt_prod]
    rfl
  have hD₁ := mdifferentiableWithinAt_extChartAt_symm hx
  have hD₂ := mdifferentiableWithinAt_extChartAt_symm hy
  rw [ModelWithCorners.range_eq_univ,mdifferentiableWithinAt_univ] at hD₁ hD₂
  have hi₁ := isInvertible_mfderivWithin_extChartAt_symm hx
  have hi₂ := isInvertible_mfderivWithin_extChartAt_symm hy
  rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ] at hi₁ hi₂
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) I e.symm x.1
  let B : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) J f.symm x.2
  have hp : mfderiv 𝓘(ℝ,E × F) (I.prod J) (q.symm : E × F → G × N) x = A.prodMap B := by
    rw [hq,modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    exact mfderiv_prodMap hD₁ hD₂
  have hI : (mfderiv 𝓘(ℝ,E × F) (I.prod J) (q.symm : E × F → G × N) x).inverse =
      A.inverse.prodMap B.inverse := hp ▸ clm_prodMap_inverse A B hi₁ hi₂
  simp only [groupUnitChartField,mpullback_apply]
  change (mfderiv 𝓘(ℝ,E × F) (I.prod J) (q.symm : E × F → G × N) x).inverse
    (mulInvariantVectorField v (q.symm x)) = _
  rw [hI]
  have hv : q.symm x = Prod.map e.symm f.symm x := congrFun hq x
  calc
    _ = (A.inverse.prodMap B.inverse)
        ( (show E from mulInvariantVectorField (I := I) (show 𝔤 from (show E × F from v).1)
            (q.symm x).1),
          (show F from mulInvariantVectorField (I := J) (show 𝔥 from (show E × F from v).2)
            (q.symm x).2) ) :=
      congrArg (fun z : E × F => (A.inverse.prodMap B.inverse) z)
        (native_product_invariantField I J v (q.symm x))
    _ = _ := by
      rw [hv]
      rfl

#print axioms native_product_invariantField
#print axioms native_product_unitChartField

end
end CannasHarness.Smooth.Ch26LieGroupProduct
