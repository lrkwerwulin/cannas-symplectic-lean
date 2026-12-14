import CannasHarness.HW23ActualHaarHorizontalVerticalColumns
import CannasHarness.HW23ActualHaarFiniteArrowSingleton

/-! The two previously existing actual arrows agree on true horizontal
and vertical polynomial generators, including the shifted -X term. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Cartan" => equivariant IM M
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "QB" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "Coeff" => ((Q → EA (Module.Dual ℝ QB)) × (Q → EA (Module.Dual ℝ QB)))
local notation "Cols" => ((ℕ →₀ Coeff) × (ℕ →₀ Coeff))

omit [ContinuousConstSMul Circle M] [T2Space M] in
/-- Restrict the exact original Cartan differential, not a replacement. -/
def hw23ActualOriginalCartanArrow
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (n : ℕ) :
    totalDegree IM M n →ₗ[ℝ] totalDegree IM M (n+1) :=
  LinearMap.codRestrict _ ((actualCartanDifferential M h).domRestrict _)
    (fun t => actualCartanDifferential_degree M h t.property)

omit [ContinuousConstSMul Circle M] [T2Space M] in
theorem hw23ActualOriginalCartanArrow_value
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (n : ℕ) (t : totalDegree IM M n) :
    (hw23ActualOriginalCartanArrow h n t).val = actualCartanDifferential M h t.val := rfl

private theorem columns_regrade_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n m : ℕ} (e : n=m) (t : totalDegree IM M n) :
    (hw23ActualHaarTotalToFiniteColumns act G free m
      (LinearEquiv.ofEq _ _ (congrArg (totalDegree IM M) e) t)).val =
        (hw23ActualHaarTotalToFiniteColumns act G free n t).val := by
  subst m
  rfl

theorem hw23ActualHaarHorizontalArrow_commutes
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i j : ℕ) (a : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    let n := i+2*j
    let h := hw23StockCircle_time_smooth act
    let t := hw23ActualHaarHorizontalCochain act G free i j a
    hw23ActualHaarTotalToFiniteColumns act G free (n+1) (hw23ActualOriginalCartanArrow h n t) =
      hw23ActualFinitePairArrow act G free n (hw23ActualHaarTotalToFiniteColumns act G free n t) := by
  dsimp only
  let n := i+2*j
  let h := hw23StockCircle_time_smooth act
  let t := hw23ActualHaarHorizontalCochain act G free i j a
  let a' : hw23ActualBaseHomogeneous act free (i+1) × hw23ActualBaseHomogeneous act free (i+1) :=
    (hw23ActualBasePure_d act free a.1,hw23ActualBasePure_d act free a.2)
  let y := hw23ActualHaarHorizontalCochain act G free (i+1) j a'
  have hdg : i+1+2*j=n+1 := by dsimp [n]; omega
  let y' : totalDegree IM M (n+1) := LinearEquiv.ofEq _ _ (congrArg (totalDegree IM M) hdg) y
  have e : hw23ActualOriginalCartanArrow h n t = y' := by
    apply Subtype.ext
    change actualCartanDifferential M h (hw23ActualHaarComplexHorizontal act free j a) =
      hw23ActualHaarComplexHorizontal act free j a'
    unfold hw23ActualHaarComplexHorizontal
    rw [map_add,hw23ActualHaarCartanD_horizontalCoordinate,hw23ActualHaarCartanD_horizontalCoordinate]
  apply Subtype.ext
  change (hw23ActualHaarTotalToFiniteColumns act G free (n+1)
    (hw23ActualOriginalCartanArrow h n t)).val =
      (hw23ActualFinitePairArrow act G free n (hw23ActualHaarTotalToFiniteColumns act G free n t)).val
  rw [e]
  have hy := (columns_regrade_value act G free hdg y).trans
    (hw23ActualHaarHorizontalCochain_columns act G free (i+1) j a')
  rw [show (hw23ActualHaarTotalToFiniteColumns act G free (n+1) y').val = _ from hy]
  exact (hw23ActualFiniteArrow_horizontal_single act G free n i j
    (by dsimp [n]; omega) a _ (hw23ActualHaarHorizontalCochain_columns act G free i j a)).symm

theorem hw23ActualHaarVerticalArrow_commutes
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i j : ℕ) (b : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    let n := i+1+2*j
    let h := hw23StockCircle_time_smooth act
    let t := hw23ActualHaarVerticalCochain act G free i j b
    hw23ActualHaarTotalToFiniteColumns act G free (n+1) (hw23ActualOriginalCartanArrow h n t) =
      hw23ActualFinitePairArrow act G free n (hw23ActualHaarTotalToFiniteColumns act G free n t) := by
  dsimp only
  let n := i+1+2*j
  let h := hw23StockCircle_time_smooth act
  let t := hw23ActualHaarVerticalCochain act G free i j b
  let β := hw23ActualHaarBaseCurvature act G free
  let db : hw23ActualBaseHomogeneous act free (i+1) × hw23ActualBaseHomogeneous act free (i+1) :=
    (hw23ActualBasePure_d act free b.1,hw23ActualBasePure_d act free b.2)
  let kb : hw23ActualBaseHomogeneous act free (2+i) × hw23ActualBaseHomogeneous act free (2+i) :=
    (hw23ActualBasePure_wedge act free β b.1,hw23ActualBasePure_wedge act free β b.2)
  let u := hw23ActualHaarHorizontalCochain act G free (2+i) j kb
  let v := hw23ActualHaarVerticalCochain act G free (i+1) j db
  let w := hw23ActualHaarHorizontalCochain act G free i (j+1) b
  have hu : (2+i)+2*j=n+1 := by dsimp [n]; omega
  have hv : (i+1)+1+2*j=n+1 := by dsimp [n]; omega
  have hw : i+2*(j+1)=n+1 := by dsimp [n]; omega
  let u' : totalDegree IM M (n+1) := LinearEquiv.ofEq _ _ (congrArg (totalDegree IM M) hu) u
  let v' : totalDegree IM M (n+1) := LinearEquiv.ofEq _ _ (congrArg (totalDegree IM M) hv) v
  let w' : totalDegree IM M (n+1) := LinearEquiv.ofEq _ _ (congrArg (totalDegree IM M) hw) w
  have e : hw23ActualOriginalCartanArrow h n t = u' + (-1:ℝ) • v' + (-1:ℝ) • w' := by
    apply Subtype.ext
    change actualCartanDifferential M h (hw23ActualHaarComplexVertical act G free j b) =
      hw23ActualHaarComplexHorizontal act free j kb + (-1:ℝ) • hw23ActualHaarComplexVertical act G free j db +
        (-1:ℝ) • hw23ActualHaarComplexHorizontal act free (j+1) b
    have hvn := neg_one_smul ℝ (hw23ActualHaarComplexVertical act G free j db)
    have hwn := neg_one_smul ℝ (hw23ActualHaarComplexHorizontal act free (j+1) b)
    rw [hvn,hwn]
    unfold hw23ActualHaarComplexHorizontal hw23ActualHaarComplexVertical
    rw [map_add,hw23ActualHaarCartanD_verticalCoordinate,hw23ActualHaarCartanD_verticalCoordinate]
    dsimp only [kb,db,β]
    abel
  let F := hw23ActualHaarTotalToFiniteColumns act G free (n+1)
  have eu := (columns_regrade_value act G free hu u).trans
    (hw23ActualHaarHorizontalCochain_columns act G free (2+i) j kb)
  have ev := (columns_regrade_value act G free hv v).trans
    (hw23ActualHaarVerticalCochain_columns act G free (i+1) j db)
  have ew := (columns_regrade_value act G free hw w).trans
    (hw23ActualHaarHorizontalCochain_columns act G free i (j+1) b)
  have eQ := hw23ActualFiniteArrow_vertical_single act G free (n:ℤ) i j
    (by dsimp [n]; omega) b _ (hw23ActualHaarVerticalCochain_columns act G free i j b)
  let s := (-1:ℝ) • v'
  let r := (-1:ℝ) • w'
  have eAdd0 : F (u'+s+r) = F u' + (-1:ℝ) • F v' + (-1:ℝ) • F w' :=
    (F.map_add (u'+s) r).trans
      (congrArg₂ (fun x y => x+y)
        ((F.map_add u' s).trans
          (congrArg (fun x => F u'+x) (F.map_smul (-1:ℝ) v')))
        (F.map_smul (-1:ℝ) w'))
  let U : Cols := (Finsupp.single j (kb.1.val,kb.2.val),0)
  let V : Cols := (0,Finsupp.single j (db.1.val,db.2.val))
  let W : Cols := (Finsupp.single (j+1) (b.1.val,b.2.val),0)
  have eU : (F u').val=U := eu
  have eV : (F v').val=V := ev
  have eW : (F w').val=W := ew
  have ea : (F (u'+s+r)).val = U+(-1:ℝ) • V+(-1:ℝ) • W := by
    refine (congrArg Subtype.val eAdd0).trans ?_
    exact congrArg₂ (fun (x z : Cols) => x+(-1:ℝ) • z)
      (congrArg₂ (fun (x y : Cols) => x+(-1:ℝ) • y) eU eV) eW
  have eFin : U+(-1:ℝ) • V+(-1:ℝ) • W = (U.1-W.1,-V.2) := by
    apply Prod.ext
    · change U.1 + (-1:ℝ) • (0 : ℕ →₀ Coeff) + (-1:ℝ) • W.1 = U.1-W.1
      have hn : (-1:ℝ) • W.1 = -W.1 := neg_one_smul ℝ W.1
      rw [smul_zero,add_zero,hn,sub_eq_add_neg]
    · change (0 : ℕ →₀ Coeff) + (-1:ℝ) • V.2 + (-1:ℝ) • 0 = -V.2
      have hn : (-1:ℝ) • V.2 = -V.2 := neg_one_smul ℝ V.2
      rw [zero_add,smul_zero,add_zero,hn]
  apply Subtype.ext
  exact (congrArg (fun a => (F a).val) e).trans (ea.trans (eFin.trans eQ.symm))

#print axioms hw23ActualOriginalCartanArrow_value
#print axioms hw23ActualHaarHorizontalArrow_commutes
#print axioms hw23ActualHaarVerticalArrow_commutes
end CannasHarness.HW23
