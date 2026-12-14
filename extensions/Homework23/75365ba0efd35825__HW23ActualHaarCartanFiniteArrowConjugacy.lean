import CannasHarness.HW23ActualHaarMonomialArrowIntertwining

/-! Conjugacy of the original Cartan cochain arrow and the existing
actual finite-support quotient arrow, by the original total-degree span.
No polynomial evaluation, deformation retract, or cohomology is used. -/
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
local notation "Forms" => invariantForms IM M
local notation "Cartan" => equivariant IM M
local notation "Pure" => formDegree IM M Forms

theorem hw23ActualHaarTotalArrow_conjugacy
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    let h := hw23StockCircle_time_smooth act
    (hw23ActualHaarTotalToFiniteColumns act G free (n+1)).toLinearMap.comp
        (hw23ActualOriginalCartanArrow h n) =
      (hw23ActualFinitePairArrow act G free n).comp
        (hw23ActualHaarTotalToFiniteColumns act G free n).toLinearMap := by
  dsimp only
  let h := hw23StockCircle_time_smooth act
  let F (k : ℕ) : totalDegree IM M k →ₗ[ℝ] hw23ActualQuotientSplitGrade act free ((k+1:ℕ):ℤ) :=
    (hw23ActualHaarTotalToFiniteColumns act G free (k+1)).toLinearMap.comp
      (hw23ActualOriginalCartanArrow h k)
  let L (k : ℕ) : totalDegree IM M k →ₗ[ℝ] hw23ActualQuotientSplitGrade act free ((k+1:ℕ):ℤ) :=
    (hw23ActualFinitePairArrow act G free k).comp
      (hw23ActualHaarTotalToFiniteColumns act G free k).toLinearMap
  have mono (i j : ℕ) (a : Pure i) (c : ℂ)
      (hdeg : a.val ⊗ₜ[ℝ] monomial j c ∈ totalDegree IM M (i+2*j)) :
      F (i+2*j) ⟨a.val ⊗ₜ[ℝ] monomial j c,hdeg⟩ =
        L (i+2*j) ⟨a.val ⊗ₜ[ℝ] monomial j c,hdeg⟩ := by
    cases i with
    | zero =>
      let x : hw23ActualHaarCoordBlock act G free (0+2*j) j :=
        ⟨a.val ⊗ₜ[ℝ] monomial j c,hw23ActualHaarCoordBlock_contains_monomial act G free rfl a c⟩
      let b := hw23ActualHaarBlockComplexifiedZero act G free j x
      let w := hw23ActualHaarHorizontalCochain act G free 0 j b
      have eq : (⟨a.val ⊗ₜ[ℝ] monomial j c,hdeg⟩ : totalDegree IM M (0+2*j)) = w := by
        apply Subtype.ext
        exact hw23ActualHaarBlockComplexifiedZero_reconstruct act G free j x
      exact (congrArg (F (0+2*j)) eq).trans
        ((hw23ActualHaarHorizontalArrow_commutes act G free 0 j b).trans
          (congrArg (L (0+2*j)) eq.symm))
    | succ i =>
      let x : hw23ActualHaarCoordBlock act G free (i+1+2*j) j :=
        ⟨a.val ⊗ₜ[ℝ] monomial j c,hw23ActualHaarCoordBlock_contains_monomial act G free rfl a c⟩
      let b := hw23ActualHaarBlockComplexifiedPositive act G free i j x
      let v := hw23ActualHaarHorizontalCochain act G free (i+1) j b.1
      let w := hw23ActualHaarVerticalCochain act G free i j b.2
      have eq : (⟨a.val ⊗ₜ[ℝ] monomial j c,hdeg⟩ : totalDegree IM M (i+1+2*j)) = v+w := by
        apply Subtype.ext
        have hr := hw23ActualHaarBlockComplexifiedPositive_reconstruct act G free i j x
        dsimp only at hr
        change x.val = hw23ActualHaarComplexHorizontal act free j b.1 +
          hw23ActualHaarComplexVertical act G free j b.2
        exact hr.trans (add_add_add_comm _ _ _ _)
      let f := F (i+1+2*j)
      let l := L (i+1+2*j)
      have ev : f v=l v := hw23ActualHaarHorizontalArrow_commutes act G free (i+1) j b.1
      have ew : f w=l w := hw23ActualHaarVerticalArrow_commutes act G free i j b.2
      exact (congrArg f eq).trans ((f.map_add v w).trans
        ((congrArg₂ (fun s t => s+t) ev ew).trans
          ((l.map_add v w).symm.trans (congrArg l eq.symm))))
  apply LinearMap.ext
  intro t
  have ht : t.val ∈ pure Pure n := t.property
  unfold pure at ht
  change F n t = L n t
  change F n ⟨t.val,ht⟩ = L n ⟨t.val,ht⟩
  refine Submodule.span_induction (p:=fun x h => F n ⟨x,h⟩=L n ⟨x,h⟩)
    ?_ ?_ ?_ ?_ ht
  · rintro x ⟨i,j,a,c,hdeg,ha,rfl⟩
    subst n
    exact mono i j ⟨a,ha⟩ c _
  · exact (F n).map_zero.trans (L n).map_zero.symm
  · intro x y hx hy ex ey
    let a : totalDegree IM M n := ⟨x,hx⟩
    let b : totalDegree IM M n := ⟨y,hy⟩
    change F n (a+b)=L n (a+b)
    exact ((F n).map_add a b).trans
      ((congrArg₂ (fun u v => u+v) ex ey).trans ((L n).map_add a b).symm)
  · intro r x hx ex
    let a : totalDegree IM M n := ⟨x,hx⟩
    change F n (r • a)=L n (r • a)
    exact ((F n).map_smul r a).trans
      ((congrArg (fun u => r • u) ex).trans ((L n).map_smul r a).symm)

theorem hw23ActualHaarTotalArrow_forward
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (t : totalDegree IM M n) :
    let h := hw23StockCircle_time_smooth act
    hw23ActualHaarTotalToFiniteColumns act G free (n+1) (hw23ActualOriginalCartanArrow h n t) =
      hw23ActualFinitePairArrow act G free n (hw23ActualHaarTotalToFiniteColumns act G free n t) :=
  LinearMap.congr_fun (hw23ActualHaarTotalArrow_conjugacy act G free n) t

theorem hw23ActualHaarTotalArrow_inverse
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (t : hw23ActualQuotientSplitGrade act free n) :
    let h := hw23StockCircle_time_smooth act
    (hw23ActualHaarTotalToFiniteColumns act G free (n+1)).symm
      (hw23ActualFinitePairArrow act G free n t) =
      hw23ActualOriginalCartanArrow h n ((hw23ActualHaarTotalToFiniteColumns act G free n).symm t) := by
  dsimp only
  let en := hw23ActualHaarTotalToFiniteColumns act G free n
  let em := hw23ActualHaarTotalToFiniteColumns act G free (n+1)
  have h := hw23ActualHaarTotalArrow_forward act G free n (en.symm t)
  change em _ = hw23ActualFinitePairArrow act G free n (en (en.symm t)) at h
  rw [en.apply_symm_apply] at h
  rw [←h,em.symm_apply_apply]

#print axioms hw23ActualHaarTotalArrow_conjugacy
#print axioms hw23ActualHaarTotalArrow_forward
#print axioms hw23ActualHaarTotalArrow_inverse
end CannasHarness.HW23
