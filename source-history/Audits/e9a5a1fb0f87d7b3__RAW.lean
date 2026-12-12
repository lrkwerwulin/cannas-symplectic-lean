import CannasHarness.Chapter27ActualCP1BookProductMomentSquare
/-! Independent exact source scope: the original two independent phases,
original product Fubini--Study form, genuine moment map and full square. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold BigOperators
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch25HW19
open CannasHarness.Smooth.Ch26HW20NativeCP
open CannasHarness.Smooth.Ch27CPBookPolytope
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch25HW19
open scoped CannasHarness.Smooth.Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

theorem rawOriginalCP1ProductMomentPolytope :
    cpBookProductAction.IsHamiltonian
      (actualProductSymplectic (hw20OriginalFubiniStudy 1) (hw20OriginalFubiniStudy 1)) ∧
    IsMomentMap cpBookProductAction
      (actualProductSymplectic (hw20OriginalFubiniStudy 1) (hw20OriginalFubiniStudy 1)) cpBookProductMoment ∧
    (∀ (g : Fin 2 → Circle) (z w : EuclideanSpace ℂ (Fin 2)), z ≠ 0 → w ≠ 0 →
      cpBookProductAction.action g (hw20CPProjection 1 z,hw20CPProjection 1 w) =
        (hw20CPProjection 1 (WithLp.toLp 2 ![z 0,(g 0 : ℂ) * z 1]),
         hw20CPProjection 1 (WithLp.toLp 2 ![w 0,(g 1 : ℂ) * w 1]))) ∧
    (∀ (z w : EuclideanSpace ℂ (Fin 2)), z ≠ 0 → w ≠ 0 →
      cpBookProductMomentCoordinates (hw20CPProjection 1 z,hw20CPProjection 1 w) =
        (-(1/2 : ℝ) * Complex.normSq (z 1) / ‖z‖ ^ 2,
         -(1/2 : ℝ) * Complex.normSq (w 1) / ‖w‖ ^ 2)) ∧
    range cpBookProductMomentCoordinates = Set.Icc (-(1/2 : ℝ)) 0 ×ˢ Set.Icc (-(1/2 : ℝ)) 0 ∧
    range cpBookProductMomentCoordinates = convexHull ℝ
      (({-(1/2 : ℝ),0} : Set ℝ) ×ˢ ({-(1/2 : ℝ),0} : Set ℝ)) :=
  ⟨cpBookProduct_isHamiltonian,cpBookProduct_isMomentMap,cpBookProductAction_on_rays,
    cpBookProductMomentCoordinates_on_rays,cpBookProductMomentImage_original,cpBookProductMomentImage_convexHull⟩

#print axioms rawOriginalCP1ProductMomentPolytope
