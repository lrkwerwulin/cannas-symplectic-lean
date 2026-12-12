import CannasHarness.Chapter27ActualCPBookMomentSimplex
/-! Independent raw scope: literal CP³, T³ and textbook normalization. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold BigOperators
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch25HW19Weights
open CannasHarness.Smooth.Ch26HW20NativeCP
open CannasHarness.Smooth.Ch27CPBookPolytope
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

theorem rawOriginalCP3MomentPolytope :
    (cpBookPhaseAction 3).IsHamiltonian (hw20OriginalFubiniStudy 3) ∧
    IsMomentMap (cpBookPhaseAction 3) (hw20OriginalFubiniStudy 3) (cpBookPhaseMoment 3) ∧
    (∀ (g : Fin 3 → Circle) (z : EuclideanSpace ℂ (Fin 4)), z ≠ 0 →
      (cpBookPhaseAction 3).action g (hw20CPProjection 3 z) =
        hw20CPProjection 3 (WithLp.toLp 2
          (Fin.cons (z 0) (fun j : Fin 3 => (g j : ℂ) * z j.succ)))) ∧
    (∀ (z : EuclideanSpace ℂ (Fin 4)), z ≠ 0 → ∀ j : Fin 3,
      cpBookMomentCoordinates 3 (hw20CPProjection 3 z) j =
        -(1/2 : ℝ) * Complex.normSq (z j.succ) / ‖z‖ ^ 2) ∧
    range (cpBookMomentCoordinates 3) =
      {x : Fin 3 → ℝ | (∀ j : Fin 3, x j ≤ 0) ∧ -(1/2 : ℝ) ≤ ∑ j : Fin 3, x j} ∧
    range (cpBookMomentCoordinates 3) = convexHull ℝ
      (insert 0 (range (fun j : Fin 3 => Pi.single j (-(1/2 : ℝ))))) :=
  ⟨(originalCP3MomentPolytope).1,(originalCP3MomentPolytope).2.1,
    cpBookPhaseAction_on_ray 3,cpBookMomentCoordinates_formula 3,
    cpBookMomentImage 3,(originalCP3MomentPolytope).2.2⟩

#print axioms rawOriginalCP3MomentPolytope
