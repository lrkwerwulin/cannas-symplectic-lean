import CannasHarness.Chapter11ActualS3NativeContactPlaneFrames

/-! The actual horizontal linear equation in an original contact plane
has a unique solution. The construction uses the two true pivot basis
vectors and their nonzero signed alternating area, not an assumed
inverse or an abstract dimension-two Riesz witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8400000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Function Set
open scoped ContDiff Manifold

section Plane
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

def actualReebAlternatingFirstLinear (A : E [⋀^Fin 2]→L[ℝ] ℝ) (v : E) : E →ₗ[ℝ] ℝ :=
  A.toContinuousMultilinearMap.toMultilinearMap.toLinearMap ![v,v] (0 : Fin 2)

def actualReebAlternatingSecondLinear (A : E [⋀^Fin 2]→L[ℝ] ℝ) (v : E) : E →ₗ[ℝ] ℝ :=
  A.toContinuousMultilinearMap.toMultilinearMap.toLinearMap ![v,v] (1 : Fin 2)

theorem actual_reeb_alternating_first_linear_true_slots
    (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    actualReebAlternatingFirstLinear A v u = A ![u,v] := by
  classical
  change A (Function.update ![v,v] (0 : Fin 2) u) = _
  apply congrArg (fun w : Fin 2 → E => A w)
  funext i
  fin_cases i
  · change Function.update ![v,v] (0 : Fin 2) u 0 = u
    exact Function.update_self _ _ _
  · change Function.update ![v,v] (0 : Fin 2) u 1 = v
    rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rfl

theorem actual_reeb_alternating_second_linear_true_slots
    (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    actualReebAlternatingSecondLinear A u v = A ![u,v] := by
  classical
  change A (Function.update ![u,u] (1 : Fin 2) v) = _
  apply congrArg (fun w : Fin 2 → E => A w)
  funext i
  fin_cases i
  · change Function.update ![u,u] (1 : Fin 2) v 0 = u
    rw [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    rfl
  · change Function.update ![u,u] (1 : Fin 2) v 1 = v
    exact Function.update_self _ _ _

theorem actual_reeb_alternating_diagonal_zero (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u : E) :
    A ![u,u] = 0 :=
  A.map_eq_zero_of_eq ![u,u] (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)

theorem actual_reeb_alternating_swap_true_slots (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    A ![v,u] = -A ![u,v] := by
  let w : Fin 2 → E := ![u,v]
  have h := A.toAlternatingMap.map_swap w (show (0 : Fin 2) ≠ 1 by decide)
  have hw : w ∘ Equiv.swap (0 : Fin 2) 1 = ![v,u] := by funext i; fin_cases i <;> rfl
  rwa [hw] at h

theorem actual_reeb_nondegenerate_plane_has_nonzero_true_basis_area
    (b : Module.Basis (Fin 2) ℝ E) (A : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hRad : ∀ z : E, (∀ v : E, A ![z,v] = 0) → z = 0) :
    A ![b 0,b 1] ≠ 0 := by
  intro h
  have hl : actualReebAlternatingSecondLinear A (b 0) = 0 := by
    apply b.ext
    intro j
    change actualReebAlternatingSecondLinear A (b 0) (b j) = 0
    rw [actual_reeb_alternating_second_linear_true_slots]
    fin_cases j
    · exact actual_reeb_alternating_diagonal_zero A (b 0)
    · exact h
  apply b.ne_zero 0
  apply hRad
  intro v
  rw [← actual_reeb_alternating_second_linear_true_slots,hl]
  rfl

def actualReebHorizontalBasisSolve (b : Module.Basis (Fin 2) ℝ E)
    (A : E [⋀^Fin 2]→L[ℝ] ℝ) (l : E →L[ℝ] ℝ) : E :=
  (l (b 1) / A ![b 0,b 1]) • b 0 - (l (b 0) / A ![b 0,b 1]) • b 1

theorem actual_reeb_horizontal_basis_solve_literal_equation
    (b : Module.Basis (Fin 2) ℝ E) (A : E [⋀^Fin 2]→L[ℝ] ℝ) (l : E →L[ℝ] ℝ)
    (hA : A ![b 0,b 1] ≠ 0) (v : E) :
    A ![actualReebHorizontalBasisSolve b A l,v] = l v := by
  let Z := actualReebHorizontalBasisSolve b A l
  let k := A ![b 0,b 1]
  have hk : k ≠ 0 := hA
  have hF (j : Fin 2) : A ![Z,b j] = l (b j) := by
    rw [← actual_reeb_alternating_first_linear_true_slots]
    change actualReebAlternatingFirstLinear A (b j)
      ((l (b 1) / k) • b 0 - (l (b 0) / k) • b 1) = _
    rw [map_sub,map_smul,map_smul,actual_reeb_alternating_first_linear_true_slots,
      actual_reeb_alternating_first_linear_true_slots]
    fin_cases j
    · change l (b 1) / k * A ![b 0,b 0] - l (b 0) / k * A ![b 1,b 0] = l (b 0)
      rw [actual_reeb_alternating_diagonal_zero,actual_reeb_alternating_swap_true_slots A (b 0) (b 1)]
      change l (b 1) / k * 0 - l (b 0) / k * (-k) = l (b 0)
      calc
        _ = l (b 0) / k * k := by ring
        _ = _ := div_mul_cancel₀ _ hk
    · change l (b 1) / k * A ![b 0,b 1] - l (b 0) / k * A ![b 1,b 1] = l (b 1)
      rw [actual_reeb_alternating_diagonal_zero]
      change l (b 1) / k * k - l (b 0) / k * 0 = l (b 1)
      rw [mul_zero,sub_zero,div_mul_cancel₀ _ hk]
  have he : actualReebAlternatingSecondLinear A Z = l.toLinearMap := by
    apply b.ext
    intro j
    rw [actual_reeb_alternating_second_linear_true_slots]
    exact hF j
  have hh := congrArg (fun L : E →ₗ[ℝ] ℝ => L v) he
  rw [actual_reeb_alternating_second_linear_true_slots] at hh
  exact hh

theorem actual_reeb_horizontal_two_plane_solver_exists_unique
    (b : Module.Basis (Fin 2) ℝ E) (A : E [⋀^Fin 2]→L[ℝ] ℝ) (l : E →L[ℝ] ℝ)
    (hRad : ∀ z : E, (∀ v : E, A ![z,v] = 0) → z = 0) :
    ∃! Z : E, ∀ v : E, A ![Z,v] = l v := by
  let Z := actualReebHorizontalBasisSolve b A l
  have hA := actual_reeb_nondegenerate_plane_has_nonzero_true_basis_area b A hRad
  have hZ := actual_reeb_horizontal_basis_solve_literal_equation b A l hA
  refine ⟨Z,hZ,?_⟩
  intro W hW
  apply sub_eq_zero.mp
  apply hRad
  intro v
  rw [← actual_reeb_alternating_first_linear_true_slots,map_sub,
    actual_reeb_alternating_first_linear_true_slots,actual_reeb_alternating_first_linear_true_slots,
    hW v,hZ v,sub_self]
end Plane

theorem actual_s3_native_contact_plane_has_unique_horizontal_solution
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2) (R : ActualS3NativeTangentField)
    (hR : ActualS3NativeReebEquations α B R) (p : S3)
    (hμ : actualS3NativeWedgeOneTwo α B p ≠ 0)
    (l : actualS3NativeContactPlane α p →L[ℝ] ℝ) :
    ∃! Z : actualS3NativeContactPlane α p, ∀ v : actualS3NativeContactPlane α p,
      actualS3NativeRestrictedContactTwo α B p ![Z,v] = l v := by
  obtain ⟨s,hs,hp⟩ : ∃ s : ℝ, ∃ hs : s^2 = 1, p ∈ (actualStereo s hs).source := by
    rcases actual_native_alt_chart_pair_covers_sphere p with hN | hS
    · exact ⟨1,actualNorthSign,hN⟩
    · exact ⟨-1,actualSouthSign,hS⟩
  obtain ⟨j,hj⟩ := actual_s3_contact_pivots_cover_for_unit_field α R hR.1 s hs ((actualStereo s hs) p)
  exact actual_reeb_horizontal_two_plane_solver_exists_unique
    (actualS3NativeContactPivotBasis α s hs p hp j hj) (actualS3NativeRestrictedContactTwo α B p) l
    (actual_s3_native_contact_restriction_has_trivial_left_radical α B R p hμ (hR.1 p) (hR.2 p))

#print axioms actual_reeb_alternating_first_linear_true_slots
#print axioms actual_reeb_alternating_second_linear_true_slots
#print axioms actual_reeb_nondegenerate_plane_has_nonzero_true_basis_area
#print axioms actual_reeb_horizontal_basis_solve_literal_equation
#print axioms actual_reeb_horizontal_two_plane_solver_exists_unique
#print axioms actual_s3_native_contact_plane_has_unique_horizontal_solution
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
