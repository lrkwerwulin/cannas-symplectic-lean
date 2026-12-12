import CannasHarness.Chapter27ActualLineSpaceTorusImage

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch27ActualClosureTorus
open Ch27ClosedLiftLattice Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
variable {I : Type*}

/-- The actual original one-parameter subgroup, with the literal
periodization and its exact image (without taking any closure yet). -/
def originalRealOneParameterSubgroup (w : I → ℝ) : Subgroup (I → Circle) where
  carrier := range (fun t : ℝ => actualTorusPeriodization (t • w))
  one_mem' := ⟨0,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨t,rfl⟩ ⟨s,rfl⟩
    refine ⟨t+s,?_⟩
    change actualTorusPeriodization ((t+s) • w) =
      actualTorusPeriodization (t • w)*actualTorusPeriodization (s • w)
    rw [add_smul,actualTorusPeriodization_add]
  inv_mem' := by
    rintro _ ⟨t,rfl⟩
    refine ⟨-t,?_⟩
    change actualTorusPeriodization ((-t) • w) = (actualTorusPeriodization (t • w))⁻¹
    rw [neg_smul,actualTorusPeriodization_neg]

/-- The original, literal topological closure of the genuine real-line image. -/
def originalRealOneParameterClosure (w : I → ℝ) : Subgroup (I → Circle) :=
  (originalRealOneParameterSubgroup w).topologicalClosure

@[simp] theorem actual_real_line_closure_carrier (w : I → ℝ) :
    (originalRealOneParameterClosure w : Set (I → Circle)) =
      closure (range (fun t : ℝ => actualTorusPeriodization (t • w))) := rfl

variable [Fintype I]

theorem actual_real_line_direction_in_closure_full_line_space (w : I → ℝ) :
    w∈originalClosedTorusLineSpace (originalRealOneParameterClosure w) := by
  intro t
  change actualTorusPeriodization (t • w)∈(originalRealOneParameterClosure w : Set (I → Circle))
  rw [actual_real_line_closure_carrier]
  exact subset_closure (mem_range_self t)


/-- For EVERY real direction, including irrational and zero directions,
the actual closure of the original real orbit in the standard torus
is exactly the image of a genuine smooth integer monomial homomorphism
from a standard native torus. Independent integer columns actually span
the full line space of that same closed lift, and the original direction
is in their real span. No assumed rational subgroup or dense flow. -/
theorem actual_original_real_line_closure_has_native_torus_image (w : I → ℝ) :
    ∃ (n : ℕ) (k : Fin n → I → ℤ),
      n=Module.finrank ℝ (originalClosedTorusLineSpace (originalRealOneParameterClosure w)) ∧
      LinearIndependent ℝ (fun j => realIntegerLatticePoint (k j)) ∧
      Submodule.span ℝ (range (fun j => realIntegerLatticePoint (k j))) =
        originalClosedTorusLineSpace (originalRealOneParameterClosure w) ∧
      w∈Submodule.span ℝ (range (fun j => realIntegerLatticePoint (k j))) ∧
      range (integerTorusHom (fun i j => k j i)) =
        closure (range (fun t : ℝ => actualTorusPeriodization (t • w))) := by
  let H := originalRealOneParameterClosure w
  let W := originalClosedTorusLineSpace H
  have hH : IsClosed (H : Set (I → Circle)) :=
    (originalRealOneParameterSubgroup w).isClosed_topologicalClosure
  obtain ⟨n,k,hn,hK,hSpan,hI,hC⟩ := actual_closed_torus_line_space_has_native_integer_image H hH
  have hw : w∈W := actual_real_line_direction_in_closure_full_line_space w
  have hBoth : actualTorusPeriodization '' (W : Set (I → ℝ)) =
      (H : Set (I → Circle)) := by
    apply Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩
      have hv' : actualTorusPeriodization ((1 : ℝ) • v)∈H := hv (1 : ℝ)
      change actualTorusPeriodization v∈H
      simpa only [one_smul] using hv'
    · rw [show (H : Set (I → Circle))=
        closure (range (fun t : ℝ => actualTorusPeriodization (t • w))) from rfl]
      apply closure_minimal _ hC
      rintro _ ⟨t,rfl⟩
      exact ⟨t • w,W.smul_mem t hw,rfl⟩
  exact ⟨n,k,hn,hK,hSpan,hSpan.symm ▸ hw,hI.trans hBoth⟩

#print axioms actual_real_line_direction_in_closure_full_line_space
#print axioms actual_original_real_line_closure_has_native_torus_image
end CannasHarness.Smooth.Ch27ActualClosureTorus
