import CannasHarness.Chapter27ActualFullLineSpaceIntegerSpanning
import CannasHarness.Chapter27ActualCirclePeriodizationSubgroup
import CannasHarness.Chapter27ActualIntegerTorusHom
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch27ActualClosureTorus
open Ch27ClosedLiftLattice Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
variable {I : Type*} [Fintype I]

/-- Real full-line space in the ORIGINAL period-one lift of this subgroup. -/
def originalClosedTorusLineSpace (H : Subgroup (I → Circle)) : Submodule ℝ (I → ℝ) :=
  fullRealLineSpace (actualTorusClosedLift H)

theorem actual_period_one_sum {J : Type*} (S : Finset J) (t : J → ℝ) :
    periodOneCircle (∑ j∈S, t j) = ∏ j∈S, periodOneCircle (t j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [periodOneCircle]
  | insert j S hj ih =>
    have h (x y : ℝ) : periodOneCircle (x+y)=periodOneCircle x*periodOneCircle y := by
      simp [periodOneCircle,mul_add]
    rw [Finset.sum_insert hj,Finset.prod_insert hj,h,ih]

/-- Pointwise exact commutation of the true integer monomial
homomorphism with periodization of real linear combinations. -/
theorem actual_integer_torus_commutes_real_periodization {J : Type*} [Fintype J]
    (k : J → I → ℤ) (t : J → ℝ) :
    integerTorusHom (fun i j => k j i) (actualTorusPeriodization t) =
      actualTorusPeriodization (∑ j, t j • realIntegerLatticePoint (k j)) := by
  funext i
  change (∏ j, periodOneCircle (t j)^(k j i)) =
    periodOneCircle ((∑ j, t j • realIntegerLatticePoint (k j)) i)
  rw [Finset.sum_apply,actual_period_one_sum]
  apply Finset.prod_congr rfl
  intro j _hj
  change Circle.exp (2*Real.pi*t j)^(k j i) =
    Circle.exp (2*Real.pi*(t j*(k j i : ℝ)))
  rw [← Circle.exp_intCast_mul]
  congr 1
  ring


/-- The actual periodization image of the true full-line space is
EXACTLY the image of an actual finite-dimensional native integer
monomial hom, with independent real columns chosen inside the lift.
Its image is truly compact and closed. No injectivity/saturation
of the torus homomorphism is needed or asserted. -/
theorem actual_closed_torus_line_space_has_native_integer_image
    (H : Subgroup (I → Circle)) (hH : IsClosed (H : Set (I → Circle))) :
    ∃ (n : ℕ) (k : Fin n → I → ℤ), n=Module.finrank ℝ (originalClosedTorusLineSpace H) ∧
      LinearIndependent ℝ (fun j => realIntegerLatticePoint (k j)) ∧
      Submodule.span ℝ (range (fun j => realIntegerLatticePoint (k j)))=
        originalClosedTorusLineSpace H ∧
      range (integerTorusHom (fun i j => k j i)) =
        actualTorusPeriodization '' (originalClosedTorusLineSpace H : Set (I → ℝ)) ∧
      IsClosed (actualTorusPeriodization '' (originalClosedTorusLineSpace H : Set (I → ℝ))) := by
  let Γ := actualTorusClosedLift H
  have hΓ : IsClosed (Γ : Set (I → ℝ)) := actual_torus_lift_closed H hH
  have hz (z : I → ℤ) : realIntegerLatticePoint z∈Γ := by
    change actualTorusPeriodization (realIntegerLatticePoint z)∈H
    rw [actualTorusPeriodization_integer]
    exact H.one_mem
  obtain ⟨n,k,hn,hkW,hkI,hSpan⟩ := actual_closed_lift_has_integer_basis_family Γ hΓ hz
  let W := originalClosedTorusLineSpace H
  have hSpan' : Submodule.span ℝ (range (fun j => realIntegerLatticePoint (k j)))=W := hSpan
  let A : I → Fin n → ℤ := fun i j => k j i
  let F := integerTorusHom A
  have hRan : range F=actualTorusPeriodization '' (W : Set (I → ℝ)) := by
    ext z
    constructor
    · rintro ⟨q,rfl⟩
      have hq (j : Fin n) : ∃ s, periodOneCircle s=q j := periodOneCircle_surjective_open.1 _
      choose t ht using hq
      have hEq : actualTorusPeriodization t=q := funext ht
      refine ⟨∑ j, t j • realIntegerLatticePoint (k j), W.sum_mem (fun j _ => W.smul_mem _ (hkW j)),?_⟩
      rw [← actual_integer_torus_commutes_real_periodization,hEq]
    · rintro ⟨v,hv,rfl⟩
      have hvSpan : v∈Submodule.span ℝ (range (fun j => realIntegerLatticePoint (k j))) :=
        hSpan'.symm ▸ hv
      obtain ⟨t,ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hvSpan
      refine ⟨actualTorusPeriodization t,?_⟩
      change integerTorusHom (fun i j => k j i) (actualTorusPeriodization t) =
        actualTorusPeriodization v
      rw [actual_integer_torus_commutes_real_periodization,ht]
  letI := standardCircleProductChartedSpace (Fin n)
  letI := standardCircleProductChartedSpace I
  have hC : IsClosed (range F) := (isCompact_range (integerTorusHom_smooth A).continuous).isClosed
  exact ⟨n,k,hn,hkI,hSpan',hRan,hRan ▸ hC⟩

#print axioms actual_integer_torus_commutes_real_periodization
#print axioms actual_closed_torus_line_space_has_native_integer_image
end CannasHarness.Smooth.Ch27ActualClosureTorus
