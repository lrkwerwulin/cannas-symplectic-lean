import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Isomorphisms

/-! The literal complex de Rham quotient, after restricting scalars,
is identified with two actual real de Rham quotients in positive degree. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
open Set
namespace CannasHarness.Smooth.Ch17CoefficientComparison

def quotientOfCoefficientPair
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℝ W]
    (P : Submodule ℂ V) (Q : Submodule ℝ W) (e : V ≃ₗ[ℝ] (W × W))
    (hPQ : ∀ x, x ∈ P ↔ (e x).1 ∈ Q ∧ (e x).2 ∈ Q) :
    (V ⧸ P) ≃ₗ[ℝ] ((W ⧸ Q) × (W ⧸ Q)) := by
  let g : (W × W) →ₗ[ℝ] ((W ⧸ Q) × (W ⧸ Q)) :=
    (Q.mkQ.comp (LinearMap.fst ℝ W W)).prod (Q.mkQ.comp (LinearMap.snd ℝ W W))
  let f := g.comp e.toLinearMap
  have hsurj : Function.Surjective f := by
    rintro ⟨u,v⟩
    obtain ⟨a,ha⟩ := Q.mkQ_surjective u
    obtain ⟨b,hb⟩ := Q.mkQ_surjective v
    obtain ⟨c,hc⟩ := e.surjective (a,b)
    refine ⟨c,?_⟩
    change g (e c) = _
    rw [hc]
    exact Prod.ext ha hb
  have hker : P.restrictScalars ℝ = LinearMap.ker f := by
    ext a
    change a ∈ P ↔ (Q.mkQ (e a).1,Q.mkQ (e a).2) = 0
    rw [hPQ a]
    constructor
    · rintro ⟨hR,hI⟩
      exact Prod.ext ((Submodule.Quotient.mk_eq_zero Q).mpr hR)
        ((Submodule.Quotient.mk_eq_zero Q).mpr hI)
    · intro h
      exact ⟨(Submodule.Quotient.mk_eq_zero Q).mp (congrArg Prod.fst h),
        (Submodule.Quotient.mk_eq_zero Q).mp (congrArg Prod.snd h)⟩
  exact (Submodule.Quotient.restrictScalarsEquiv ℝ P).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsurj))

end CannasHarness.Smooth.Ch17CoefficientComparison
