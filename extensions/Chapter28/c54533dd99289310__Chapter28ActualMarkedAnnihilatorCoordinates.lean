import CannasHarness.Chapter29ActualBookMarkedDualCoordinates
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
namespace CannasHarness.Chapter28ActualMarkedAnnihilatorCoordinates
open CannasHarness.Chapter29ActualBookMarkedDualCoordinates

variable {I J D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- Native continuous annihilator on the SAME ambient covector type.
Its defining membership is exactly the earlier original orbit-kernel
continuous annihilator when K is that actual native kernel. -/
def actualMarkedContinuousAnnihilator (K : Submodule ℝ D) : Submodule ℝ (D→L[ℝ]ℝ) where
  carrier := {a | ∀ x : K,a x.val=0}
  zero_mem' := fun _↦rfl
  add_mem' := by
    intro a b ha hb x
    change a x.val+b x.val=0
    rw [ha x,hb x,zero_add]
  smul_mem' := by
    intro t a ha x
    change t*a x.val=0
    rw [ha x,mul_zero]

variable (R : Basis (I⊕J) ℝ D)

/-- Native span of the literal active block of the SAME real period
basis, with handles for empty blocks. -/
def actualMarkedLeftPeriodSpan : Submodule ℝ D :=
  Submodule.span ℝ (range (fun i : I↦R (Sum.inl i)))

local notation "Ψ" => actualBookMarkedDualCoordinates R

variable (K : Submodule ℝ D) (hK : K=actualMarkedLeftPeriodSpan R)

/-- The actual continuous covector inverse fills only the right
coordinates and annihilates every vector in the real active span. -/
def actualMarkedAnnihilatorWrite (a : J→ℝ) : actualMarkedContinuousAnnihilator K := by
  let ξ : D→L[ℝ]ℝ := (Ψ).symm (Sum.elim (fun _ : I↦0) a)
  refine ⟨ξ,?_⟩
  change ∀x : K,ξ x.val=0
  have h : K≤ξ.ker := by
    rw [hK,actualMarkedLeftPeriodSpan,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change (Ψ).symm (Sum.elim (fun _ : I↦0) a) (R (Sum.inl i))=0
    exact actualBookMarkedDualCoordinates_symm_basis R _ (Sum.inl i)
  exact fun x↦h x.property

/-- Exact fixed-complement angular momentum covector coordinate:
evaluate on original right-period generators, with an explicit
zero-left marked extension as inverse. No arbitrary dimension-based
equivalence, extra dual basis witness or momentum scaling. -/
def actualMarkedAnnihilatorCoordinates :
    (actualMarkedContinuousAnnihilator K)≃L[ℝ](J→ℝ) := by
  let e : (actualMarkedContinuousAnnihilator K)≃ₗ[ℝ](J→ℝ) := {
    toFun := fun a j↦a.val (R (Sum.inr j))
    invFun := actualMarkedAnnihilatorWrite R K hK
    left_inv := by
      intro a
      apply Subtype.ext
      apply (Ψ).injective
      funext i
      change (Ψ ((Ψ).symm (Sum.elim (fun _ : I↦0) (fun j↦a.val (R (Sum.inr j)))))) i=
        (Ψ a.val) i
      rw [(Ψ).apply_symm_apply]
      cases i with
      | inl i =>
        have hi : R (Sum.inl i)∈K := by
          rw [hK]
          exact Submodule.subset_span ⟨i,rfl⟩
        exact (a.property ⟨R (Sum.inl i),hi⟩).symm
      | inr j => rfl
    right_inv := by
      intro a
      funext j
      exact actualBookMarkedDualCoordinates_symm_basis R _ (Sum.inr j)
    map_add' := fun _ _↦rfl
    map_smul' := fun _ _↦rfl
  }
  exact LinearEquiv.toContinuousLinearEquiv (𝕜:=ℝ) (E:=actualMarkedContinuousAnnihilator K) (F:=J→ℝ) e

theorem actualMarkedAnnihilatorCoordinates_apply (a : actualMarkedContinuousAnnihilator K) (j : J) :
    actualMarkedAnnihilatorCoordinates R K hK a j=a.val (R (Sum.inr j)) := rfl

theorem actualMarkedAnnihilatorCoordinates_inverse_active (a : J→ℝ) (i : I) :
    ((actualMarkedAnnihilatorCoordinates R K hK).symm a).val (R (Sum.inl i))=0 :=
  actualBookMarkedDualCoordinates_symm_basis R _ (Sum.inl i)

theorem actualMarkedAnnihilatorCoordinates_inverse_free (a : J→ℝ) (j : J) :
    ((actualMarkedAnnihilatorCoordinates R K hK).symm a).val (R (Sum.inr j))=a j :=
  actualBookMarkedDualCoordinates_symm_basis R _ (Sum.inr j)

end CannasHarness.Chapter28ActualMarkedAnnihilatorCoordinates
