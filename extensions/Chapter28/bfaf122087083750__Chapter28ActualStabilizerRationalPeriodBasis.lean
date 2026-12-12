import CannasHarness.Chapter28StockConnectedStabilizerExponential
import CannasHarness.Chapter28ActualStockProperPeriodComplement
import CannasHarness.Chapter27ActualFullLineSpaceIntegerSpanning

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function LinearMap Module
namespace CannasHarness.Chapter28ActualStabilizerRationalPeriodBasis
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27ActualClosureTorus
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28ActualStockProperPeriodComplement
variable {n : ℕ} {I : Type}

/-- The exact prescribed integral basis spans the real full-line space
of the original closed subgroup. This discharges the rationality
hypothesis of the independent pure lattice complement lemma. -/
theorem actualClosedStabilizer_prescribed_period_basis_spans
    (H : Subgroup (Fin n→Circle)) (hH : IsClosed (H : Set (Fin n→Circle)))
    (b : Basis I ℤ (stockProperPeriodSubmodule (fullRealLineSpace (actualTorusClosedLift H)))) :
    fullRealLineSpace (actualTorusClosedLift H) =
      Submodule.span ℝ (range (fun i : I => stockIntegralPeriodCast (b i : Fin n→ℤ))) := by
  let A := actualTorusClosedLift H
  let P := fullRealLineSpace A
  let N := stockProperPeriodSubmodule P
  let W := Submodule.span ℝ (range (fun i : I => stockIntegralPeriodCast (b i : Fin n→ℤ)))
  have hN : ∀ k : Fin n→ℤ,realIntegerLatticePoint k∈A := by
    intro k
    change actualTorusPeriodization (realIntegerLatticePoint k)∈H
    rw [actualTorusPeriodization_integer]
    exact H.one_mem
  have hSpan := actual_closed_lift_full_line_space_spanned_by_integer_vectors A
    (actual_torus_lift_closed H hH) hN
  have hNW : ∀ a : N,stockIntegralPeriodCast (a:Fin n→ℤ)∈W := by
    let F := stockIntegralPeriodCast.comp N.subtype
    let V := (W.restrictScalars ℤ).comap F
    have hV : Submodule.span ℤ (range b) ≤ V := Submodule.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      change stockIntegralPeriodCast (b i : Fin n→ℤ)∈W
      exact Submodule.subset_span ⟨i,rfl⟩)
    rw [b.span_eq] at hV
    intro a
    exact hV (show a∈(⊤:Submodule ℤ N) from Submodule.mem_top)
  change P=W
  refine le_antisymm ?_ ?_
  · change fullRealLineSpace A ≤ W
    rw [←hSpan]
    exact Submodule.span_le.mpr (by
      rintro _ ⟨k,hk,rfl⟩
      exact hNW ⟨k,hk⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (stockProperPeriodSubmodule_mem P (b i)).mp (b i).property

/-- All actual closed stabilizers, not just vertex stabilizers, have a
complement in the same ambient pair of marked integer/real spaces. -/
theorem actualClosedStabilizer_prescribed_period_basis_complement
    (H : Subgroup (Fin n→Circle)) (hH : IsClosed (H : Set (Fin n→Circle)))
    (b : Basis I ℤ (stockProperPeriodSubmodule (fullRealLineSpace (actualTorusClosedLift H)))) :
    ∃ (J : Type) (B : Basis (I⊕J) ℤ (Fin n→ℤ)),
      (∀i : I,B (Sum.inl i)=(b i:Fin n→ℤ)) ∧
      IsCompl (fullRealLineSpace (actualTorusClosedLift H)) (stockRightColumnSpan B) :=
  stockProperPeriod_exists_real_complement _ b (actualClosedStabilizer_prescribed_period_basis_spans H hH b)

end CannasHarness.Chapter28ActualStabilizerRationalPeriodBasis
