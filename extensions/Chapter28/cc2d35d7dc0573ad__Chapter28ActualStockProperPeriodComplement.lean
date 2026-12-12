import CannasHarness.Chapter28ActualStockIntegerBasisRealification

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function LinearMap Module
namespace CannasHarness.Chapter28ActualStockProperPeriodComplement
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28ActualStockIntegerBasisRealification

variable {n : ℕ} {I : Type}

/-- The actual real column subspace of the prescribed left block. -/
def stockLeftColumnSpan {J : Type} (B : Basis (I⊕J) ℤ (Fin n→ℤ)) :
    Submodule ℝ (Fin n→ℝ) :=
  Submodule.span ℝ (range (fun i : I => stockIntegralPeriodCast (B (Sum.inl i))))

/-- The complementary column subspace, inside the same ambient Lie space. -/
def stockRightColumnSpan {J : Type} (B : Basis (I⊕J) ℤ (Fin n→ℤ)) :
    Submodule ℝ (Fin n→ℝ) :=
  Submodule.span ℝ (range (fun j : J => stockIntegralPeriodCast (B (Sum.inr j))))

theorem stockColumnSpans_isCompl {J : Type} (B : Basis (I⊕J) ℤ (Fin n→ℤ)) :
    IsCompl (stockLeftColumnSpan B) (stockRightColumnSpan B) := by
  classical
  letI : Finite (I⊕J) := Module.Finite.finite_basis B
  letI : Fintype (I⊕J) := Fintype.ofFinite _
  let BR := actualStockBasisRealification B
  have h := BR.linearIndependent.isCompl_span_image BR.span_eq
      (Set.isCompl_range_inl_range_inr (α:=I) (β:=J))
  have hleft : (BR : (I⊕J)→(Fin n→ℝ)) '' range Sum.inl =
      range (fun i : I => BR (Sum.inl i)) := by
    ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨Sum.inl i,⟨i,rfl⟩,rfl⟩
  have hright : (BR : (I⊕J)→(Fin n→ℝ)) '' range Sum.inr =
      range (fun j : J => BR (Sum.inr j)) := by
    ext x
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨Sum.inr j,⟨j,rfl⟩,rfl⟩
  rw [hleft,hright] at h
  simpa only [stockLeftColumnSpan,stockRightColumnSpan,BR,
    actualStockBasisRealification_apply] using h

theorem stockLeftColumnSpan_of_prescribed_basis (P : Submodule ℝ (Fin n→ℝ))
    (b : Basis I ℤ (stockProperPeriodSubmodule P))
    {J : Type} (B : Basis (I⊕J) ℤ (Fin n→ℤ)) (hB : ∀i : I,B (Sum.inl i)=(b i : Fin n→ℤ)) :
    stockLeftColumnSpan B=Submodule.span ℝ (range (fun i : I => stockIntegralPeriodCast (b i))) := by
  simp only [stockLeftColumnSpan,hB]

/-- Prescribed proper-period basis extension with a genuine complement in
the original real ambient space. The real spanning condition is explicit;
it generally cannot be omitted for an arbitrary irrational subspace. -/
theorem stockProperPeriod_exists_real_complement (P : Submodule ℝ (Fin n→ℝ))
    (b : Basis I ℤ (stockProperPeriodSubmodule P))
    (hspan : P=Submodule.span ℝ (range (fun i : I => stockIntegralPeriodCast (b i)))) :
    ∃ (J : Type) (B : Basis (I⊕J) ℤ (Fin n→ℤ)),
      (∀i : I,B (Sum.inl i)=(b i : Fin n→ℤ)) ∧ IsCompl P (stockRightColumnSpan B) := by
  obtain ⟨J,B,hB⟩ := stockProperPeriod_prescribed_basis_extends P b
  refine ⟨J,B,hB,?_⟩
  rw [hspan,←stockLeftColumnSpan_of_prescribed_basis P b B hB]
  exact stockColumnSpans_isCompl B

end CannasHarness.Chapter28ActualStockProperPeriodComplement
