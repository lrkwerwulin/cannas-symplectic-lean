import CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter28ActualStockMarkedLeftPeriodBasis
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28ActualStockIntegerBasisRealification
open CannasHarness.Chapter28ActualStockProperPeriodComplement
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit

variable {n : ℕ} {I J : Type}

/-- Exact zero extension of the left integral coordinates
to the SAME lattice marking, retaining each complementary zero. -/
def stockLeftIntegralPart : (I→ℤ)→ₗ[ℤ]((I⊕J)→ℤ) where
  toFun x := Sum.elim x (fun _↦0)
  map_add' x y := by
    funext i
    cases i <;> simp
  map_smul' k x := by
    funext i
    cases i <;> simp

variable [Fintype I] [Fintype J] [DecidableEq (I⊕J)]

theorem actualStockBasisRealCoordinates_cast (B : Basis (I⊕J) ℤ (Fin n→ℤ))
    (x : (I⊕J)→ℤ) :
    actualStockBasisRealCoordinates B (fun i↦(x i:ℝ))=
      stockIntegralPeriodCast (B.equivFun.symm x) := by
  rw [stockRealCoordinates_eq_cols_sum,Basis.equivFun_symm_apply]
  simp only [map_sum,stockIntegralPeriodCast_scaled]

/-- Actual ambient integer lattice vectors with real coordinates
in the left column span: all and only the left INTEGER columns.
Surjectivity follows from equality of the true real
coordinate expansions, not from a rank count. -/
def actualStockMarkedLeftPeriodEquiv (B : Basis (I⊕J) ℤ (Fin n→ℤ)) :
    (I→ℤ)≃ₗ[ℤ]stockProperPeriodSubmodule (stockLeftColumnSpan B) := by
  let f : (I→ℤ)→ₗ[ℤ](Fin n→ℤ) := B.equivFun.symm.toLinearMap.comp stockLeftIntegralPart
  let S := stockProperPeriodSubmodule (stockLeftColumnSpan B)
  have hL (x : I→ℤ) : stockLeftRealPart (J:=J) (fun i↦(x i:ℝ))=
      (fun i↦((stockLeftIntegralPart (J:=J) x) i:ℝ)) := by
    funext k
    cases k <;> simp [stockLeftRealPart,stockLeftIntegralPart]
  let g : (I→ℤ)→ₗ[ℤ]S := f.codRestrict S (by
    intro x
    apply (stockProperPeriodSubmodule_mem _ _).2
    change stockIntegralPeriodCast (B.equivFun.symm (stockLeftIntegralPart x))∈stockLeftColumnSpan B
    rw [←actualStockBasisRealCoordinates_cast,←hL]
    change actualStockBasisRealCoordinates B (stockLeftRealPart (fun i↦(x i:ℝ)))∈
      (stockLeftColumnSpan B : Set (Fin n→ℝ))
    rw [←stockRealCoordinates_left_range]
    exact mem_range_self _)
  refine LinearEquiv.ofBijective g ⟨?_,?_⟩
  · intro x y h
    have h' : stockLeftIntegralPart (J:=J) x=stockLeftIntegralPart y :=
      B.equivFun.symm.injective (congrArg Subtype.val h)
    exact funext (fun i↦congrFun h' (Sum.inl i))
  · intro z
    let y := B.equivFun z.val
    have hz : stockIntegralPeriodCast z.val∈(stockLeftColumnSpan B : Set (Fin n→ℝ)) := z.property
    rw [←stockRealCoordinates_left_range] at hz
    obtain ⟨r,hr⟩ := hz
    have hy : actualStockBasisRealCoordinates B (fun i↦(y i:ℝ))=stockIntegralPeriodCast z.val := by
      rw [actualStockBasisRealCoordinates_cast]
      exact congrArg stockIntegralPeriodCast (B.equivFun.symm_apply_apply z.val)
    have he := (actualStockBasisRealCoordinates B).injective (hr.trans hy.symm)
    have hyR (i : J) : y (Sum.inr i)=0 := by
      have h₀ : (0:ℝ)=(y (Sum.inr i):ℝ) := congrFun he (Sum.inr i)
      exact_mod_cast h₀.symm
    let x : I→ℤ := fun i↦y (Sum.inl i)
    have hx : stockLeftIntegralPart (J:=J) x=y := by
      funext i
      cases i with
      | inl a => rfl
      | inr a => exact (hyR a).symm
    refine ⟨x,Subtype.ext ?_⟩
    change B.equivFun.symm (stockLeftIntegralPart x)=z.val
    rw [hx,B.equivFun.symm_apply_apply]

theorem actualStockMarkedLeftPeriodEquiv_val (B : Basis (I⊕J) ℤ (Fin n→ℤ)) (x : I→ℤ) :
    (actualStockMarkedLeftPeriodEquiv B x).val=B.equivFun.symm (stockLeftIntegralPart x) := rfl

def actualStockMarkedLeftPeriodBasis (B : Basis (I⊕J) ℤ (Fin n→ℤ)) :
    Basis I ℤ (stockProperPeriodSubmodule (stockLeftColumnSpan B)) :=
  (Pi.basisFun ℤ I).map (actualStockMarkedLeftPeriodEquiv B)

theorem actualStockMarkedLeftPeriodBasis_val (B : Basis (I⊕J) ℤ (Fin n→ℤ)) (i : I) :
    (actualStockMarkedLeftPeriodBasis B i).val=B (Sum.inl i) := by
  classical
  simp only [actualStockMarkedLeftPeriodBasis,Basis.map_apply,actualStockMarkedLeftPeriodEquiv_val]
  have h : stockLeftIntegralPart (J:=J) (Pi.basisFun ℤ I i)=Pi.basisFun ℤ (I⊕J) (Sum.inl i) := by
    funext k
    cases k <;> simp [stockLeftIntegralPart,Pi.basisFun_apply,Pi.single_apply]
  rw [h]
  apply B.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  simp [Basis.equivFun_self,Pi.basisFun_apply,Pi.single_apply,eq_comm]

end CannasHarness.Chapter28ActualStockMarkedLeftPeriodBasis
