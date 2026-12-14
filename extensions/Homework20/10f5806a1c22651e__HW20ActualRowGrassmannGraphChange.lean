import CannasHarness.HW20ActualRowGrassmannGraph

/-! Literal overlaps of the HW20(1) graph coordinates, on the already
existing original orbit quotient. Both the row parameter and the
adjoint column parameter have an ordered fractional formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

noncomputable section
open Set Topology
open scoped Matrix Matrix.Norms.Elementwise

namespace CannasHarness.Smooth.HW20ActualRowGrassmannGraphChange

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowGrassmannGraph

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "Jidx" => ActualRowComplementIndex ι κ
local notation "W" => Matrix ι Jidx ℂ
local notation "V" => Matrix Jidx ι ℂ

/-- Normalized rows in the original A,J splitting. -/
def actualRowChangeRows (A : Z) (K : W) : R :=
  A.val + K * (actualRowComplementColumns A)ᴴ

def actualRowChangePivot (A C : Z) (K : W) : S :=
  actualRowChangeRows A K * C.valᴴ

def actualRowChangeNumerator (A C : Z) (K : W) : W :=
  actualRowChangeRows A K * actualRowComplementColumns C

def actualRowGraphChangeDomain (A C : Z) : Set W :=
  {K | (actualRowChangePivot A C K).det ≠ 0}

/-- Only used on the actual determinant domain, with inverse on the left. -/
def actualRowGraphChange (A C : Z) (K : W) : W :=
  (actualRowChangePivot A C K)⁻¹ * actualRowChangeNumerator A C K

def actualColumnChangePivot (A C : Z) (L : V) : S :=
  C.val * actualRowGraphColumns A Lᴴ

def actualColumnChangeNumerator (A C : Z) (L : V) : V :=
  (actualRowComplementColumns C)ᴴ * actualRowGraphColumns A Lᴴ

def actualColumnGraphChangeDomain (A C : Z) : Set V :=
  {L | (actualColumnChangePivot A C L).det ≠ 0}

/-- The adjoint graph convention has the inverse on the right. -/
def actualColumnGraphChange (A C : Z) (L : V) : V :=
  actualColumnChangeNumerator A C L * (actualColumnChangePivot A C L)⁻¹

theorem actualColumnChangePivot_formula (A C : Z) (L : V) :
    actualColumnChangePivot A C L = C.val * (A.valᴴ + actualRowComplementColumns A * L) := by
  simp only [actualColumnChangePivot,actualRowGraphColumns,Matrix.conjTranspose_conjTranspose]

theorem actualColumnChangeNumerator_formula (A C : Z) (L : V) :
    actualColumnChangeNumerator A C L =
      (actualRowComplementColumns C)ᴴ * (A.valᴴ + actualRowComplementColumns A * L) := by
  simp only [actualColumnChangeNumerator,actualRowGraphColumns,Matrix.conjTranspose_conjTranspose]

theorem actualColumnChangePivot_adjoint (A C : Z) (K : W) :
    actualColumnChangePivot A C Kᴴ = (actualRowChangePivot A C K)ᴴ := by
  rw [actualColumnChangePivot_formula,actualRowChangePivot,Matrix.conjTranspose_mul,
    actualRowChangeRows,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose]

theorem actualColumnChangeNumerator_adjoint (A C : Z) (K : W) :
    actualColumnChangeNumerator A C Kᴴ = (actualRowChangeNumerator A C K)ᴴ := by
  rw [actualColumnChangeNumerator_formula,actualRowChangeNumerator,Matrix.conjTranspose_mul,
    actualRowChangeRows,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem actualColumnGraphChangeDomain_adjoint (A C : Z) (K : W) :
    Kᴴ ∈ actualColumnGraphChangeDomain A C ↔ K ∈ actualRowGraphChangeDomain A C := by
  change (actualColumnChangePivot A C Kᴴ).det ≠ 0 ↔ (actualRowChangePivot A C K).det ≠ 0
  rw [actualColumnChangePivot_adjoint,Matrix.det_conjTranspose,star_ne_zero]

theorem actualColumnGraphChange_adjoint (A C : Z) (K : W) :
    actualColumnGraphChange A C Kᴴ = (actualRowGraphChange A C K)ᴴ := by
  rw [actualColumnGraphChange,actualRowGraphChange,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_nonsing_inv,actualColumnChangePivot_adjoint,actualColumnChangeNumerator_adjoint]

private theorem actualRowChangePivot_factor (A C B : Z) (hA : B ∈ actualRowGraphWindow A) :
    B.val * C.valᴴ = (B.val * A.valᴴ) * actualRowChangePivot A C (actualRowGraphParameter A B) := by
  conv_lhs => rw [actualRowGraph_rows_factor A B hA]
  exact Matrix.mul_assoc _ _ _

private theorem actualRowChangeNumerator_factor (A C B : Z) (hA : B ∈ actualRowGraphWindow A) :
    B.val * actualRowComplementColumns C =
      (B.val * A.valᴴ) * actualRowChangeNumerator A C (actualRowGraphParameter A B) := by
  conv_lhs => rw [actualRowGraph_rows_factor A B hA]
  exact Matrix.mul_assoc _ _ _

/-- On the original A-determinant window, the actual C-determinant
condition is exactly the denominator condition in the A graph. -/
theorem actualRowGraphWindow_change_iff (A C B : Z) (hA : B ∈ actualRowGraphWindow A) :
    B ∈ actualRowGraphWindow C ↔
      actualRowGraphParameter A B ∈ actualRowGraphChangeDomain A C := by
  change (B.val * C.valᴴ).det ≠ 0 ↔
    (actualRowChangePivot A C (actualRowGraphParameter A B)).det ≠ 0
  rw [actualRowChangePivot_factor A C B hA,Matrix.det_mul]
  exact ⟨fun h hz ↦ h (by rw [hz,mul_zero]),mul_ne_zero hA⟩

/-- Genuine physical B-representative formula, not an abstract chart
transition stipulated independently of the original row level. -/
theorem actualRowGraphParameter_change (A C B : Z) (hA : B ∈ actualRowGraphWindow A) :
    actualRowGraphParameter C B = actualRowGraphChange A C (actualRowGraphParameter A B) := by
  let T := B.val * A.valᴴ
  let P := actualRowChangePivot A C (actualRowGraphParameter A B)
  let N := actualRowChangeNumerator A C (actualRowGraphParameter A B)
  have hT : IsUnit T.det := isUnit_iff_ne_zero.mpr hA
  have hP : B.val * C.valᴴ = T * P := actualRowChangePivot_factor A C B hA
  have hN : B.val * actualRowComplementColumns C = T * N :=
    actualRowChangeNumerator_factor A C B hA
  change (B.val * C.valᴴ)⁻¹ * (B.val * actualRowComplementColumns C) = P⁻¹ * N
  rw [hP,hN,Matrix.mul_inv_rev,Matrix.mul_assoc P⁻¹ T⁻¹,← Matrix.mul_assoc T⁻¹ T,
    Matrix.nonsing_inv_mul _ hT,Matrix.one_mul]

theorem actualColumnGraphParameter_change (A C B : Z) (hA : B ∈ actualRowGraphWindow A) :
    (actualRowGraphParameter C B)ᴴ = actualColumnGraphChange A C (actualRowGraphParameter A B)ᴴ := by
  rw [actualRowGraphParameter_change A C B hA,actualColumnGraphChange_adjoint]

private theorem actualOrbitGraphClass_lift (A : Z) (q : Q) (hA : q ∈ actualRowGraphOrbitWindow A) :
    ∃ B : Z, actualRowOrbitProject B = q ∧ B ∈ actualRowGraphWindow A ∧
      actualRowGraphOrbitParameter A ⟨q,hA⟩ = actualRowGraphParameter A B := by
  let B := Classical.choose hA
  have hB := (Classical.choose_spec hA).1
  have hq := (Classical.choose_spec hA).2
  have hs : (⟨q,hA⟩ : ↥(actualRowGraphOrbitWindow A)) =
      ⟨actualRowOrbitProject B,⟨B,hB,rfl⟩⟩ := Subtype.ext hq.symm
  exact ⟨B,hq,hB,(congrArg (actualRowGraphOrbitParameter A) hs).trans
    (actualRowGraphOrbitParameter_class A B hB)⟩

theorem actualRowGraphOrbitWindow_change_iff (A C : Z) (q : Q)
    (hA : q ∈ actualRowGraphOrbitWindow A) :
    q ∈ actualRowGraphOrbitWindow C ↔
      actualRowGraphOrbitParameter A ⟨q,hA⟩ ∈ actualRowGraphChangeDomain A C := by
  obtain ⟨B,hq,hB,hr⟩ := actualOrbitGraphClass_lift A q hA
  rw [hr]
  constructor
  · intro h
    have hC : B ∈ actualRowOrbitProject ⁻¹' actualRowGraphOrbitWindow C := by
      change actualRowOrbitProject B ∈ actualRowGraphOrbitWindow C
      rwa [hq]
    rw [actualRowGraphOrbitWindow_preimage] at hC
    exact (actualRowGraphWindow_change_iff A C B hB).mp hC
  · intro h
    exact ⟨B,(actualRowGraphWindow_change_iff A C B hB).mpr h,hq⟩

theorem actualRowGraphOrbitParameter_change (A C : Z) (q : Q)
    (hA : q ∈ actualRowGraphOrbitWindow A) (hC : q ∈ actualRowGraphOrbitWindow C) :
    actualRowGraphOrbitParameter C ⟨q,hC⟩ =
      actualRowGraphChange A C (actualRowGraphOrbitParameter A ⟨q,hA⟩) := by
  obtain ⟨B,hq,hB,hr⟩ := actualOrbitGraphClass_lift A q hA
  have hB' : B ∈ actualRowOrbitProject ⁻¹' actualRowGraphOrbitWindow C := by
    change actualRowOrbitProject B ∈ actualRowGraphOrbitWindow C
    rwa [hq]
  rw [actualRowGraphOrbitWindow_preimage] at hB'
  have hs : (⟨q,hC⟩ : ↥(actualRowGraphOrbitWindow C)) =
      ⟨actualRowOrbitProject B,⟨B,hB',rfl⟩⟩ := Subtype.ext hq.symm
  rw [hr,hs]
  exact (actualRowGraphOrbitParameter_class C B hB').trans (actualRowGraphParameter_change A C B hB)

theorem actualColumnGraphOrbitParameter_change (A C : Z) (q : Q)
    (hA : q ∈ actualRowGraphOrbitWindow A) (hC : q ∈ actualRowGraphOrbitWindow C) :
    (actualRowGraphOrbitParameter C ⟨q,hC⟩)ᴴ =
      actualColumnGraphChange A C (actualRowGraphOrbitParameter A ⟨q,hA⟩)ᴴ := by
  rw [actualRowGraphOrbitParameter_change A C q hA hC,actualColumnGraphChange_adjoint]

#print axioms actualColumnChangePivot_adjoint
#print axioms actualColumnChangeNumerator_adjoint
#print axioms actualColumnGraphChangeDomain_adjoint
#print axioms actualColumnGraphChange_adjoint
#print axioms actualRowGraphWindow_change_iff
#print axioms actualRowGraphParameter_change
#print axioms actualColumnGraphParameter_change
#print axioms actualRowGraphOrbitWindow_change_iff
#print axioms actualRowGraphOrbitParameter_change
#print axioms actualColumnGraphOrbitParameter_change
end CannasHarness.Smooth.HW20ActualRowGrassmannGraphChange
