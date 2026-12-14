import CannasHarness.Chapter28ActualBookFiniteActiveRadial

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter28ActualBookFiniteActiveHeight
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28ActualBookVertexDirectionCone
open CannasHarness.Chapter28ActualBookMinimalActiveFace
open CannasHarness.Chapter28ActualBookFiniteActiveRadial

variable {n : ℕ} {F : Type}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "C" => actualBookActiveDirectionCone
local notation "I" => actualBookActiveRows

/-- The literal sum of the inward readouts of *all* active rows.
It is a genuine continuous linear functional on the actual book
dual; no given positive height or stabilizer normal is introduced. -/
def actualBookFiniteActiveHeight {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V) : V →L[ℝ] ℝ :=
  ∑ f ∈ I A q, -(ContinuousLinearMap.apply ℝ ℝ (realRow (A.rows f)))

local notation "H" => actualBookFiniteActiveHeight

theorem actualBookFiniteActiveHeight_eval {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q d : V) :
    H A q d = ∑ f ∈ I A q, -d (realRow (A.rows f)) := by
  simp [actualBookFiniteActiveHeight]

theorem actualBookFiniteActiveHeight_nonneg {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V)
    {d : V} (hd : d ∈ C A q) : 0 ≤ H A q d := by
  rw [actualBookFiniteActiveHeight_eval]
  exact Finset.sum_nonneg fun f hf ↦ neg_nonneg.mpr (hd f hf)

theorem actualBookFiniteActiveHeight_zero_only_zero {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V)
    (hq : q ∈ bookQ.extremePoints ℝ) {d : V} (hd : d ∈ C A q)
    (hZero : H A q d = 0) : d = 0 := by
  let P := finiteHalfspacePolytope (realRow ∘ A.rows) A.bounds A.indices
  have hqP : q ∈ P.extremePoints ℝ := by
    change q ∈ (finiteHalfspacePolytope (realRow ∘ A.rows) A.bounds A.indices).extremePoints ℝ
    rw [←A.carrier]
    exact hq
  have hqQ : q ∈ bookQ := extremePoints_subset hq
  obtain ⟨t,ht,hx⟩ := (actualBookActiveRadial_iff_positiveStep A q hqQ d).mp hd
  have hSum : (∑ f ∈ I A q, -d (realRow (A.rows f))) = 0 := by
    exact (actualBookFiniteActiveHeight_eval A q d).symm.trans hZero
  have hZ (f : F) (hf : f ∈ I A q) : d (realRow (A.rows f)) = 0 :=
    neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun g hg ↦ neg_nonneg.mpr (hd g hg))).mp hSum f hf)
  have hFace : q + t • d ∈ actualFiniteActiveFace (realRow ∘ A.rows) A.bounds A.indices q := by
    refine ⟨A.carrier ▸ hx,?_⟩
    intro f hf hqf
    change q (realRow (A.rows f)) + t * d (realRow (A.rows f)) = A.bounds f
    rw [hZ f ((mem_actualBookActiveRows A q f).2 ⟨hf,hqf⟩),mul_zero,add_zero]
    exact hqf
  have hSingleton : IsExtreme ℝ P {q} := isExtreme_singleton.mpr hqP
  have hmem := actualFiniteActiveFace_least (realRow ∘ A.rows) A.bounds A.indices q
    (extremePoints_subset hqP) hSingleton (mem_singleton q) hFace
  have he : q + t • d = q := mem_singleton_iff.mp hmem
  have he0 : t • d = 0 := add_left_cancel (show q+t•d = q+0 by simpa using he)
  calc
    d = t⁻¹ • (t • d) := by rw [smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
    _ = 0 := by rw [he0,smul_zero]

theorem actualBookFiniteActiveHeight_pos {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V)
    (hq : q ∈ bookQ.extremePoints ℝ) {d : V} (hd : d ∈ C A q) (he : d ≠ 0) :
    0 < H A q d := by
  apply lt_of_le_of_ne (actualBookFiniteActiveHeight_nonneg A q hd)
  intro h
  exact he (actualBookFiniteActiveHeight_zero_only_zero A q hq hd h.symm)

#print axioms actualBookFiniteActiveHeight_eval
#print axioms actualBookFiniteActiveHeight_zero_only_zero
#print axioms actualBookFiniteActiveHeight_pos
end CannasHarness.Chapter28ActualBookFiniteActiveHeight
