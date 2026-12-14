import CannasHarness.Chapter28ActualBookVertexDirectionCone
import CannasHarness.Chapter28ActualBookMinimalActiveFace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter28ActualBookFiniteActiveRadial
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter28ActualBookVertexDirectionCone

variable {n : ℕ} {F : Type}
local notation "K" => Fin n
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "C" => actualBookActiveDirectionCone
local notation "I" => actualBookActiveRows

/-- Native finite slack identifies this very active set of rows
with positive radial steps into the unmodified original Q. -/
theorem actualBookActiveRadial_iff_positiveStep {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V) (hq : q ∈ bookQ) (d : V) :
    d ∈ C A q ↔ ∃ t : ℝ, 0 < t ∧ q + t • d ∈ bookQ := by
  constructor
  · intro hd
    have hp : q ∈ finiteHalfspacePolytope (realRow ∘ A.rows) A.bounds A.indices := A.carrier ▸ hq
    obtain ⟨s,hs,hRay⟩ := nativeFiniteFeasibleDirection (realRow ∘ A.rows) A.bounds A.indices q d hp
      (fun f hf he ↦ hd f ((mem_actualBookActiveRows A q f).2 ⟨hf,he⟩))
    have h0 : 0 < s/2 := by linarith
    have h1 : s/2 < s := by linarith
    exact ⟨s/2,h0,A.carrier.symm ▸ hRay _ ⟨h0.le,h1⟩⟩
  · rintro ⟨t,ht,hQ⟩ f hf
    obtain ⟨hfA,hfq⟩ := (mem_actualBookActiveRows A q f).mp hf
    have hY := (A.carrier ▸ hQ) f hfA
    change q (realRow (A.rows f)) + t * d (realRow (A.rows f)) ≤ A.bounds f at hY
    change d (realRow (A.rows f)) ≤ 0
    by_contra! hd
    linarith [mul_pos ht hd]

theorem actualBookActiveCone_isClosed {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V) : IsClosed (C A q) := by
  have h : C A q = ⋂ f, ⋂ (_ : f ∈ I A q), {d : V | d (realRow (A.rows f)) ≤ 0} := by
    ext d
    simp [actualBookActiveDirectionCone,finiteHalfspacePolytope]
  rw [h]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
    isClosed_le (ContinuousLinearMap.apply ℝ ℝ (realRow (A.rows f))).continuous continuous_const

theorem actualBookActiveCone_convex {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V) : Convex ℝ (C A q) := by
  intro x hx y hy a b ha hb _ f hf
  change a * x (realRow (A.rows f)) + b * y (realRow (A.rows f)) ≤ 0
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx f hf))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy f hf))

theorem actualBookActiveCone_nonnegative_smul {bookQ : Set V}
    (A : ActualPrimitiveFacetPresentation K F bookQ) (q : V)
    {d : V} (hd : d ∈ C A q) {t : ℝ} (ht : 0 ≤ t) : t • d ∈ C A q := by
  intro f hf
  change t * d (realRow (A.rows f)) ≤ 0
  exact mul_nonpos_of_nonneg_of_nonpos ht (hd f hf)

#print axioms actualBookActiveRadial_iff_positiveStep
#print axioms actualBookActiveCone_isClosed
#print axioms actualBookActiveCone_convex
end CannasHarness.Chapter28ActualBookFiniteActiveRadial
