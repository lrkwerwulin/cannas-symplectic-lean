import CannasHarness.Chapter29LiteralBookWPhysicalStabilizerPeriodReflection
import CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure
import Mathlib.LinearAlgebra.LinearIndependent.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open Set Function Topology
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookWPhysicalStabilizerNormalReflection
open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure
open CannasHarness.Chapter29LiteralBookWPhysicalStabilizerPeriodReflection

variable {K F : Type} (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "W" => literalBookActiveRealSpace normal bound rows
local notation "H" => bookWPhysicalResidualStabilizer normal bound rows
local notation "p" => bookWPhysicalRelativeMoment normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "C" => (fun B : Set D => Submodule.span ℝ (n '' B))
local notation "Y" => bookWPhysicalOrbitSupport normal bound rows

/-- The real range already used for the genuine period quotient
is literally the span of all the actual retained active normals,
without supplying a basis or listing distinct rows in advance. -/
theorem bookWPhysicalActiveRealSpace_eq_span (q : P) :
    W q.val = C (A q) := by
  classical
  let I := literalBookMarkActiveLabel normal bound rows q.val
  letI : Fintype I := Fintype.ofFinite I
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    rw [literalBookActiveRealMap_apply]
    exact (C (A q)).sum_mem (fun i _ =>
      (C (A q)).smul_mem (u i) (Submodule.subset_span ⟨i.val,i.property,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    let j : I := ⟨i,hi⟩
    refine ⟨Pi.single j (1 : ℝ),?_⟩
    rw [literalBookActiveRealMap_apply,Finset.sum_eq_single j]
    · calc
        _ = (fun k : K => (normal j.val.val k : ℝ)) := by rw [Pi.single_eq_same,one_smul]
        _ = n i := rfl
    · intro k _ hkj
      rw [Pi.single_eq_of_ne hkj,zero_smul]
    · simp

private theorem subset_of_span_le_on_independent_union {B₀ B₁ : Set D}
    (hi : LinearIndepOn ℝ n (B₀ ∪ B₁)) (h : C B₀ ≤ C B₁) : B₀ ⊆ B₁ := by
  intro i h₀
  by_contra h₁
  let j : ↥(B₀ ∪ B₁) := ⟨i,Or.inl h₀⟩
  let U : Set ↥(B₀ ∪ B₁) := {k | k.val ∈ B₁}
  let f : ↥(B₀ ∪ B₁) → (K → ℝ) := fun k => n k.val
  have hn : j ∉ U := h₁
  have hh : n '' B₁ ⊆ f '' U := by
    rintro _ ⟨k,hk,rfl⟩
    exact ⟨⟨k,Or.inr hk⟩,hk,rfl⟩
  have hm : f j ∈ C B₀ := by
    change n i ∈ C B₀
    exact Submodule.subset_span ⟨i,h₀,rfl⟩
  have hf : LinearIndependent ℝ f := hi.linearIndependent
  exact hf.notMem_span_image hn
    (Submodule.span_mono hh (h hm))

variable [Fintype K]

/-- Full stabilizer inclusions reflect all actual signed active
normal spans in the original ambient real parameter space. -/
theorem bookWPhysicalFullStabilizer_le_iff_activeNormalSpan (hβ : Surjective β) (x y : Q) :
    H hβ x ≤ H hβ y ↔ C (A (p hβ x)) ≤ C (A (p hβ y)) := by
  have hx : W (μ hβ x) = C (A (p hβ x)) :=
    bookWPhysicalActiveRealSpace_eq_span normal bound rows (p hβ x)
  have hy : W (μ hβ y) = C (A (p hβ y)) :=
    bookWPhysicalActiveRealSpace_eq_span normal bound rows (p hβ y)
  rw [bookWPhysicalFullStabilizer_le_iff_activeSpace normal bound rows hβ x y,hx,hy]

/-- If the union of two actual active row families is independent,
actual subgroup inclusion reflects the actual row containment. -/
theorem bookWPhysicalFullStabilizer_le_iff_actualActiveSubset (hβ : Surjective β) (x y : Q)
    (hi : LinearIndepOn ℝ n (A (p hβ x) ∪ A (p hβ y))) :
    H hβ x ≤ H hβ y ↔ A (p hβ x) ⊆ A (p hβ y) := by
  rw [bookWPhysicalFullStabilizer_le_iff_activeNormalSpan normal bound rows hβ x y]
  exact ⟨subset_of_span_le_on_independent_union normal rows hi,
    fun h => Submodule.span_mono (image_mono h)⟩

/-- At a genuine common incident face, its independence suffices
to reflect equality of full stabilizers into equality of support. -/
theorem bookWPhysicalFullStabilizer_eq_iff_common_face_active_eq (hβ : Surjective β) (x y : Q)
    (q : P) (hx : A (p hβ x) ⊆ A q) (hy : A (p hβ y) ⊆ A q)
    (hI : LinearIndepOn ℝ n (A q)) :
    H hβ x = H hβ y ↔ A (p hβ x) = A (p hβ y) := by
  let hxy := bookWPhysicalFullStabilizer_le_iff_actualActiveSubset normal bound rows hβ x y
    (hI.mono (union_subset hx hy))
  let hyx := bookWPhysicalFullStabilizer_le_iff_actualActiveSubset normal bound rows hβ y x
    (hI.mono (union_subset hy hx))
  exact ⟨fun h => Subset.antisymm (hxy.mp h.le) (hyx.mp h.ge),
    fun h => le_antisymm (hxy.mpr h.le) (hyx.mpr h.ge)⟩

/-- Distinct attained support strata of the same whole stabilizer
have disjoint *actual closures* when all attained active families
are independent. No global injectivity from orbit type to support
is claimed. -/
theorem bookWPhysicalSameStabilizer_distinctSupports_disjointClosures
    (hβ : Surjective β) (x y : Q)
    (hI : ∀ q : P, LinearIndepOn ℝ n (A q))
    (hh : H hβ x = H hβ y) (hne : A (p hβ x) ≠ A (p hβ y)) :
    Disjoint (closure (Y hβ (A (p hβ x)))) (closure (Y hβ (A (p hβ y)))) := by
  apply Set.disjoint_left.mpr
  intro z hz₁ hz₂
  rw [bookWPhysicalOrbitSupport_closure normal bound rows hβ _ ⟨p hβ x,rfl⟩] at hz₁
  rw [bookWPhysicalOrbitSupport_closure normal bound rows hβ _ ⟨p hβ y,rfl⟩] at hz₂
  exact hne ((bookWPhysicalFullStabilizer_eq_iff_common_face_active_eq normal bound rows hβ x y
    (p hβ z) hz₁ hz₂ (hI (p hβ z))).mp hh)

#print axioms bookWPhysicalActiveRealSpace_eq_span
#print axioms bookWPhysicalFullStabilizer_le_iff_activeNormalSpan
#print axioms bookWPhysicalFullStabilizer_le_iff_actualActiveSubset
#print axioms bookWPhysicalFullStabilizer_eq_iff_common_face_active_eq
#print axioms bookWPhysicalSameStabilizer_distinctSupports_disjointClosures
end CannasHarness.Chapter29LiteralBookWPhysicalStabilizerNormalReflection
