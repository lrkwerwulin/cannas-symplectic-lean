import CannasHarness.Chapter29LiteralBookWPhysicalStabilizerNormalReflection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalAffineFaceReflection
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalActiveStabilizer
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure
open CannasHarness.Chapter29LiteralBookWPhysicalStabilizerNormalReflection

variable {K F : Type} (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "E" => (K → ℝ)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "H" => bookWPhysicalResidualStabilizer normal bound rows
local notation "p" => bookWPhysicalRelativeMoment normal bound rows
local notation "C" => (fun B : Set D => Submodule.span ℝ (n '' B))
local notation "Y" => bookWPhysicalOrbitSupport normal bound rows

/-- Two actual physical labels sharing these active affine equations
agree on the whole real span of those same normals. This uses the common
physical bounds, not independence or a separately chosen mark. -/
theorem bookWPhysicalCovectors_eq_on_retainedActiveSpan (q r : P) (hqr : A q ⊆ A r) :
    ∀ v ∈ C (A q), q.val v = r.val v := by
  let d : E →L[ℝ] ℝ := q.val - r.val
  have hk : C (A q) ≤ (d : E →ₗ[ℝ] ℝ).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change q.val (n i) - r.val (n i) = 0
    exact sub_eq_zero.mpr (hi.trans (hqr hi).symm)
  intro v hv
  have h := hk hv
  change q.val v - r.val v = 0 at h
  exact sub_eq_zero.mp h

/-- At a common actual incident face, span containment already forces
row containment even if the listed active normals are dependent. -/
theorem bookWPhysicalActiveSubset_of_span_le_at_commonFace (q r s : P)
    (hqs : A q ⊆ A s) (hrs : A r ⊆ A s) (h : C (A q) ≤ C (A r)) :
    A q ⊆ A r := by
  intro i hi
  have hv : n i ∈ C (A r) := h (Submodule.subset_span ⟨i,hi,rfl⟩)
  have he := bookWPhysicalCovectors_eq_on_retainedActiveSpan normal bound rows r s hrs (n i) hv
  exact he.trans (hqs hi)

variable [Fintype K]

theorem bookWPhysicalFullStabilizer_le_iff_actualActiveSubset_at_commonFace (hβ : Surjective β)
    (x y : Q) (q : P) (hx : A (p hβ x) ⊆ A q) (hy : A (p hβ y) ⊆ A q) :
    H hβ x ≤ H hβ y ↔ A (p hβ x) ⊆ A (p hβ y) := by
  rw [bookWPhysicalFullStabilizer_le_iff_activeNormalSpan normal bound rows hβ x y]
  exact ⟨bookWPhysicalActiveSubset_of_span_le_at_commonFace normal bound rows _ _ q hx hy,
    fun h => Submodule.span_mono (image_mono h)⟩

theorem bookWPhysicalFullStabilizer_eq_iff_actualActiveEq_at_commonFace (hβ : Surjective β)
    (x y : Q) (q : P) (hx : A (p hβ x) ⊆ A q) (hy : A (p hβ y) ⊆ A q) :
    H hβ x = H hβ y ↔ A (p hβ x) = A (p hβ y) := by
  let hxy := bookWPhysicalFullStabilizer_le_iff_actualActiveSubset_at_commonFace
    normal bound rows hβ x y q hx hy
  let hyx := bookWPhysicalFullStabilizer_le_iff_actualActiveSubset_at_commonFace
    normal bound rows hβ y x q hy hx
  exact ⟨fun h => Subset.antisymm (hxy.mp h.le) (hyx.mp h.ge),
    fun h => le_antisymm (hxy.mpr h.le) (hyx.mpr h.ge)⟩

theorem bookWPhysicalFullStabilizer_eq_of_same_actualSupport (hβ : Surjective β)
    (x y : Q) (h : A (p hβ x) = A (p hβ y)) : H hβ x = H hβ y :=
  (bookWPhysicalFullStabilizer_eq_iff_actualActiveEq_at_commonFace normal bound rows hβ
    x y (p hβ y) h.le Subset.rfl).mpr h

/-- For this same original finite half-space presentation, distinct
attained supports of the same whole group have disjoint actual closures.
There is no independent-active-row assumption. -/
theorem bookWPhysicalSameStabilizer_distinctAffineSupports_disjointClosures
    (hβ : Surjective β) (x y : Q) (hh : H hβ x = H hβ y)
    (hne : A (p hβ x) ≠ A (p hβ y)) :
    Disjoint (closure (Y hβ (A (p hβ x)))) (closure (Y hβ (A (p hβ y)))) := by
  apply Set.disjoint_left.mpr
  intro z hz₁ hz₂
  rw [bookWPhysicalOrbitSupport_closure normal bound rows hβ _ ⟨p hβ x,rfl⟩] at hz₁
  rw [bookWPhysicalOrbitSupport_closure normal bound rows hβ _ ⟨p hβ y,rfl⟩] at hz₂
  exact hne ((bookWPhysicalFullStabilizer_eq_iff_actualActiveEq_at_commonFace normal bound rows
    hβ x y (p hβ z) hz₁ hz₂).mp hh)

#print axioms bookWPhysicalCovectors_eq_on_retainedActiveSpan
#print axioms bookWPhysicalActiveSubset_of_span_le_at_commonFace
#print axioms bookWPhysicalFullStabilizer_le_iff_actualActiveSubset_at_commonFace
#print axioms bookWPhysicalFullStabilizer_eq_iff_actualActiveEq_at_commonFace
#print axioms bookWPhysicalFullStabilizer_eq_of_same_actualSupport
#print axioms bookWPhysicalSameStabilizer_distinctAffineSupports_disjointClosures
end CannasHarness.Chapter29LiteralBookWPhysicalAffineFaceReflection
