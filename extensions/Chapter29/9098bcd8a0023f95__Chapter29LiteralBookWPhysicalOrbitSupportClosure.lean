import CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
import CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalActiveRegion
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportPhase
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "p" => bookWPhysicalRelativeMoment normal bound rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "A₀" => bookWPhysicalExactActiveSet normal bound rows
local notation "τ" => BookWCrossSupportClock
local notation "z₀" => bookWCrossSupportClockZero
local notation "ell" => bookWPhysicalCrossPositiveTarget normal bound rows

def bookWPhysicalBaseSupport (A : Set D) : Set P := {q | A₀ q = A}

def bookWPhysicalBaseActiveFace (A : Set D) : Set P := {q | A ⊆ A₀ q}

local notation "S" => bookWPhysicalBaseSupport normal bound rows
local notation "Fq" => bookWPhysicalBaseActiveFace normal bound rows

def bookWPhysicalOrbitSupport (hβ : Surjective β) (A : Set D) : Set Q := p hβ ⁻¹' S A

def bookWPhysicalOrbitActiveFace (hβ : Surjective β) (A : Set D) : Set Q := p hβ ⁻¹' Fq A

local notation "Y" => bookWPhysicalOrbitSupport normal bound rows
local notation "Yc" => bookWPhysicalOrbitActiveFace normal bound rows

theorem bookWPhysicalOrbitSupport_eq_original_pattern (hβ : Surjective β) (A : Set D) :
    Y hβ A = {x | bookWPhysicalActivePattern normal bound rows A (μ hβ x)} := by
  ext x
  constructor
  · intro hx i
    change A₀ (p hβ x) = A at hx
    change i ∈ A₀ (p hβ x) ↔ i ∈ A
    rw [hx]
  · intro hx
    exact Set.ext hx

omit [Fintype K] in
theorem bookWPhysicalBaseSupport_subset_activeFace (A : Set D) : S A ⊆ Fq A := by
  intro q hq
  change A₀ q = A at hq
  change A ⊆ A₀ q
  rw [hq]

theorem bookWPhysicalBaseActiveFace_isClosed (A : Set D) : IsClosed (Fq A) := by
  have hEq : Fq A = ⋂ i : A, {q : P | q.val (n i.val) = bound i.val.val} := by
    ext q
    change A ⊆ A₀ q ↔ q ∈ ⋂ i : A, {q : P | q.val (n i.val) = bound i.val.val}
    rw [mem_iInter]
    constructor
    · intro h i
      exact h i.property
    · intro h i hi
      exact h ⟨i,hi⟩
  rw [hEq]
  exact isClosed_iInter fun i =>
    isClosed_eq ((ContinuousLinearMap.apply ℝ ℝ (n i.val)).continuous.comp continuous_subtype_val) continuous_const

private theorem clock_zero_in_closure_of_real_interior :
    z₀ ∈ closure {t : τ | 0 < t.val ∧ t.val < 1} := by
  rw [closure_subtype]
  have he : (Subtype.val : τ → ℝ) '' {t : τ | 0 < t.val ∧ t.val < 1} = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨u,hu,hut⟩
      rw [← hut]
      exact hu
    · intro ht
      exact ⟨⟨t,ht.1.le,ht.2.le⟩,ht,rfl⟩
  rw [he,closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
  exact bookWCrossSupportClockZero.property

/-- For a realised exact active pattern, the closure of its
honest base stratum is precisely the subset with the same active
equalities retained. This is proved in the original relative base
topology by a segment from each proposed point to one witness. -/
theorem bookWPhysicalBaseSupport_closure (A : Set D) (hA : (S A).Nonempty) :
    closure (S A) = Fq A := by
  refine Subset.antisymm
    (closure_minimal (bookWPhysicalBaseSupport_subset_activeFace normal bound rows A)
      (bookWPhysicalBaseActiveFace_isClosed normal bound rows A)) ?_
  intro q hq
  change A ⊆ A₀ q at hq
  obtain ⟨qa,ha⟩ := hA
  change A₀ qa = A at ha
  let g : τ → P := ell q qa
  let J : Set τ := {t | 0 < t.val ∧ t.val < 1}
  have hg : Continuous g :=
    ((bookWPhysicalCrossMoment_continuous normal bound rows q).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : τ => qa.val)))).subtype_mk _
  have hs : g '' J ⊆ S A := by
    rintro _ ⟨t,ht,rfl⟩
    change 0 < t.val ∧ t.val < 1 at ht
    change A₀ (ell q qa t) = A
    rw [bookWPhysicalSegmentActive_middle normal bound rows q qa t ht.1 ht.2,
      bookWPhysicalSegmentMiddleActive,ha,Set.inter_eq_right.mpr hq]
  have hlim : g z₀ ∈ closure (g '' J) :=
    mem_closure_image hg.continuousAt clock_zero_in_closure_of_real_interior
  have hu : g z₀ ∈ closure (S A) := closure_mono hs hlim
  change ell q qa z₀ ∈ closure (S A) at hu
  rwa [bookWPhysicalSegmentLabel_zero] at hu

/-- The frontier formula downstairs uses actual openness of the
relative physical moment. In particular this assertion is about
every original orbit point in the face, not the positive section
alone. No compactness, mark, or inverse continuation is assumed. -/
theorem bookWPhysicalOrbitSupport_closure (hβ : Surjective β) (A : Set D) (hA : (S A).Nonempty) :
    closure (Y hβ A) = Yc hβ A := by
  rw [bookWPhysicalOrbitSupport,← bookWPhysicalRelativeMoment_preimage_closure,
    bookWPhysicalBaseSupport_closure normal bound rows A hA]
  rfl

theorem bookWPhysicalOrbitActiveFace_isClosed (hβ : Surjective β) (A : Set D) :
    IsClosed (Yc hβ A) :=
  (bookWPhysicalBaseActiveFace_isClosed normal bound rows A).preimage
    (bookWPhysicalRelativeMoment_continuous normal bound rows hβ)

theorem bookWPhysicalOrbitSupport_subset_activeFace (hβ : Surjective β) (A : Set D) :
    Y hβ A ⊆ Yc hβ A :=
  preimage_mono (bookWPhysicalBaseSupport_subset_activeFace normal bound rows A)

#print axioms bookWPhysicalOrbitSupport_eq_original_pattern
#print axioms bookWPhysicalBaseSupport_subset_activeFace
#print axioms bookWPhysicalBaseActiveFace_isClosed
#print axioms bookWPhysicalBaseSupport_closure
#print axioms bookWPhysicalOrbitSupport_closure
#print axioms bookWPhysicalOrbitActiveFace_isClosed
#print axioms bookWPhysicalOrbitSupport_subset_activeFace
end CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure
