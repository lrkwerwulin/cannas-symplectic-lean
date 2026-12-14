import CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentProper
import CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure
import CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient
import Mathlib.Topology.Connected.PathConnected

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportPaths
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportPhase
open CannasHarness.Chapter29LiteralBookWPhysicalSegmentActive
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentOpen
open CannasHarness.Chapter29LiteralBookWPhysicalRelativeMomentProper
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportClosure

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "E" => (K → ℝ)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "Q" => BookWPhysicalOrbitQuotient normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "p" => bookWPhysicalRelativeMoment normal bound rows
local notation "A" => bookWPhysicalExactActiveSet normal bound rows
local notation "Y" => bookWPhysicalOrbitSupport normal bound rows
local notation "ell" => bookWPhysicalCrossPositiveTarget normal bound rows
local notation "fill" => bookWPhysicalRelativePhaseMap normal bound rows
local notation "per" => literalBookStockPeriod K
local notation "τ" => BookWCrossSupportClock
local notation "z₀" => bookWCrossSupportClockZero
local notation "z₁" => bookWCrossSupportClockOne

/-- Any two actual quotient points can be joined over their exact affine
physical segment. A real lift of each of their actual phases suffices:
interpolate the lifts and use the already descended positive phase map.
The actual strict interior of this path has exactly the common support. -/
theorem bookWPhysical_exists_support_segment_path (hβ : Surjective β) (x y : Q) :
    ∃ γ : Path x y,
      (∀ t : τ, p hβ (γ t) = ell (p hβ x) (p hβ y) t) ∧
      ∀ t : τ, 0 < t.val → t.val < 1 →
        A (p hβ (γ t)) = A (p hβ x) ∩ A (p hβ y) := by
  obtain ⟨a,ha⟩ := bookWPhysicalTranslatedMomentSection_through normal bound rows hβ x
  obtain ⟨b,hb⟩ := bookWPhysicalTranslatedMomentSection_through normal bound rows hβ y
  obtain ⟨u,hu⟩ := literalBookStockPeriod_surjective K a
  obtain ⟨v,hv⟩ := literalBookStockPeriod_surjective K b
  let c : τ → P := ell (p hβ x) (p hβ y)
  let l : τ → E := fun t => (1 - t.val) • u + t.val • v
  let g : τ → Q := fun t => fill hβ (c t,per (l t))
  have hc : Continuous c :=
    ((bookWPhysicalCrossMoment_continuous normal bound rows (p hβ x)).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : τ => (p hβ y).val)))).subtype_mk _
  have hl : Continuous l :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hg : Continuous g :=
    (bookWPhysicalRelativePhaseMap_continuous normal bound rows hβ).comp
      (hc.prodMk ((literalBookStockPeriod_isOpenQuotientMap K).continuous.comp hl))
  have hc₀ : c z₀ = p hβ x := bookWPhysicalSegmentLabel_zero normal bound rows _ _
  have hc₁ : c z₁ = p hβ y := bookWPhysicalSegmentLabel_one normal bound rows _ _
  have hl₀ : l z₀ = u := by simp [l,bookWCrossSupportClockZero]
  have hl₁ : l z₁ = v := by simp [l,bookWCrossSupportClockOne]
  have hg₀ : g 0 = x := by
    change fill hβ (c z₀,per (l z₀)) = x
    rw [hc₀,hl₀,hu]
    exact ha
  have hg₁ : g 1 = y := by
    change fill hβ (c z₁,per (l z₁)) = y
    rw [hc₁,hl₁,hv]
    exact hb
  let γ : Path x y := ⟨⟨g,hg⟩,hg₀,hg₁⟩
  have hm (t : τ) : p hβ (γ t) = c t :=
    bookWPhysicalRelativePhaseMap_moment normal bound rows hβ (c t,per (l t))
  refine ⟨γ,hm,?_⟩
  intro t ht₀ ht₁
  rw [hm t]
  exact bookWPhysicalSegmentActive_middle normal bound rows _ _ t ht₀ ht₁

theorem bookWPhysicalOrbitSupport_joinedIn (hβ : Surjective β) (B : Set D)
    (x y : Q) (hx : x ∈ Y hβ B) (hy : y ∈ Y hβ B) :
    JoinedIn (Y hβ B) x y := by
  obtain ⟨γ,_,hγ⟩ := bookWPhysical_exists_support_segment_path normal bound rows hβ x y
  refine ⟨γ,?_⟩
  intro t
  by_cases ht₀ : t.val = 0
  · have he : t = (0 : τ) := Subtype.ext ht₀
    rw [he,γ.source]
    exact hx
  · by_cases ht₁ : t.val = 1
    · have he : t = (1 : τ) := Subtype.ext ht₁
      rw [he,γ.target]
      exact hy
    · change A (p hβ (γ t)) = B
      change A (p hβ x) = B at hx
      change A (p hβ y) = B at hy
      rw [hγ t (lt_of_le_of_ne t.property.1 (Ne.symm ht₀))
        (lt_of_le_of_ne t.property.2 ht₁),hx,hy,Set.inter_self]

/-- Nonempty actual support pieces are path connected, with no
independent-row, compact-base or smooth-quotient hypothesis. -/
theorem bookWPhysicalOrbitSupport_isPathConnected (hβ : Surjective β) (B : Set D)
    (hB : (Y hβ B).Nonempty) : IsPathConnected (Y hβ B) :=
  isPathConnected_iff.mpr ⟨hB,fun x hx y hy => bookWPhysicalOrbitSupport_joinedIn normal bound rows hβ B x y hx hy⟩

#print axioms bookWPhysical_exists_support_segment_path
#print axioms bookWPhysicalOrbitSupport_joinedIn
#print axioms bookWPhysicalOrbitSupport_isPathConnected
end CannasHarness.Chapter29LiteralBookWPhysicalOrbitSupportPaths
