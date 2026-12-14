import CannasHarness.Chapter30ActualUnitPhasePowerEscape
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.MulAction

/-! Non-free points of a compact finite-character action are the
closed projection of actual nontrivial stabilizer witnesses bounded
away from the identity. Properness then gives whole nearby fibres. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function

variable {G I M F : Type*} [Group G] [TopologicalSpace G]

/-- Fixed genuine complex phase readouts. The final original torus
instance constructs them from the actual radian coordinate maps. -/
structure BookUnitCharacterMarking (G I : Type*) [Group G] [TopologicalSpace G] where
  character : I → G →* ℂ
  continuous_character : ∀ i, Continuous (character i)
  unit_character : ∀ i g, ‖character i g‖ = 1
  detects_one : ∀ g, (∀ i, character i g = 1) → g = 1

variable (C : BookUnitCharacterMarking G I)

/-- The closed, visible nonidentity phases used as witnesses. The
coordinate which detects the stabilizer may vary from point to point. -/
def bookVisiblePhases : Set G :=
  ⋃ i, {g : G | (C.character i g).re ≤ (1/2:ℝ)}

theorem actual_book_visible_phases_isClosed [Finite I] :
    IsClosed (bookVisiblePhases C) :=
  isClosed_iUnion_of_finite fun i =>
    isClosed_le (Complex.continuous_re.comp (C.continuous_character i)) continuous_const

theorem actual_book_visible_phases_ne_one {g : G} (hg : g ∈ bookVisiblePhases C) :
    g ≠ 1 := by
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp hg
  change (C.character i g).re ≤ (1/2:ℝ) at hi
  rw [h,map_one] at hi
  norm_num at hi

section Action
variable [MulAction G M]

/-- A genuine stabilizer meets the closed witness set exactly when
it contains a nonidentity element. A power of the given element is
still in the same stabilizer. -/
theorem actual_book_stabilizer_has_visible_phase_iff (x : M) :
    (∃ g : G, g ∈ bookVisiblePhases C ∧ g • x = x) ↔
      ∃ g : G, g ≠ 1 ∧ g • x = x := by
  refine ⟨fun ⟨g,hg,hx⟩ => ⟨g,actual_book_visible_phases_ne_one C hg,hx⟩,?_⟩
  rintro ⟨g,hg,hx⟩
  have hFind : ∃ i, C.character i g ≠ 1 := by
    by_contra! h
    exact hg (C.detects_one g h)
  obtain ⟨i,hi⟩ := hFind
  obtain ⟨n,hn⟩ := actual_unit_phase_pow_visibly_nonidentity (C.unit_character i g) hi
  have hMem : g^n ∈ bookVisiblePhases C := by
    refine mem_iUnion.mpr ⟨i,?_⟩
    change (C.character i (g^n)).re ≤ (1/2:ℝ)
    rw [map_pow]
    exact hn
  have hFix (k : ℕ) : g^k • x = x := by
    induction k with
    | zero => rw [pow_zero,one_smul]
    | succ k ih => rw [pow_succ,mul_smul,hx,ih]
  exact ⟨g^n,hMem,hFix n⟩

/-- The actual free points and the true free values, with the usual
vacuity for an empty original fibre. -/
def bookActionFreeLocus (G : Type*) [Group G] (M : Type*) [MulAction G M] : Set M :=
  {x | ∀ g : G, g • x = x → g = 1}

def bookActionFreeValueSet (G : Type*) [Group G] {M F : Type*} [MulAction G M]
    (μ : M → F) : Set F :=
  {t | ∀ x : M, μ x = t → x ∈ bookActionFreeLocus G M}

variable [TopologicalSpace M] [T2Space M] [ContinuousSMul G M]

include C in
/-- Closed bad locus via a compact projection of the actual group
fixed-point relation, rather than a claim about nearby derivatives. -/
theorem actual_book_nonfree_locus_isClosed [Finite I] [CompactSpace G] :
    IsClosed ((bookActionFreeLocus G M)ᶜ) := by
  let W : Set (G × M) := {p | p.1 ∈ bookVisiblePhases C ∧ p.1 • p.2 = p.2}
  have hW : IsClosed W :=
    ((actual_book_visible_phases_isClosed C).preimage continuous_fst).inter
      (isClosed_eq continuous_smul continuous_snd)
  have hProj : Prod.snd '' W = (bookActionFreeLocus G M)ᶜ := by
    ext x
    constructor
    · rintro ⟨⟨g,y⟩,hgy,rfl⟩ hFree
      exact actual_book_visible_phases_ne_one C hgy.1 (hFree g hgy.2)
    · intro hx
      have h : ∃ g : G, g ≠ 1 ∧ g • x = x := by
        by_contra! H
        exact hx (fun g hg => by by_contra hn; exact H g hn hg)
      obtain ⟨g,hg,hxg⟩ := (actual_book_stabilizer_has_visible_phase_iff C x).mpr h
      exact ⟨(g,x),⟨hg,hxg⟩,rfl⟩
  rw [← hProj]
  exact isClosedMap_snd_of_compactSpace W hW

variable [TopologicalSpace F]

include C in
theorem actual_book_free_values_isOpen_of_proper [Finite I] [CompactSpace G]
    (μ : M → F) (hμ : IsProperMap μ) :
    IsOpen (bookActionFreeValueSet G μ) := by
  have hU : bookActionFreeValueSet G μ = (μ '' (bookActionFreeLocus G M)ᶜ)ᶜ := by
    ext t
    constructor
    · intro ht ht'
      obtain ⟨x,hx,rfl⟩ := ht'
      exact hx (ht x rfl)
    · intro ht x hx
      by_contra h
      exact ht ⟨x,h,hx⟩
  rw [hU]
  exact (hμ.isClosedMap _ (actual_book_nonfree_locus_isClosed (M:=M) C)).isOpen_compl

end Action

section Nearby
variable [MulAction G M] [TopologicalSpace M] [T2Space M] [ContinuousSMul G M]
  [MetricSpace F] [Finite I] [CompactSpace G]

include C in
/-- The actual whole-fibre freeness persists for every value in a
single true neighbourhood, including actual empty fibres. -/
theorem actual_book_proper_marked_nearby_fibres_free
    (μ : M → F) (hμ : IsProperMap μ) {c : F}
    (hc : ∀ x : M, μ x = c → ∀ g : G, g • x = x → g = 1) :
    ∃ ε > 0, ∀ t ∈ Metric.ball c ε, ∀ x : M, μ x = t → ∀ g : G, g • x = x → g = 1 := by
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (actual_book_free_values_isOpen_of_proper C μ hμ) c hc
  exact ⟨ε,hε,fun t ht => hsub ht⟩

end Nearby

end Cannas.ActualBookNearbyFree
