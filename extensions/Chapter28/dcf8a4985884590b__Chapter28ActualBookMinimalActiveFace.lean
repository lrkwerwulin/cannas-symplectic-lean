import Mathlib.Analysis.Convex.Extreme
import CannasHarness.Chapter29FiniteFacetSupportPolar

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
open Set Module
namespace CannasHarness.Chapter28ActualBookMinimalActiveFace
open CannasHarness.Chapter29FiniteFacetSupportPolar

variable {F E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "V" => (E →L[ℝ] ℝ)
variable (normal : F → E) (bound : F → ℝ) (rows : Finset F)
local notation "P" => finiteHalfspacePolytope normal bound rows

/-- The subset cut out inside the literal finite half-space intersection by
equalities for precisely the rows tight at the specified center. -/
def actualFiniteActiveFace (q : V) : Set V :=
  {x | x ∈ P ∧ ∀ f ∈ rows, q (normal f) = bound f → x (normal f) = bound f}

local notation "C" => actualFiniteActiveFace normal bound rows

theorem actualFiniteActiveFace_center (q : V) (hq : q ∈ P) : q ∈ C q :=
  ⟨hq,fun _ _ h ↦ h⟩

theorem actualFiniteActiveFace_compact (hP : IsCompact P) (q : V) :
    IsCompact (C q) := by
  let T : Set V := ⋂ f, ⋂ (_ : f ∈ rows), ⋂ (_ : q (normal f) = bound f),
    {x | x (normal f) = bound f}
  have hT : IsClosed T := isClosed_iInter fun f ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (ContinuousLinearMap.apply ℝ ℝ (normal f)).continuous continuous_const
  have he : C q = P ∩ T := by
    ext x
    simp only [actualFiniteActiveFace,T,mem_setOf_eq,mem_inter_iff,mem_iInter]
  exact he ▸ hP.inter_right hT

theorem actualFiniteActiveFace_convex (q : V) : Convex ℝ (C q) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_,?_⟩
  · intro f hf
    change a * x (normal f) + b * y (normal f) ≤ bound f
    calc
      _ ≤ a * bound f + b * bound f :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.1 f hf) ha)
          (mul_le_mul_of_nonneg_left (hy.1 f hf) hb)
      _ = _ := by rw [←add_mul,hab,one_mul]
  · intro f hf hq
    change a * x (normal f) + b * y (normal f) = bound f
    rw [hx.2 f hf hq,hy.2 f hf hq,←add_mul,hab,one_mul]

theorem actualFiniteActiveFace_isExtreme (q : V) : IsExtreme ℝ P (C q) := by
  refine ⟨fun _ h ↦ h.1,?_⟩
  rintro x hx y hy _ hz ⟨a,b,ha,hb,hab,rfl⟩
  refine ⟨hx,fun f hf hq ↦ ?_⟩
  have hEq := hz.2 f hf hq
  change a * x (normal f) + b * y (normal f) = bound f at hEq
  by_contra hne
  have hx' := mul_lt_mul_of_pos_left (lt_of_le_of_ne (hx f hf) hne) ha
  have hy' := mul_le_mul_of_nonneg_left (hy f hf) hb.le
  have hlt : a * x (normal f) + b * y (normal f) < bound f := calc
    _ < a * bound f + b * bound f := add_lt_add_of_lt_of_le hx' hy'
    _ = _ := by rw [←add_mul,hab,one_mul]
  exact hlt.ne hEq

/-- From each point of the active face, the center lies strictly
between it and another point of that same face. Inactive rows
stay feasible by the actual finite-slack theorem. -/
theorem actualFiniteActiveFace_center_between (q x : V) (hq : q ∈ P) (hx : x ∈ C q) :
    ∃ y ∈ C q, q ∈ openSegment ℝ x y := by
  have hvan (f : F) (hf : f ∈ rows) (he : q (normal f) = bound f) :
      (q - x) (normal f) = 0 := by
    change q (normal f) - x (normal f) = 0
    rw [he,hx.2 f hf he,sub_self]
  obtain ⟨r,hr,hR⟩ := nativeFiniteFeasibleDirection normal bound rows q (q-x) hq
    (fun f hf he ↦ (hvan f hf he).le)
  let t : ℝ := r/2
  have ht : 0 < t := by dsimp [t]; linarith
  have htr : t < r := by dsimp [t]; linarith
  let y : V := q + t • (q-x)
  have hy : y ∈ C q := by
    refine ⟨hR t ⟨ht.le,htr⟩,fun f hf he ↦ ?_⟩
    change q (normal f) + t * (q - x) (normal f) = bound f
    rw [hvan f hf he,mul_zero,add_zero,he]
  refine ⟨y,hy,t/(1+t),1/(1+t),by positivity,by positivity,?_,?_⟩
  · field_simp; ring
  · ext z
    change t/(1+t) * x z + 1/(1+t) * (q z + t*(q z-x z)) = q z
    field_simp; ring

/-- This is truly the smallest convex extreme face of the original
polytope containing the center, not just a convenient closed subset. -/
theorem actualFiniteActiveFace_least (q : V) (hq : q ∈ P) {A : Set V}
    (hA : IsExtreme ℝ P A) (hqA : q ∈ A) : C q ⊆ A := by
  intro x hx
  obtain ⟨y,hy,hqxy⟩ := actualFiniteActiveFace_center_between normal bound rows q x hq hx
  exact hA.left_mem_of_mem_openSegment hx.1 hy.1 hqA hqxy

theorem actualFiniteActiveFace_extremePoints_eq (q : V) :
    (C q).extremePoints ℝ = C q ∩ Set.extremePoints ℝ P :=
  (actualFiniteActiveFace_isExtreme normal bound rows q).extremePoints_eq

#print axioms actualFiniteActiveFace_compact
#print axioms actualFiniteActiveFace_convex
#print axioms actualFiniteActiveFace_center_between
#print axioms actualFiniteActiveFace_least
#print axioms actualFiniteActiveFace_extremePoints_eq
end CannasHarness.Chapter28ActualBookMinimalActiveFace
