import CannasHarness.Chapter29ActualFacetMonomialRightInverse
import CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
namespace CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetMonomialRightInverse
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "G" => (↥A.indices → Circle)
local notation "T" => (K → Circle)
local notation "π" => facetActualOrbitProject A
local notation "ρ" => facetLevelRotation A
local notation "b" => facetPhaseNormal A
local notation "Mark" => FacetQuotientVertexMark A
local notation "s(" m ")" => facetActiveMonomialSection A (m).vertex (m).dual

theorem facetActualStockLevelRotation_one (x : Z) : ρ 1 x = x := by
  apply Subtype.ext
  funext i
  change ((1 : Circle) : ℂ) * x.val i = x.val i
  rw [Circle.coe_one,one_mul]

theorem facetActualStockLevelRotation_mul (g h : G) (x : Z) :
    ρ (g * h) x = ρ g (ρ h x) := by
  apply Subtype.ext
  funext i
  change ((g i * h i : Circle) : ℂ) * x.val i =
    (g i : ℂ) * ((h i : ℂ) * x.val i)
  rw [Circle.coe_mul,mul_assoc]

/-- The whole original coordinate torus acts on the unchanged H-orbit
quotient; commutativity transports the same original H-witness. -/
def facetActualQuotientStockRotation (g : G) : Q → Q :=
  Quotient.lift (fun x ↦ π (ρ g x)) (by
    intro x y h
    obtain ⟨k,hk,hr⟩ := (facetOrbitRel_iff A x y).mp h
    apply (facetActualOrbitProject_fiber_iff A _ _).mpr
    apply (facetOrbitRel_iff A _ _).mpr
    refine ⟨k,hk,?_⟩
    rw [← facetActualStockLevelRotation_mul, mul_comm k g,
      facetActualStockLevelRotation_mul,hr])

local notation "R" => facetActualQuotientStockRotation A

theorem facetActualQuotientStockRotation_project (g : G) (x : Z) :
    R g (π x) = π (ρ g x) := rfl

theorem facetActualQuotientStockRotation_one (x : Q) : R 1 x = x := by
  refine Quotient.inductionOn x fun z ↦ ?_
  change R 1 (π z) = π z
  rw [facetActualQuotientStockRotation_project,facetActualStockLevelRotation_one]

theorem facetActualQuotientStockRotation_mul (g h : G) (x : Q) :
    R (g * h) x = R g (R h x) := by
  refine Quotient.inductionOn x fun z ↦ ?_
  change R (g * h) (π z) = R g (R h (π z))
  simp only [facetActualQuotientStockRotation_project,facetActualStockLevelRotation_mul]

theorem facetActualQuotientStockRotation_eq_of_phaseNormal {g h : G} (e : b g = b h) (x : Q) :
    R g x = R h x := by
  refine Quotient.inductionOn x fun z ↦ ?_
  change R g (π z) = R h (π z)
  rw [facetActualQuotientStockRotation_project,facetActualQuotientStockRotation_project]
  apply (facetActualOrbitProject_fiber_iff A _ _).mpr
  apply (facetOrbitRel_iff A _ _).mpr
  refine ⟨g / h,?_,?_⟩
  · rw [map_div,e,div_self']
  · rw [← facetActualStockLevelRotation_mul,div_mul_cancel]

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)

/-- This uses an actual marked vertex available at the given q.
Its value is independent of the mark and the lift by the next theorem.
In particular the original action needs no added nonemptiness hypothesis. -/
def facetActualResidualRotation (t : T) (x : Q) : Q :=
  let m := facetQuotientActualMarkAt A hP hInt x
  R (s(m) t) x

local notation "Ares" => facetActualResidualRotation A hP hInt

theorem facetActualResidualRotation_of_lift (t : T) (g : G) (e : b g = t) (x : Q) :
    Ares t x = R g x := by
  unfold facetActualResidualRotation
  let m := facetQuotientActualMarkAt A hP hInt x
  exact facetActualQuotientStockRotation_eq_of_phaseNormal A
    ((facetActiveMonomialSection_rightInverse A m.vertex m.dual t).trans e.symm) x

theorem facetActualResidualRotation_eq_section (m : Mark) (t : T) (x : Q) :
    Ares t x = R (s(m) t) x :=
  facetActualResidualRotation_of_lift A hP hInt t (s(m) t)
    (facetActiveMonomialSection_rightInverse A m.vertex m.dual t) x

/-- The actual equivariance square for the unchanged monomial normal
map and literal projection from the same original affine zero level. -/
theorem facetActualResidualRotation_project (g : G) (x : Z) :
    Ares (b g) (π x) = π (ρ g x) :=
  (facetActualResidualRotation_of_lift A hP hInt (b g) g rfl (π x)).trans
    (facetActualQuotientStockRotation_project A g x)

theorem facetActualResidualRotation_one (x : Q) : Ares 1 x = x :=
  (facetActualResidualRotation_of_lift A hP hInt 1 1 (map_one b) x).trans
    (facetActualQuotientStockRotation_one A x)

theorem facetActualResidualRotation_mul (t u : T) (x : Q) :
    Ares (t * u) x = Ares t (Ares u x) := by
  let m := facetQuotientActualMarkAt A hP hInt x
  have he (v : T) : b (s(m) v) = v :=
    facetActiveMonomialSection_rightInverse A m.vertex m.dual v
  have htu : b (s(m) t * s(m) u) = t * u := by rw [map_mul,he t,he u]
  calc
    Ares (t * u) x = R (s(m) t * s(m) u) x :=
      facetActualResidualRotation_of_lift A hP hInt (t * u) _ htu x
    _ = R (s(m) t) (R (s(m) u) x) := facetActualQuotientStockRotation_mul A _ _ _
    _ = Ares t (Ares u x) := by
      rw [facetActualResidualRotation_eq_section A hP hInt m u x,
        facetActualResidualRotation_eq_section A hP hInt m t]

@[reducible]
def facetActualResidualMulAction : MulAction T Q where
  smul := Ares
  one_smul := facetActualResidualRotation_one A hP hInt
  mul_smul := facetActualResidualRotation_mul A hP hInt

theorem facetActualResidualRotation_unique (F : T → Q → Q)
    (hF : ∀ (g : G) (x : Z), F (b g) (π x) = π (ρ g x)) :
    F = Ares := by
  funext t x
  refine Quotient.inductionOn x fun z ↦ ?_
  let m := facetQuotientActualMarkAt A hP hInt (π z)
  have h := (hF (s(m) t) z).trans
    (facetActualResidualRotation_project A hP hInt (s(m) t) z).symm
  rwa [facetActiveMonomialSection_rightInverse A m.vertex m.dual t] at h

#print axioms facetActualStockLevelRotation_one
#print axioms facetActualStockLevelRotation_mul
#print axioms facetActualQuotientStockRotation_project
#print axioms facetActualQuotientStockRotation_one
#print axioms facetActualQuotientStockRotation_mul
#print axioms facetActualQuotientStockRotation_eq_of_phaseNormal
#print axioms facetActualResidualRotation_of_lift
#print axioms facetActualResidualRotation_eq_section
#print axioms facetActualResidualRotation_project
#print axioms facetActualResidualRotation_one
#print axioms facetActualResidualRotation_mul
#print axioms facetActualResidualMulAction
#print axioms facetActualResidualRotation_unique
end CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
