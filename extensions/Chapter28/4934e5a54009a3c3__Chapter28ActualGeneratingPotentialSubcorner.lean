import CannasHarness.Chapter28ActualGaugeCornerRegularMeridian

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Metric Module
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualFiniteRadiusBoxes
open CannasHarness.Chapter28ActualNamedJointSquaredRadius
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualGaugeCornerRegularMeridian

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "V" => (CircleProductModel N→L[ℝ]ℝ)
local notation "Y" => ActualMixedMomentCoordinates J

omit [Fintype N] in
/-- The smaller actual closed corner used for the radial integral.
The half radius is in the same original encoded moment variables. -/
def actualGeneratingPotentialSubcorner (S:Finset I) (p:Y S) (r ε:ℝ) : Set (Y S) :=
  closedBall p (ε/2)∩actualJointSquaredBox (ActualCollapsedIndex S) (closedBall p.1 r) r

omit [Fintype N] in
theorem actualGeneratingPotentialSubcorner_data
    (S:Finset I) (p:Y S) (r ε:ℝ) (hr:0<r) (he:0<ε) (hp:p.2=0) :
    let Q := actualJointSquaredBox (ActualCollapsedIndex S) (closedBall p.1 r) r
    let U := ball p ε∩Q
    let D := actualGeneratingPotentialSubcorner S p r ε
    IsClosed D ∧ Convex ℝ D ∧ (interior D).Nonempty ∧ D⊆U ∧ p∈D ∧ UniqueDiffOn ℝ D := by
  intro Q U D
  let K := ActualCollapsedIndex S
  have hClQ : IsClosed Q := isClosed_closedBall.prod (actualIntervalProduct_closed K _ _)
  have hCvQ : Convex ℝ Q := (convex_closedBall _ _).prod (actualIntervalProduct_convex K _ _)
  have hCvD : Convex ℝ D := (convex_closedBall _ _).inter hCvQ
  have hQ : p∈Q := by
    refine ⟨mem_closedBall_self hr.le,?_⟩
    rw [hp]
    exact (actualIntervalProduct_mem _ _ _).mpr (fun _↦by exact ⟨le_rfl,sq_nonneg r⟩)
  obtain ⟨_,hInt,_,_⟩ := actualGaugeCornerBox_dense_interior S p r (ε/2) hr (half_pos he) hp
  have hS : ball p (ε/2)∩Q⊆D := fun _ h↦⟨ball_subset_closedBall h.1,h.2⟩
  have hIntD : (interior D).Nonempty := hInt.mono (interior_mono hS)
  exact ⟨isClosed_closedBall.inter hClQ,hCvD,hIntD,
    fun _ h↦⟨closedBall_subset_ball (half_lt_self he) h.1,h.2⟩,
    ⟨mem_closedBall_self (half_pos he).le,hQ⟩,uniqueDiffOn_convex hCvD hIntD⟩

/-- The closed corner still covers a relative open neighborhood of
 the same attained value: use the original affine inverse and the
 smaller ordinary ball, not a new or idealized moment domain. -/
theorem actualGeneratingPotentialSubcorner_relativeCover
    (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c ν:V) (Y₀:Set V) (r ε:ℝ) (he:0<ε) :
    let Eₘ := actualStockMixedMomentEncode S R c
    let Rₘ := actualStockMixedMomentRead S R c
    let p := Eₘ ν
    let Q := actualJointSquaredBox (ActualCollapsedIndex S) (closedBall p.1 r) r
    let U := ball p ε∩Q
    let D := actualGeneratingPotentialSubcorner S p r ε
    (∃O:Set V,IsOpen O ∧ ν∈O ∧ O∩Y₀⊆Rₘ '' U)→
      ∃O:Set V,IsOpen O ∧ ν∈O ∧ O∩Y₀⊆Rₘ '' D := by
  intro Eₘ Rₘ p Q U D h
  obtain ⟨O,hO,hν,hL⟩ := h
  let O' := O∩(Eₘ ⁻¹' ball p (ε/2))
  have hE : Continuous Eₘ := actualStockMixedMomentEncode_continuous S R c
  refine ⟨O',hO.inter (isOpen_ball.preimage hE),⟨hν,mem_ball_self (half_pos he)⟩,?_⟩
  intro v hv
  obtain ⟨x,hx,hxv⟩ := hL ⟨hv.1.1,hv.2⟩
  have hx' : x=Eₘ v := (actualStockMixedMomentEncode_read S R c x).symm.trans (congrArg Eₘ hxv)
  have hxB : x∈closedBall p (ε/2) := by
    rw [hx']
    exact ball_subset_closedBall hv.1.2
  exact ⟨x,⟨hxB,hx.2⟩,hxv⟩

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restrict a literal exterior-closed form to a smaller true
within domain that still has unique derivatives. -/
theorem actualStockGaugeExteriorClosed_restrict
    (U D:Set E) (hDU:D⊆U) (hUn:UniqueDiffOn ℝ D) (α:E→E [⋀^Fin 1]→L[ℝ]ℝ)
    (hα:ContDiffOn ℝ ∞ α U) (hCl:∀u∈U,extDerivWithin α U u=0) :
    ContDiffOn ℝ ∞ α D ∧ ∀u∈D,extDerivWithin α D u=0 := by
  refine ⟨hα.mono hDU,?_⟩
  intro u hu
  have hD := (((hα.differentiableOn (by simp)) u (hDU hu)).hasFDerivWithinAt).mono hDU
  rw [extDerivWithin,hD.fderivWithin (hUn u hu)]
  exact hCl u (hDU hu)

#print axioms actualGeneratingPotentialSubcorner_data
#print axioms actualGeneratingPotentialSubcorner_relativeCover
#print axioms actualStockGaugeExteriorClosed_restrict
end CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
