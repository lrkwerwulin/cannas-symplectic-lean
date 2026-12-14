import CannasHarness.Chapter25ActualHopfNativeFibreGroupoid
import CannasHarness.Chapter25ActualHopfEquatorialTransition

/-! Genuine native principal atlas transitions for the original round
Hopf example. The base is the actual cap intersection and the group is
the original radian circle. The full product change agrees with the
original cap inverses, and its transition function obeys the cocycle. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativePrincipalTransitions
open Set Function
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter24WeightedActualProjectivization (circleLevelAction)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfEquatorialTransition
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph
open CannasHarness.Chapter25ActualHopfNativeFibreProduct
open CannasHarness.Chapter25ActualHopfNativeFibreGroupoid
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace hopfUnitPhaseChartedSpace
  actualHopfRadianGroupChartedSpace actualHopfFibrePairChartedSpace
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR

def actualHopfNativeCapOverlap (i j : Fin 2) : TopologicalSpace.Opens HopfS2 :=
  ⟨cap i ∩ cap j,(actualCaps_open i).inter (actualCaps_open j)⟩

local notation "O" => actualHopfNativeCapOverlap

def actualHopfOverlapLeft (i j : Fin 2) (b : O i j) : hopfCapOpen i := ⟨b.val,b.property.1⟩
def actualHopfOverlapRight (i j : Fin 2) (b : O i j) : hopfCapOpen j := ⟨b.val,b.property.2⟩
def actualHopfOverlapSwap (i j : Fin 2) (b : O i j) : O j i := ⟨b.val,b.property.2,b.property.1⟩

private theorem actualHopfOverlapSwap_contMDiff (i j : Fin 2) :
    ContMDiff (M' := ↥(O j i)) IB IB ∞ (actualHopfOverlapSwap i j) := by
  rw [← ContMDiff.subtypeVal_comp_iff (U := O j i)]
  exact contMDiff_subtype_val (U := O i j)

private def actualHopfOverlapSectionArrow (i j : Fin 2) (b : O i j) : ActualHopfFibrePair :=
  ⟨(actualCapSection j (actualHopfOverlapRight i j b),actualCapSection i (actualHopfOverlapLeft i j b)),by
    change actualHopfRound (actualCapSection j (actualHopfOverlapRight i j b)) =
      actualHopfRound (actualCapSection i (actualHopfOverlapLeft i j b))
    calc
      _ = b.val := actualCapSection_projection j (actualHopfOverlapRight i j b)
      _ = _ := (actualCapSection_projection i (actualHopfOverlapLeft i j b)).symm⟩

/-- The phase of the genuine arrow from the j section to the i section.
It converts i-fibre coordinates into j-fibre coordinates. -/
def actualHopfOverlapRadianPhase (i j : Fin 2) (b : O i j) : RadianGroup :=
  actualHopfArrowPhase (actualHopfOverlapSectionArrow i j b)

theorem actualHopfOverlapRadianPhase_contMDiff (i j : Fin 2) :
    ContMDiff IB IR ∞ (actualHopfOverlapRadianPhase i j) := by
  have hle : O i j ≤ hopfCapOpen i := fun _ h => h.1
  have hre : O i j ≤ hopfCapOpen j := fun _ h => h.2
  have hl : ContMDiff (M' := ↥(hopfCapOpen i)) IB IB ∞ (actualHopfOverlapLeft i j) :=
    contMDiff_inclusion hle
  have hr : ContMDiff (M' := ↥(hopfCapOpen j)) IB IB ∞ (actualHopfOverlapRight i j) :=
    contMDiff_inclusion hre
  exact actualHopfArrowPhase_contMDiff.comp
    ((actualHopfFibrePair_contMDiff_iff IB (actualHopfOverlapSectionArrow i j)).2
      ⟨(actualCapSection_contMDiff j).comp hr,(actualCapSection_contMDiff i).comp hl⟩)

theorem actualHopfOverlapRadianPhase_id (i : Fin 2) (b : O i i) :
    actualHopfOverlapRadianPhase i i b = 1 := by
  let x := actualCapSection i (actualHopfOverlapLeft i i b)
  have h : actualHopfOverlapSectionArrow i i b = actualHopfArrowId x := by
    apply Subtype.ext
    rfl
  rw [actualHopfOverlapRadianPhase,h,actualHopfArrowPhase_id]

theorem actualHopfOverlapRadianPhase_cocycle (i j k : Fin 2) (b : HopfS2)
    (hi : b ∈ cap i) (hj : b ∈ cap j) (hk : b ∈ cap k) :
    actualHopfOverlapRadianPhase i k ⟨b,hi,hk⟩ =
      actualHopfOverlapRadianPhase i j ⟨b,hi,hj⟩ * actualHopfOverlapRadianPhase j k ⟨b,hj,hk⟩ := by
  let ab : ActualHopfComposable :=
    ⟨(actualHopfOverlapSectionArrow j k ⟨b,hj,hk⟩,
      actualHopfOverlapSectionArrow i j ⟨b,hi,hj⟩),rfl⟩
  have h : actualHopfArrowCompose ab = actualHopfOverlapSectionArrow i k ⟨b,hi,hk⟩ := by
    apply Subtype.ext
    rfl
  have hc := actualHopfArrowPhase_comp ab
  rw [h] at hc
  exact hc

private theorem actualHopfOverlapRadianPhase_cancel (i j : Fin 2) (b : O i j) :
    actualHopfOverlapRadianPhase i j b * actualHopfOverlapRadianPhase j i (actualHopfOverlapSwap i j b) = 1 :=
  (actualHopfOverlapRadianPhase_cocycle i j i b.val b.property.1 b.property.2 b.property.1).symm.trans
    (actualHopfOverlapRadianPhase_id i ⟨b.val,b.property.1,b.property.1⟩)

private theorem actualHopfProductMultiply_contMDiff {i j : Fin 2} (f : O i j → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) :
    ContMDiff IBR IBR ∞ (fun p : O i j × RadianGroup => (p.1,p.2 * f p.1)) :=
  contMDiff_fst.prodMk (actualHopfRadianGroup_mul_contMDiff.comp
    (contMDiff_snd.prodMk (hf.comp contMDiff_fst)))

/-- The entire native product transition on the literal common base.
Its inverse is multiplication by the reverse transition phase. -/
def actualHopfNativeProductTransition (i j : Fin 2) :
    Diffeomorph IBR IBR (O i j × RadianGroup) (O i j × RadianGroup) ∞ where
  toEquiv := {
    toFun := fun p => (p.1,p.2 * actualHopfOverlapRadianPhase i j p.1)
    invFun := fun p => (p.1,p.2 * actualHopfOverlapRadianPhase j i (actualHopfOverlapSwap i j p.1))
    left_inv := by
      intro p
      refine Prod.ext ?_ ?_
      · rfl
      · change (p.2 * actualHopfOverlapRadianPhase i j p.1) *
          actualHopfOverlapRadianPhase j i (actualHopfOverlapSwap i j p.1) = p.2
        rw [mul_assoc,actualHopfOverlapRadianPhase_cancel,mul_one]
    right_inv := by
      intro p
      refine Prod.ext ?_ ?_
      · rfl
      · change (p.2 * actualHopfOverlapRadianPhase j i (actualHopfOverlapSwap i j p.1)) *
          actualHopfOverlapRadianPhase i j p.1 = p.2
        have h : actualHopfOverlapRadianPhase j i (actualHopfOverlapSwap i j p.1) *
            actualHopfOverlapRadianPhase i j p.1 = 1 :=
          actualHopfOverlapRadianPhase_cancel j i (actualHopfOverlapSwap i j p.1)
        rw [mul_assoc,h,mul_one] }
  contMDiff_toFun := actualHopfProductMultiply_contMDiff _ (actualHopfOverlapRadianPhase_contMDiff i j)
  contMDiff_invFun := actualHopfProductMultiply_contMDiff _
    ((actualHopfOverlapRadianPhase_contMDiff j i).comp (actualHopfOverlapSwap_contMDiff i j))

theorem actualHopfNativeProductTransition_formula (i j : Fin 2) (p : O i j × RadianGroup) :
    actualHopfNativeProductTransition i j p =
      (p.1,p.2 * actualHopfOverlapRadianPhase i j p.1) := rfl

private theorem actualHopfCapInverse_eq_rotate (i : Fin 2) (b : hopfCapOpen i) (g : RadianGroup) :
    ((actualCapDiffeomorph i).symm (b,actualHopfRadianPhaseDiffeomorph g)).val =
      rotate g (actualCapSection i b) :=
  (actualHopfRotate_eq_phaseScale g (actualCapSection i b)).symm

/-- The two actual, already verified cap inverses give the identical
point after changing the full radian product coordinate. -/
theorem actualHopfNativeProductTransition_compat (i j : Fin 2) (p : O i j × RadianGroup) :
    ((actualCapDiffeomorph j).symm
      (actualHopfOverlapRight i j p.1,
        actualHopfRadianPhaseDiffeomorph (actualHopfNativeProductTransition i j p).2)).val =
    ((actualCapDiffeomorph i).symm
      (actualHopfOverlapLeft i j p.1,actualHopfRadianPhaseDiffeomorph p.2)).val := by
  rw [actualHopfNativeProductTransition_formula,actualHopfCapInverse_eq_rotate,actualHopfCapInverse_eq_rotate]
  have h : rotate (actualHopfOverlapRadianPhase i j p.1)
      (actualCapSection j (actualHopfOverlapRight i j p.1)) =
      actualCapSection i (actualHopfOverlapLeft i j p.1) :=
    actualHopfArrowPhase_sends (actualHopfOverlapSectionArrow i j p.1)
  letI := circleLevelAction unitWeights unitLevel
  change (p.2 * actualHopfOverlapRadianPhase i j p.1) •
      actualCapSection j (actualHopfOverlapRight i j p.1) =
    p.2 • actualCapSection i (actualHopfOverlapLeft i j p.1)
  rw [mul_smul]
  exact congrArg (fun z : HopfS3 => p.2 • z) h

theorem actualHopfNativeProductTransition_cocycle (i j k : Fin 2) (b : HopfS2)
    (hi : b ∈ cap i) (hj : b ∈ cap j) (hk : b ∈ cap k) (g : RadianGroup) :
    (actualHopfNativeProductTransition j k
      (⟨b,hj,hk⟩,(actualHopfNativeProductTransition i j (⟨b,hi,hj⟩,g)).2)).2 =
    (actualHopfNativeProductTransition i k (⟨b,hi,hk⟩,g)).2 := by
  simp only [actualHopfNativeProductTransition_formula]
  rw [actualHopfOverlapRadianPhase_cocycle i j k b hi hj hk,mul_assoc]

/-- Exact agreement with the already computed southern-to-northern scalar;
the new intrinsic phase does not change the original sign. -/
theorem actualHopfNativeSouthNorthRadianPhase (b : HopfOverlap) :
    (actualHopfRadianPhaseDiffeomorph
      (actualHopfOverlapRadianPhase 1 0 ⟨b.val,b.property.2,b.property.1⟩)).val =
      baseComplex b.val / (‖baseComplex b.val‖ : ℂ) := by
  let g := actualHopfRadianPhaseDiffeomorph.symm (transition b)
  let a := actualHopfOverlapSectionArrow 1 0 ⟨b.val,b.property.2,b.property.1⟩
  have hr : rotate g (actualCapSection 0 (northBase b)) = actualCapSection 1 (southBase b) := by
    rw [actualHopfRotate_eq_phaseScale]
    change unitPhaseScale (actualHopfRadianPhaseDiffeomorph g) _ = _
    rw [show actualHopfRadianPhaseDiffeomorph g = transition b from
      actualHopfRadianPhaseDiffeomorph.apply_symm_apply (transition b)]
    exact (actual_south_section_is_transition_times_north b).symm
  have he : g = actualHopfArrowPhase a := (actualHopfArrowPhase_eq_iff a g).2 hr
  change (actualHopfRadianPhaseDiffeomorph (actualHopfArrowPhase a)).val = _
  rw [← he]
  exact (congrArg Subtype.val (actualHopfRadianPhaseDiffeomorph.apply_symm_apply (transition b))).trans
    (actual_overlap_transition_phase b)

#print axioms actualHopfOverlapRadianPhase_contMDiff
#print axioms actualHopfOverlapRadianPhase_id
#print axioms actualHopfOverlapRadianPhase_cocycle
#print axioms actualHopfNativeProductTransition
#print axioms actualHopfNativeProductTransition_compat
#print axioms actualHopfNativeProductTransition_cocycle
#print axioms actualHopfNativeSouthNorthRadianPhase
end CannasHarness.Chapter25ActualHopfNativePrincipalTransitions
