import CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Metric Module MeasureTheory
open scoped ContDiff Interval Topology
namespace CannasHarness.Chapter28ActualGeneratingPotentialCommonCorner
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualFiniteRadiusBoxes
open CannasHarness.Chapter28ActualNamedJointSquaredRadius
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualClosedConvexRadialPotential
open CannasHarness.Chapter28ActualGaugeCornerExteriorClosure
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "V" => (CircleProductModel N→L[ℝ]ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "Y" => ActualMixedMomentCoordinates J
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Dₛ" => actualGeneratingPotentialSubcorner

omit [Fintype N] in
/-- A smaller positive pair of radii gives a literal subset
of the same closed physical corner. The squares retain their sign. -/
theorem actualGeneratingPotentialSubcorner_mono
    (S:Finset I) (p:Y S) {r ε r' ε':ℝ} (hr:0≤r) (hrr:r≤r') (he:ε≤ε') :
    Dₛ S p r ε⊆Dₛ S p r' ε' := by
  intro u hu
  refine ⟨closedBall_subset_closedBall (by linarith only [he]) hu.1,
    closedBall_subset_closedBall hrr hu.2.1,?_⟩
  apply (actualIntervalProduct_mem _ _ _).mpr
  intro i
  obtain ⟨h₀,h₁⟩ := (actualIntervalProduct_mem _ _ _).mp hu.2.2 i
  have hsq : r^2≤r'^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hrr) (add_nonneg hr (hr.trans hrr))]
  exact ⟨h₀,h₁.trans hsq⟩

/-- Arbitrarily shrinking to a new positive-radius common corner
does not lose the genuine relative neighborhood of the very same
attained value. An old witnessed value supplies nonnegative squared
slots; no assertion about the sides outside the true image is used. -/
theorem actualGeneratingPotentialSubcorner_relativeCover_resize
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c ν:V) (U U':Set V) (hU:U'⊆U)
    (r₀ ε₀ r ε:ℝ) (hr:0<r) (he:0<ε)
    (hp:(actualStockMixedMomentEncode S R c ν).2=0)
    (hOld:∃O:Set V,IsOpen O ∧ ν∈O ∧ O∩U⊆actualStockMixedMomentRead S R c ''
      Dₛ S (actualStockMixedMomentEncode S R c ν) r₀ ε₀) :
    ∃O:Set V,IsOpen O ∧ ν∈O ∧ O∩U'⊆actualStockMixedMomentRead S R c ''
      Dₛ S (actualStockMixedMomentEncode S R c ν) r ε := by
  let Eₘ := actualStockMixedMomentEncode S R c
  let Rₘ := actualStockMixedMomentRead S R c
  let p := Eₘ ν
  obtain ⟨O,hO,hν,hC⟩ := hOld
  obtain ⟨K,hK,hpK,hQ⟩ := exists_actualJointSquaredBox_relativeNeighborhood
    (I:=ActualCollapsedIndex S) p.1 r hr
  have hpK' : p∈K := by
    rwa [show p=(p.1,0) from Prod.ext rfl hp]
  let O' := O∩Eₘ ⁻¹' (K∩ball p (ε/2))
  refine ⟨O',hO.inter ((hK.inter isOpen_ball).preimage (actualStockMixedMomentEncode_continuous S R c)),
    ⟨hν,hpK',mem_ball_self (half_pos he)⟩,?_⟩
  intro v hv
  obtain ⟨u,hu,huv⟩ := hC ⟨hv.1.1,hU hv.2⟩
  have huE : u=Eₘ v :=
    (actualStockMixedMomentEncode_read S R c u).symm.trans (congrArg Eₘ huv)
  have huK : u∈K∩ball p (ε/2) := by
    rw [huE]
    exact hv.1.2
  have hu₀ (i:ActualCollapsedIndex S) : 0≤u.2 i :=
    ((actualIntervalProduct_mem _ _ _).mp hu.2.2 i).1
  exact ⟨u,⟨ball_subset_closedBall huK.2,hQ ⟨huK.1,hu₀⟩⟩,huv⟩

/-- Restrict each original potential's actual derivative to the
same true corner, without changing that potential. -/
theorem actualStockCornerGeneratingPotential_withinDerivative_on_subcorner
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (p:Y S) (ℓ:Y S→Uᵃ)
    (D U:Set (Y S)) (hDU:D⊆U) (hD:UniqueDiffOn ℝ D)
    (hDer:∀u∈U,HasFDerivWithinAt (actualStockCornerGeneratingPotential S R p ℓ)
      (actualRadialOneFormCovector (actualStockGaugeAngleForm S R ℓ u)) U u) :
    ∀u∈D,fderivWithin ℝ (actualStockCornerGeneratingPotential S R p ℓ) D u=
      actualRadialOneFormCovector (actualStockGaugeAngleForm S R ℓ u) := by
  intro u hu
  exact ((hDer u (hDU hu)).mono hDU).fderivWithin (hD u hu)

/-- The normalized *literal integrals* add. The equality of angles
is used only on the same convex closed domain; every point of the
actual integration segment remains there, including its endpoints. -/
theorem actualStockCornerGeneratingPotential_add_on
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (p:Y S) (D:Set (Y S)) (hD:Convex ℝ D) (hp:p∈D)
    (a b w:Y S→Uᵃ) (ha:ContDiffOn ℝ ∞ a D) (hb:ContDiffOn ℝ ∞ b D)
    (hAdd:EqOn w (fun u↦b u+a u) D) :
    EqOn (actualStockCornerGeneratingPotential S R p w)
      (fun u↦actualStockCornerGeneratingPotential S R p b u+
        actualStockCornerGeneratingPotential S R p a u) D := by
  intro x hx
  let k (ℓ:Y S→Uᵃ) (t:ℝ) : ℝ :=
    actualClosedConvexPotentialIntegrand (actualStockGaugeAngleForm S R ℓ) p (x,t)
  have hs : MapsTo (fun t:ℝ↦(x,t)) (Icc (0:ℝ) 1) (D×ˢIcc (0:ℝ) 1) := fun _ ht↦⟨hx,ht⟩
  have hK (ℓ:Y S→Uᵃ) (hℓ:ContDiffOn ℝ ∞ ℓ D) :
      IntervalIntegrable (k ℓ) volume (0:ℝ) 1 := by
    have hα : ContDiffOn ℝ ∞ (actualStockGaugeAngleForm S R ℓ) D :=
      (actualStockGaugeAngleFormOperator S R).contDiff.comp_contDiffOn hℓ
    have hA := (actualClosedConvexPotentialIntegrand_smooth D hD
      (actualStockGaugeAngleForm S R ℓ) hα p hp).continuousOn
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hA.comp (continuous_const.prodMk continuous_id).continuousOn hs
  change (∫t : ℝ in 0..1,k w t)=(∫t : ℝ in 0..1,k b t)+(∫t : ℝ in 0..1,k a t)
  rw [← intervalIntegral.integral_add (hK b hb) (hK a ha)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hpt := actualConvexRadialPoint_mem D hD p x hp hx t ht
  have he := hAdd hpt
  simp only [k,actualClosedConvexPotentialIntegrand,actualStockGaugeAngleForm,Function.comp_apply,he,_root_.map_add,
    _root_.add_apply]

#print axioms actualGeneratingPotentialSubcorner_mono
#print axioms actualGeneratingPotentialSubcorner_relativeCover_resize
#print axioms actualStockCornerGeneratingPotential_withinDerivative_on_subcorner
#print axioms actualStockCornerGeneratingPotential_add_on
end CannasHarness.Chapter28ActualGeneratingPotentialCommonCorner
