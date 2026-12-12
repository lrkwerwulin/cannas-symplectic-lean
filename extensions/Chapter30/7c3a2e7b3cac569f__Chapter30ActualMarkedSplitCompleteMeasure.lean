import CannasHarness.Chapter30ActualMarkedSplitPhasePiece

/-! Globalize the local mass identity in one genuine fixed
split, without enlarging its domain. The countable Borel
owners are disjoint both in the full phase/slice coordinate
space and in the actual covering space. No divisor is used at
this step, even if the Borel subset is the complete product. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2050000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory MeasureTheory.Measure Module
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open CannasHarness.Chapter29StandardCircleProductManifold

section Countable
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- A countable partition is by Borel owners, not by whole
overlapping charts. Their images are still pairwise disjoint
because the chart from the actual fixed split is injective. -/
theorem actual_coarea_countable_piece_mass_assembly
    (e : OpenPartialHomeomorph E X) (ν : Measure E) (τ : Measure X)
    (U : ℕ→Set E) (hU : ∀ i,MeasurableSet (U i))
    (hSource : ∀ i,U i⊆e.source)
    (T : Set E) (hT : MeasurableSet T) (hCover : T⊆⋃ i,U i)
    (hLocal : ∀ i A,MeasurableSet A → A⊆U i → τ (e '' A)=ν A) :
    τ (e '' T)=ν T := by
  let A (i : ℕ) := disjointed U i∩T
  have hA (i : ℕ) : MeasurableSet (A i) := (MeasurableSet.disjointed hU i).inter hT
  have hSub (i : ℕ) : A i⊆U i := inter_subset_left.trans (disjointed_subset _ i)
  have hAS (i : ℕ) : A i⊆e.source := (hSub i).trans (hSource i)
  have hEq : (⋃ i,A i)=T := by
    unfold A
    rw [←iUnion_inter,iUnion_disjointed,inter_eq_right.mpr hCover]
  have hD : Pairwise (Disjoint on A) :=
    fun _ _ hij=>(disjoint_disjointed U hij).mono inter_subset_left inter_subset_left
  have hED : Pairwise (Disjoint on fun i=>e '' A i) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨x,hx,rfl⟩ ⟨x',hx',he⟩
    have hxy : x'=x := e.injOn (hAS j hx') (hAS i hx) he
    exact Set.disjoint_left.mp (hD hij) hx (hxy ▸ hx')
  have hEA (i : ℕ) : MeasurableSet (e '' A i) :=
    actual_coarea_partial_homeomorph_borel_image e _ (hA i) (hAS i)
  calc
    τ (e '' T) = τ (⋃ i,e '' A i) := by rw [←hEq,Set.image_iUnion]
    _ = ∑' i,τ (e '' A i) := measure_iUnion hED hEA
    _ = ∑' i,ν (A i) := by simp_rw [fun i=>hLocal i (A i) (hA i) (hSub i)]
    _ = ν T := by rw [←measure_iUnion hD hA,hEq]
end Countable

variable {I : Type} [Fintype I] {B X M : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "Z" => (TD×KS)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "bᵖ" => (actualStockMarkedPhaseBasis (I:=I))
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
local notation "Hᵖ" => (haarMeasure (⊤ : PositiveCompacts (I→Circle)))

variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  (W : ActualNativeMomentWindow ψ B X)
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(CircleProductModel I→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (CircleProductModel I→L[ℝ]ℝ)) X
      ((CircleProductModel I→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (CircleProductModel I→L[ℝ]ℝ)) ∞)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(CircleProductModel I→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)
  {J : Type*} [Fintype J] [DecidableEq J]
  (d : Basis J ℝ (ActualStandardLevelCoordinates B (CircleProductModel I→L[ℝ]ℝ)))
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]
  [DecidableEq I] [MeasurableSpace M] [MeasurableSpace ((I→Circle)×X)] [BorelSpace ((I→Circle)×X)]

include hμ hFirst in
/-- The SAME adapted upstairs mass on every Borel subset of
the actual fixed split, identified as the actual product
Haar measure with the fixed-clock slice density. -/
theorem actual_marked_fixed_split_complete_weighted_mass
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) (τ : Measure (G×X))
    (hSheet : ∀ S : Set (G×X),MeasurableSet S → InjOn W.ambient S →
      τ S=η.measure (W.ambient '' S))
    (T : Set (G×Z)) (hT : MeasurableSet T) (hSub : T⊆univ×ˢ a.target) :
    τ (actualCoareaGroupSliceParam a '' T) =
      ∫⁻ v in T,actualCoareaReducedCoordinateDensity W a μ hμ hᵐ hFirst d v.2
        ∂(Hᵖ.prod (((actualCoareaContinuousDualBasis bᵖ).addHaar).prod d.addHaar)) := by
  classical
  letI : ProperSpace TD := FiniteDimensional.proper ℝ TD
  let e : OpenPartialHomeomorph (G×Z) (G×X) := actualCoareaGroupSliceParam a
  let ρ := actualCoareaReducedCoordinateDensity W a μ hμ hᵐ hFirst d
  let p := Hᵖ.prod (((actualCoareaContinuousDualBasis bᵖ).addHaar).prod d.addHaar)
  let ν := p.withDensity (fun v : G×Z=>ρ v.2)
  by_cases hn : T.Nonempty
  · choose P hP using fun x : T=>exists_actual_marked_fixed_split_phase_piece W a d x.val (hSub x.property).2
    let U (x : T) := ((P x).coordOpen:Set (G×Z))
    have hCover : T⊆⋃ x,U x := fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,hP ⟨x,hx⟩⟩
    obtain ⟨C,hC,hCT⟩ := (HereditarilyLindelofSpace.isLindelof T).elim_countable_subcover U
      (fun x=>(P x).coordOpen.isOpen) hCover
    obtain ⟨x,hx⟩ := hn
    obtain ⟨u,hu,_⟩ := mem_iUnion₂.mp (hCT hx)
    obtain ⟨k,hk⟩ := hC.exists_eq_range ⟨u,hu⟩
    rw [hk,biUnion_range] at hCT
    have hLocal (i : ℕ) (A : Set (G×Z)) (hA : MeasurableSet A) (hS : A⊆U (k i)) :
        τ (e '' A)=ν A := by
      change τ (e '' A)=(p.withDensity (fun v : G×Z=>ρ v.2)) A
      rw [withDensity_apply _ hA]
      exact actual_marked_fixed_split_phase_piece_mass W a μ hμ hFirst d η hω τ hSheet (P (k i)) A hA hS
    have hSrc (i : ℕ) : U (k i)⊆e.source := (P (k i)).coordOpen_subset
    have he := actual_coarea_countable_piece_mass_assembly e ν τ (fun i=>U (k i))
      (fun i=>(P (k i)).coordOpen.isOpen.measurableSet) hSrc T hT hCT hLocal
    change τ (e '' T)=_
    exact he.trans (withDensity_apply _ hT)
  · have he := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he,Set.image_empty,measure_empty]
    simp

#print axioms actual_coarea_countable_piece_mass_assembly
#print axioms actual_marked_fixed_split_complete_weighted_mass
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
