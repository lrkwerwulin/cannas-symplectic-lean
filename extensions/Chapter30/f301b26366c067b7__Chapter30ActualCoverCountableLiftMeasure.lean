import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Construct the source measure from actual countably many
injective Borel pieces, rather than defining it via the desired
finite-degree scalar identity. Every measurable injective set,
even one crossing the chosen pieces, has exactly its image mass. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30ActualCoverLiouville

variable {P N : Type*} [MeasurableSpace P] [MeasurableSpace N]

/-- Literal countable sum of pullbacks on the disjointed source
cover. The injectivity hypothesis is only needed in the theorems,
not in the definition of this measure. -/
def actualCountableCoverLiftMeasure (q : P→N) (ν : Measure N) (U : ℕ→Set P) :
    Measure P :=
  Measure.sum fun i=>
    Measure.map (Subtype.val : U i→P)
      ((Measure.comap (q ∘ (Subtype.val : U i→P)) ν).restrict
        ((Subtype.val : U i→P) ⁻¹' disjointed U i))

theorem actual_countable_cover_lift_exact_on_measurable_injective_set
    (q : P→N) (ν : Measure N) (U : ℕ→Set P)
    (hm : ∀ i,MeasurableSet (U i)) (hU : (⋃ i,U i)=univ)
    (he : ∀ i,MeasurableEmbedding (q ∘ (Subtype.val : U i→P)))
    {S : Set P} (hS : MeasurableSet S) (hinj : InjOn q S) :
    actualCountableCoverLiftMeasure q ν U S=ν (q '' S) := by
  let D := disjointed U
  have hDm (i : ℕ) : MeasurableSet (D i) := MeasurableSet.disjointed hm i
  have hDu (i : ℕ) : D i⊆U i := disjointed_subset U i
  have hDdis : Pairwise (Disjoint on D) := disjoint_disjointed U
  have hDall : (⋃ i,D i)=univ := iUnion_disjointed.trans hU
  have hs (i : ℕ) :
      (Measure.map (Subtype.val : U i→P)
        ((Measure.comap (q ∘ (Subtype.val : U i→P)) ν).restrict
          ((Subtype.val : U i→P) ⁻¹' D i))) S=ν (q '' (S∩D i)) := by
    let j : U i→P := Subtype.val
    let g : U i→N := q ∘ j
    have hj : Measurable j := measurable_subtype_coe
    have hpre : MeasurableSet (j ⁻¹' S ∩ j ⁻¹' D i) := (hj hS).inter (hj (hDm i))
    rw [Measure.map_apply hj hS,Measure.restrict_apply (hj hS),
      Measure.comap_apply g (he i).injective (fun _ hs=> (he i).measurableSet_image.mpr hs) ν hpre]
    congr 1
    ext x
    constructor
    · rintro ⟨a,⟨haS,haD⟩,rfl⟩
      exact ⟨a.val,⟨haS,haD⟩,rfl⟩
    · rintro ⟨p,⟨hpS,hpD⟩,rfl⟩
      exact ⟨⟨p,hDu i hpD⟩,⟨hpS,hpD⟩,rfl⟩
  have hIm (i : ℕ) :
      (q ∘ (Subtype.val : U i→P)) '' ((Subtype.val : U i→P) ⁻¹' (S∩D i))=q '' (S∩D i) := by
    ext t
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.val,ha,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,hDu i hp.2⟩,hp,rfl⟩
  have hM (i : ℕ) : MeasurableSet (q '' (S∩D i)) :=
    hIm i ▸ (he i).measurableSet_image.mpr (measurable_subtype_coe (hS.inter (hDm i)))
  have hPair : Pairwise (Disjoint on (fun i : ℕ=>q '' (S∩D i))) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro x ⟨a,ha,rfl⟩ ⟨b,hb,heq⟩
    have he' : a=b := hinj ha.1 hb.1 heq.symm
    exact disjoint_left.mp (hDdis hij) ha.2 (he' ▸ hb.2)
  have hiU : (⋃ i,q '' (S∩D i))=q '' S := by
    rw [←image_iUnion,←inter_iUnion,hDall,inter_univ]
  unfold actualCountableCoverLiftMeasure
  rw [Measure.sum_apply _ hS,←hiU,measure_iUnion hPair hM]
  exact tsum_congr hs

#print axioms actualCountableCoverLiftMeasure
#print axioms actual_countable_cover_lift_exact_on_measurable_injective_set
end CannasHarness.Smooth.Ch30ActualCoverLiouville
