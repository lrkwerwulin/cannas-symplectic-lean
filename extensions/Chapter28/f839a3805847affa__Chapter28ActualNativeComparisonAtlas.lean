import CannasHarness.Chapter28ActualRepeatedSaturatedComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualRepeatedSaturatedComparison

variable {ι G V E F M P:Type} [TopologicalSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "C" => PartialDiffeomorph I₀ I₁ M P ∞
local notation "T" => PartialDiffeomorph I₁ I₁ P P ∞

/-- An indexed family of actual comparisons of the SAME original
source and target. No claim that their domains exhaust either
manifold is included in this data. -/
structure ActualNativeComparisonAtlas (ι:Type) (a:G→M→M) (b:G→P→P) (μ:M→V) (ν:P→V)
    (Ω:Form E M 2) (Λ:Form F P 2) where
  windows : ι→Set V
  arrows : ι→C
  checked : ∀i:ι,ActualNativeSaturatedComparison a b μ ν Ω Λ (windows i) (arrows i)

variable {a:G→M→M} {b:G→P→P} {μ:M→V} {ν:P→V} {Ω:Form E M 2} {Λ:Form F P 2}

theorem exists_actualNativeComparisonAtlas_of_centerWitnesses (c:ι→V)
    (h:∀i:ι,∃O:Set V,∃e:C,c i∈O ∧ ActualNativeSaturatedComparison a b μ ν Ω Λ O e) :
    ∃A:ActualNativeComparisonAtlas ι a b μ ν Ω Λ,∀i:ι,c i∈A.windows i := by
  classical
  choose O e hc he using h
  exact ⟨⟨O,e,he⟩,hc⟩

namespace ActualNativeComparisonAtlas
variable (A:ActualNativeComparisonAtlas ι a b μ ν Ω Λ)

def openValues : Set V := ⋃ i, A.windows i

def source : Set M := ⋃ i, (A.arrows i).source

def target : Set P := ⋃ i, (A.arrows i).target

def attained : Set V := μ '' A.source

theorem openValues_isOpen : IsOpen A.openValues :=
  isOpen_iUnion (fun i↦(A.checked i).window_open)

theorem source_eq : A.source=μ ⁻¹' A.openValues := by
  ext x
  change (x∈⋃i,(A.arrows i).source)↔μ x∈⋃i,A.windows i
  simp only [mem_iUnion]
  exact ⟨fun ⟨i,h⟩↦⟨i,((A.checked i).source_iff x).mp h⟩,
    fun ⟨i,h⟩↦⟨i,((A.checked i).source_iff x).mpr h⟩⟩

theorem target_eq : A.target=ν ⁻¹' A.openValues := by
  ext y
  change (y∈⋃i,(A.arrows i).target)↔ν y∈⋃i,A.windows i
  simp only [mem_iUnion]
  exact ⟨fun ⟨i,h⟩↦⟨i,((A.checked i).target_iff y).mp h⟩,
    fun ⟨i,h⟩↦⟨i,((A.checked i).target_iff y).mpr h⟩⟩

/-- The two unions of original domains are open and saturated,
and each already obtained arrow remains valid on its actual window. -/
theorem source_target_open : IsOpen A.source ∧ IsOpen A.target :=
  ⟨isOpen_iUnion (fun i↦(A.arrows i).open_source),
    isOpen_iUnion (fun i↦(A.arrows i).open_target)⟩

theorem stable_original_domains :
    (∀g:G,∀x∈A.source,a g x∈A.source) ∧ (∀g:G,∀y∈A.target,b g y∈A.target) := by
  constructor
  · intro g x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,((A.checked i).action_source g x hi).1⟩
  · intro g y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i,(A.checked i).action_target g y hi⟩

omit [TopologicalSpace V] in
private theorem image_preimage_reached {U:Type} (f:U→V) (O:Set V) :
    f '' (f ⁻¹' O)=range f∩O := by
  ext v
  exact ⟨fun ⟨x,hx,he⟩↦⟨⟨x,he⟩,he ▸ hx⟩,
    fun ⟨⟨x,he⟩,hv⟩↦⟨x,(show f x∈O from he.symm ▸ hv),he⟩⟩

theorem attained_eq_range : A.attained=range μ∩A.openValues := by
  change μ '' A.source=range μ∩A.openValues
  rw [A.source_eq,image_preimage_reached]

theorem attained_eq_target : A.attained=ν '' A.target ∧ A.attained=range ν∩A.openValues := by
  have h : range μ∩A.openValues=range ν∩A.openValues := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi⟩ := mem_iUnion.mp hv.2
      have hi' : v∈range ν∩A.windows i := (actualNativeSaturated_attainedWindow (A.checked i)) ▸ ⟨hv.1,hi⟩
      exact ⟨hi'.1,hv.2⟩
    · intro hv
      obtain ⟨i,hi⟩ := mem_iUnion.mp hv.2
      have hi' : v∈range μ∩A.windows i := (actualNativeSaturated_attainedWindow (A.checked i)).symm ▸ ⟨hv.1,hi⟩
      exact ⟨hi'.1,hv.2⟩
  refine ⟨?_,A.attained_eq_range.trans h⟩
  rw [A.attained_eq_range,A.target_eq,image_preimage_reached]
  exact h

theorem mem_attained_of_center (i:ι) (x:M) (hx:μ x∈A.windows i) : μ x∈A.attained :=
  ⟨x,mem_iUnion.mpr ⟨i,((A.checked i).source_iff x).mpr hx⟩,rfl⟩

/-- The actual comparison arrow between the two choices on the SAME
target, not an independently supplied endomorphism. -/
def transition (i j:ι) : T := actualRepeatedNativeComparison (A.arrows i) (A.arrows j)

theorem transition_checked (i j:ι) :
    ActualNativeSaturatedComparison b b ν ν Λ Λ (A.windows i∩A.windows j) (A.transition i j) :=
  actualRepeatedNativeComparison_saturated (A.checked i) (A.checked j)

def pairAttained (i j:ι) : Set V := ν '' (A.transition i j).source

def tripleAttained (i j k:ι) : Set V := ν '' ((A.transition i j).trans (A.transition j k)).source

theorem pairAttained_eq (i j:ι) : A.pairAttained i j=A.attained∩(A.windows i∩A.windows j) := by
  change ν '' (A.transition i j).source=_
  rw [(A.transition_checked i j).source_eq,image_preimage_reached,A.attained_eq_target.2]
  ext v
  constructor
  · rintro ⟨hv,hi,hj⟩
    exact ⟨⟨hv,mem_iUnion.mpr ⟨i,hi⟩⟩,hi,hj⟩
  · exact fun h↦⟨h.1.1,h.2⟩

theorem tripleAttained_eq (i j k:ι) :
    A.tripleAttained i j k=A.attained∩((A.windows i∩A.windows j)∩A.windows k) := by
  have h : ((A.transition i j).trans (A.transition j k)).source=ν ⁻¹' ((A.windows i∩A.windows j)∩A.windows k) :=
    (actualRepeatedNativeComparison_triple (A.checked i) (A.checked j) (A.checked k)).1
  change ν '' ((A.transition i j).trans (A.transition j k)).source=_
  rw [h,image_preimage_reached,A.attained_eq_target.2]
  ext v
  constructor
  · rintro ⟨hv,hw⟩
    exact ⟨⟨hv,mem_iUnion.mpr ⟨i,hw.1.1⟩⟩,hw⟩
  · exact fun h↦⟨h.1.1,h.2⟩

/-- These are genuine relatively open covers of the actually
attained reached locus. An ambient window need not be attained. -/
theorem attained_faces_relativeOpen (i j k:ι) :
    IsOpen ((Subtype.val:A.attained→V) ⁻¹' (A.pairAttained i j)) ∧
    IsOpen ((Subtype.val:A.attained→V) ⁻¹' (A.tripleAttained i j k)) := by
  have he (O:Set V) : (Subtype.val:A.attained→V) ⁻¹' (A.attained∩O)=(Subtype.val:A.attained→V) ⁻¹' O := by
    ext x
    exact and_iff_right x.property
  simp only [A.pairAttained_eq,A.tripleAttained_eq,he]
  exact ⟨((A.checked i).window_open.inter (A.checked j).window_open).preimage continuous_subtype_val,
    (((A.checked i).window_open.inter (A.checked j).window_open).inter (A.checked k).window_open).preimage
      continuous_subtype_val⟩

theorem transition_at_shared_source (i j:ι) (x:M)
    (hi:x∈(A.arrows i).source) (hj:x∈(A.arrows j).source) :
    (A.arrows i) x∈(A.transition i j).source ∧ A.transition i j ((A.arrows i) x)=(A.arrows j) x := by
  have hL : ((A.arrows i).symm:P→M) ((A.arrows i) x)=x := (A.arrows i).left_inv hi
  have hV : ν ((A.arrows i) x)∈A.windows i∩A.windows j := by
    rw [(A.checked i).physical_moment x hi]
    exact ⟨((A.checked i).source_iff x).mp hi,((A.checked j).source_iff x).mp hj⟩
  exact ⟨((A.transition_checked i j).source_iff _).mpr hV,congrArg (A.arrows j:M→P) hL⟩

/-- A genuine triple physical moment furnishes ONE common original
source point, all three native target points, and all three actual
transition evaluations. This does not use independent witnesses
chosen from overlapping abstract moment ranges. -/
theorem exists_triple_originalWitness (i j k:ι) (v:V) (hv:v∈A.tripleAttained i j k) :
    ∃x:M,μ x=v ∧ x∈(A.arrows i).source ∧ x∈(A.arrows j).source ∧ x∈(A.arrows k).source ∧
      ν ((A.arrows i) x)=v ∧ ν ((A.arrows j) x)=v ∧ ν ((A.arrows k) x)=v ∧
      ((A.arrows i) x∈(A.transition i j).source ∧ A.transition i j ((A.arrows i) x)=(A.arrows j) x) ∧
      ((A.arrows j) x∈(A.transition j k).source ∧ A.transition j k ((A.arrows j) x)=(A.arrows k) x) ∧
      ((A.arrows i) x∈(A.transition i k).source ∧ A.transition i k ((A.arrows i) x)=(A.arrows k) x) := by
  rw [A.tripleAttained_eq,A.attained_eq_range] at hv
  obtain ⟨⟨⟨x,hx⟩,_⟩,⟨hi,hj⟩,hk⟩ := hv
  have si := ((A.checked i).source_iff x).mpr (hx.symm ▸ hi)
  have sj := ((A.checked j).source_iff x).mpr (hx.symm ▸ hj)
  have sk := ((A.checked k).source_iff x).mpr (hx.symm ▸ hk)
  exact ⟨x,hx,si,sj,sk,((A.checked i).physical_moment x si).trans hx,
    ((A.checked j).physical_moment x sj).trans hx,((A.checked k).physical_moment x sk).trans hx,
    A.transition_at_shared_source i j x si sj,A.transition_at_shared_source j k x sj sk,
    A.transition_at_shared_source i k x si sk⟩

end ActualNativeComparisonAtlas

#print axioms exists_actualNativeComparisonAtlas_of_centerWitnesses
#print axioms ActualNativeComparisonAtlas.source_eq
#print axioms ActualNativeComparisonAtlas.attained_eq_target
#print axioms ActualNativeComparisonAtlas.stable_original_domains
#print axioms ActualNativeComparisonAtlas.attained_faces_relativeOpen
#print axioms ActualNativeComparisonAtlas.exists_triple_originalWitness
end CannasHarness.Chapter28ActualNativeComparisonAtlas
