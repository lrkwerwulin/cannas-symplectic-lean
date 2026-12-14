import CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeTargetSupportedComposition
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra

variable {G V F P:Type} [TopologicalSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "I" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph I I P P ∞

/-- A checked self-comparison of the same entire target, together
with its literal physical support bound. -/
structure ActualNativeTargetSupportedGauge (b:G→P→P) (ν:P→V) (Λ:Form F P 2) where
  gauge : T
  physicalSupport : Set V
  checked : ActualNativeSaturatedComparison b b ν ν Λ Λ univ gauge
  compact_support : IsCompact physicalSupport
  stationary : ∀y:P,ν y∉physicalSupport→gauge y=y

variable {b:G→P→P} {ν:P→V} {Λ:Form F P 2}
local notation "S" => ActualNativeTargetSupportedGauge b ν Λ

def actualTargetGaugeIdentity : S := by
  let e := (Diffeomorph.refl I P ∞).toPartialDiffeomorph
  refine ⟨e,∅,⟨isOpen_univ,?_,?_,?_,?_,?_,?_⟩,isCompact_empty,fun _ _↦rfl⟩
  · exact (preimage_univ).symm
  · exact (preimage_univ).symm
  · intro g y _
    exact ⟨mem_univ (b g y),rfl⟩
  · exact fun g y _↦mem_univ (b g y)
  · exact fun _ _↦rfl
  · exact fun y _↦actualNativeSaturated_pullback_idAt Λ y

theorem ActualNativeTargetSupportedGauge.moment (B:S) (y:P) : ν (B.gauge y)=ν y :=
  B.checked.physical_moment y ((B.checked.source_iff y).mpr (mem_univ y))

theorem ActualNativeTargetSupportedGauge.left_inverse (B:S) (y:P) :
    B.gauge.symm (B.gauge y)=y :=
  B.gauge.left_inv ((B.checked.source_iff y).mpr (mem_univ y))

/-- The actual inverse has the very same exterior identity
and support bound on the original physical value. -/
def ActualNativeTargetSupportedGauge.actualInverse (B:S) : S :=
  ⟨B.gauge.symm,B.physicalSupport,B.checked.actualSymm,B.compact_support,fun y hy↦by
    have h := B.left_inverse y
    exact (congrArg (B.gauge.symm:P→P) (B.stationary y hy)).symm.trans h⟩

/-- Genuine composition, supported in the actual union since the
first comparison preserves the original value. -/
def ActualNativeTargetSupportedGauge.actualCompose (B C:S) : S := by
  refine ⟨B.gauge.trans C.gauge,B.physicalSupport∪C.physicalSupport,?_,
    B.compact_support.union C.compact_support,?_⟩
  · simpa only [inter_univ] using B.checked.actualTrans C.checked
  · intro x hx
    have hb : ν x∉B.physicalSupport := fun h↦hx (Or.inl h)
    have hc : ν x∉C.physicalSupport := fun h↦hx (Or.inr h)
    change C.gauge (B.gauge x)=x
    exact (congrArg (C.gauge:P→P) (B.stationary x hb)).trans (C.stationary x hc)

def actualTargetGaugeProduct : List S→S
  | [] => actualTargetGaugeIdentity
  | B::L => B.actualCompose (actualTargetGaugeProduct L)

theorem actualTargetGaugeProduct_mem_support (L:List S) (v:V) :
    v∈(actualTargetGaugeProduct L).physicalSupport↔∃B∈L,v∈B.physicalSupport := by
  induction L with
  | nil => simp [actualTargetGaugeProduct,actualTargetGaugeIdentity]
  | cons B L ih =>
    change v∈B.physicalSupport∪(actualTargetGaugeProduct L).physicalSupport↔
      ∃C∈B::L,v∈C.physicalSupport
    constructor
    · rintro (hb|hL)
      · exact ⟨B,List.mem_cons_self,hb⟩
      · obtain ⟨C,hC,hs⟩ := ih.mp hL
        exact ⟨C,List.mem_cons_of_mem _ hC,hs⟩
    · rintro ⟨C,hC,hs⟩
      rcases List.mem_cons.mp hC with rfl|hC
      · exact Or.inl hs
      · exact Or.inr (ih.mpr ⟨C,hC,hs⟩)

/-- With pairwise disjoint physical supports the whole composite
really acts as the chosen single member on that support. All
other comparisons keep the same moment and hence are stationary. -/
theorem actualTargetGaugeProduct_eq_of_disjoint (L:List S)
    (hD:L.Pairwise (fun A B↦Disjoint A.physicalSupport B.physicalSupport))
    (B:S) (hB:B∈L) (y:P) (hS:ν y∈B.physicalSupport) :
    (actualTargetGaugeProduct L).gauge y=B.gauge y := by
  induction L with
  | nil => exact (List.not_mem_nil hB).elim
  | cons C L ih =>
    obtain ⟨hH,hT⟩ := List.pairwise_cons.mp hD
    rcases List.mem_cons.mp hB with rfl|hm
    · change (actualTargetGaugeProduct L).gauge (B.gauge y)=B.gauge y
      apply (actualTargetGaugeProduct L).stationary
      intro hh
      obtain ⟨A,hA,hνA⟩ := (actualTargetGaugeProduct_mem_support L (ν (B.gauge y))).mp hh
      exact Set.disjoint_left.mp (hH A hA) hS (B.moment y ▸ hνA)
    · have hc : ν y∉C.physicalSupport :=
        fun hs↦Set.disjoint_left.mp (hH B hm) hs hS
      change (actualTargetGaugeProduct L).gauge (C.gauge y)=B.gauge y
      exact (congrArg ((actualTargetGaugeProduct L).gauge:P→P) (C.stationary y hc)).trans
        (ih hT hm)

#print axioms ActualNativeTargetSupportedGauge.actualInverse
#print axioms actualTargetGaugeProduct_mem_support
#print axioms actualTargetGaugeProduct_eq_of_disjoint
end CannasHarness.Chapter28ActualNativeTargetSupportedComposition
