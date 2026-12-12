import CannasHarness.Chapter30ActualRegularSaturatedBandClockSum

/-! The true original quotient of each literal regular level,
not a separately chosen quotient atlas, has the open-footprint
cover and its exact disjoint owner decomposition. Borelness is
obtained from these actual opens, not from a general assertion
that images of all Borel sets under a quotient are Borel. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualFreePhaseReduction
open Ch30ActualLiteralImageLevelOrbitQuotient
open CannasHarness.Chapter29StandardCircleProductManifold

section Generic
variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "TD" => (D→L[ℝ]ℝ)
variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  {μ : M→(D→L[ℝ]ℝ)} (hμ : IsMomentMap ψ w μ) (c : D→L[ℝ]ℝ)

theorem actual_coarea_original_level_class_isOpenQuotientMap :
    IsOpenQuotientMap (actualOriginalLiteralFixedLevelOrbitClass μ hμ c) := by
  letI := actualOriginalLiteralFixedLevelAction μ hμ c
  letI : ContinuousConstSMul G (ActualNativeFixedLevel μ c) :=
    actual_original_literal_fixed_level_continuous_const_smul μ hμ c
  exact MulAction.isOpenQuotientMap_quotientMk

def actualCoareaOriginalQuotientOpen (B : Opens M) :
    Opens (ActualOriginalLiteralMomentOrbitSpace μ hμ c) :=
  ⟨actualOriginalLiteralFixedLevelOrbitClass μ hμ c ''
      ((Subtype.val : ActualNativeFixedLevel μ c→M) ⁻¹' (B:Set M)),
    (actual_coarea_original_level_class_isOpenQuotientMap hμ c).isOpenMap _
      (B.isOpen.preimage continuous_subtype_val)⟩

theorem actual_coarea_original_quotient_image_preimage (B : Set M)
    (hB : actualCoareaSaturatedOriginalSet (ψ:=ψ) B) :
    let q := actualOriginalLiteralFixedLevelOrbitClass μ hμ c
    let z : ActualNativeFixedLevel μ c→M := Subtype.val
    q ⁻¹' (q '' (z ⁻¹' B))=z ⁻¹' B := by
  let q := actualOriginalLiteralFixedLevelOrbitClass μ hμ c
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨g,hg⟩ := (actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c y x).mp he
    change x.val∈B
    exact hg ▸ hB g y.val hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem actual_coarea_original_quotient_open_preimage (B : Opens M)
    (hB : actualCoareaSaturatedOriginalSet (ψ:=ψ) B) :
    actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⁻¹' (actualCoareaOriginalQuotientOpen hμ c B:
      Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c)) =
      (Subtype.val : ActualNativeFixedLevel μ c→M) ⁻¹' (B:Set M) :=
  actual_coarea_original_quotient_image_preimage hμ c _ hB

attribute [local instance] ActualBookRegularSaturatedFootprint.normedModel
  ActualBookRegularSaturatedFootprint.realModel ActualBookRegularSaturatedFootprint.topSlice
  ActualBookRegularSaturatedFootprint.chartSlice ActualBookRegularSaturatedFootprint.actionH

/-- The actual original level-open image of this full footprint
is the image of its true selected slice, as sets in the SAME
original orbit quotient. -/
theorem ActualBookRegularSaturatedFootprint.quotient_open_eq_slice_image
    {p : M} (P : ActualBookRegularSaturatedFootprint ψ μ p) :
    (actualCoareaOriginalQuotientOpen hμ c P.openFootprint:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c)) =
      P.window.originalOrbitAnchor μ hμ c ''
        ((Subtype.val : P.window.Level μ c→P.slice) ⁻¹' (P.data.sliceOpen:Set P.slice)) := by
  let W := P.window
  let S := (P.data.sliceOpen:Set P.slice)
  let A := (P.openFootprint:Set M)
  let q := actualOriginalLiteralFixedLevelOrbitClass μ hμ c
  ext b
  constructor
  · rintro ⟨z,hz,rfl⟩
    change z.val∈A at hz
    have hA : A=W.ambient '' ((univ:Set G)×ˢS) := P.data.footprint_eq
    rw [hA] at hz
    obtain ⟨⟨g,x⟩,hv,he⟩ := hz
    have hAct : ψ.action g (W.slice x)=z.val := (W.ambient_apply (g,x)).symm.trans he
    have hμx : W.moment μ x=c := by
      change μ (W.slice x)=c
      calc
        _=μ (ψ.action g (W.slice x)) :=
          (actual_original_phase_moment_action_invariant ψ w μ hμ g (W.slice x)).symm
        _=c := (congrArg μ hAct).trans z.property
    let a : W.Level μ c := ⟨x,hμx⟩
    exact ⟨a,hv.2,(actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c
      ⟨W.slice x,hμx⟩ z).mpr ⟨g,hAct⟩⟩
  · rintro ⟨x,hx,he⟩
    have hS := P.data.slice_preimage
    change x.val∈S at hx
    have hA : x.val∈actualCoareaSaturatedSlice W A := (congrArg (fun T : Set P.slice=>x.val∈T) hS).mpr hx
    exact ⟨⟨W.slice x.val,x.property⟩,hA,he⟩
end Generic

theorem actual_coarea_preimage_disjointed {X Y : Type*} (f : X→Y) (U : ℕ→Set Y) (i : ℕ) :
    f ⁻¹' disjointed U i=disjointed (fun j=>f ⁻¹' U j) i := by
  simp only [disjointed_eq_inter_compl,preimage_inter,preimage_compl,preimage_iInter]

section Owners
attribute [local instance] ActualBookRegularSaturatedFootprint.normedModel
  ActualBookRegularSaturatedFootprint.realModel ActualBookRegularSaturatedFootprint.topSlice
  ActualBookRegularSaturatedFootprint.chartSlice ActualBookRegularSaturatedFootprint.actionH
variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  {μ : M→(CircleProductModel I→L[ℝ]ℝ)} {J : Set (CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (O : ActualBookRegularSaturatedBandOwners ψ μ J) (c : CircleProductModel I→L[ℝ]ℝ)

namespace ActualBookRegularSaturatedBandOwners

def quotientOpen (i : ℕ) : Opens (ActualOriginalLiteralMomentOrbitSpace μ hμ c) :=
  actualCoareaOriginalQuotientOpen hμ c (O.packet i).openFootprint

def quotientOwner (i : ℕ) : Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c) :=
  disjointed (fun j=>(O.quotientOpen hμ c j:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c))) i

theorem quotientOwner_subset_open (i : ℕ) :
    O.quotientOwner hμ c i⊆O.quotientOpen hμ c i := disjointed_subset _ _

theorem quotientOwner_borel (i : ℕ) :
    letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ c) :=
      borel (ActualOriginalLiteralMomentOrbitSpace μ hμ c)
    MeasurableSet (O.quotientOwner hμ c i) := by
  letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ c) := borel _
  letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ c) := ⟨rfl⟩
  exact MeasurableSet.disjointed (fun j=>(O.quotientOpen hμ c j).isOpen.measurableSet) i

theorem quotientOwner_disjoint : Pairwise (Disjoint on O.quotientOwner hμ c) :=
  disjoint_disjointed _

theorem quotientOwner_preimage (hc : c∈J) (i : ℕ) :
    actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⁻¹' O.quotientOwner hμ c i =
      (Subtype.val : ActualNativeFixedLevel μ c→M) ⁻¹' O.piece i := by
  let q := actualOriginalLiteralFixedLevelOrbitClass μ hμ c
  let z : ActualNativeFixedLevel μ c→M := Subtype.val
  have hT : z ⁻¹' (μ ⁻¹' J)=univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    change μ x.val∈J
    rw [x.property]
    exact hc
  change q ⁻¹' disjointed (fun j=>(O.quotientOpen hμ c j:Set _)) i=z ⁻¹' O.piece i
  rw [actual_coarea_preimage_disjointed,O.piece_selection,actual_coarea_preimage_disjointed]
  congr 1
  funext j
  change q ⁻¹' (actualCoareaOriginalQuotientOpen hμ c (O.packet j).openFootprint:Set _) =
    z ⁻¹' (((O.packet j).openFootprint:Set M)∩μ ⁻¹' J)
  rw [actual_coarea_original_quotient_open_preimage hμ c _ (O.packet j).data.saturated,
    preimage_inter,hT,inter_univ]

theorem quotientOwner_image (hc : c∈J) (i : ℕ) :
    actualOriginalLiteralFixedLevelOrbitClass μ hμ c ''
      ((Subtype.val : ActualNativeFixedLevel μ c→M) ⁻¹' O.piece i)=O.quotientOwner hμ c i := by
  rw [←O.quotientOwner_preimage hμ c hc i,
    (actual_coarea_original_level_class_isOpenQuotientMap hμ c).surjective.image_preimage]

theorem quotientOwner_union (hc : c∈J) :
    (⋃ i,O.quotientOwner hμ c i)=univ := by
  let q := actualOriginalLiteralFixedLevelOrbitClass μ hμ c
  ext z
  constructor
  · exact fun _=>mem_univ _
  · intro _
    obtain ⟨x,rfl⟩ := (actual_coarea_original_level_class_isOpenQuotientMap hμ c).surjective z
    have h : x.val∈μ ⁻¹' J := by
      change μ x.val∈J
      rw [x.property]
      exact hc
    rw [←O.whole_band] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    change x∈q ⁻¹' O.quotientOwner hμ c i
    rw [O.quotientOwner_preimage hμ c hc i]
    exact hi

end ActualBookRegularSaturatedBandOwners
end Owners

#print axioms actual_coarea_original_level_class_isOpenQuotientMap
#print axioms actual_coarea_original_quotient_open_preimage
#print axioms ActualBookRegularSaturatedFootprint.quotient_open_eq_slice_image
#print axioms ActualBookRegularSaturatedBandOwners.quotientOwner_borel
#print axioms ActualBookRegularSaturatedBandOwners.quotientOwner_disjoint
#print axioms ActualBookRegularSaturatedBandOwners.quotientOwner_preimage
#print axioms ActualBookRegularSaturatedBandOwners.quotientOwner_image
#print axioms ActualBookRegularSaturatedBandOwners.quotientOwner_union
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
