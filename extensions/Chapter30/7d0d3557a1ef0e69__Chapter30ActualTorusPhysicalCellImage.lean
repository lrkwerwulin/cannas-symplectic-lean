import CannasHarness.Chapter30ActualTorusAmbientInverseChart

/-! These are actual Borel cells in the original ambient
manifold, with exact image under the physical inverse chart
and the supplied original moment identity from the tube. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Metric TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

variable {K I J : Type*} [Fintype K] [Fintype I] [Fintype J]
  {Z M : Type*} [TopologicalSpace Z] [TopologicalSpace M] {c : ℝ}
local notation "EF" => EuclideanSpace ℝ K
local notation "Y" => I→ℝ
local notation "H" => EF×Y
local notation "V" => EuclideanSpace ℝ J
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "VB" => actualNativeVectorDomainBall Y c
local notation "N" => Z×VB
variable [ChartedSpace (EuclideanSpace ℝ K) Z] [ChartedSpace (EuclideanSpace ℝ J) M]

def bookNativeActualBandAmbientCell (U : Opens M) (d : Diffeomorph IH IV N U ∞) (S : Set Z) : Set M :=
  (fun q : N => (d q:M)) '' ((Prod.fst : N→Z) ⁻¹' S)

theorem book_native_actual_band_ambient_cell_measurable
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace M] [BorelSpace M]
    (U : Opens M) (d : Diffeomorph IH IV N U ∞) (S : Set Z) (hS : MeasurableSet S) :
    MeasurableSet (bookNativeActualBandAmbientCell U d S) := by
  have hE : MeasurableEmbedding (fun q : N => (d q:M)) :=
    (MeasurableEmbedding.subtype_coe U.2.measurableSet).comp d.toHomeomorph.measurableEmbedding
  exact hE.measurableSet_image.mpr (measurable_fst hS)

theorem book_native_actual_band_ambient_cell_cover {k : ℕ}
    (U : Opens M) (d : Diffeomorph IH IV N U ∞) (S : Fin k→Set Z) (hS : ⋃ j,S j=univ) :
    ⋃ j,bookNativeActualBandAmbientCell U d (S j)=(U:Set M) := by
  ext x
  constructor
  · rintro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨q,_,rfl⟩ := hj
    exact (d q).2
  · intro hx
    let q := d.symm ⟨x,hx⟩
    have hq : q.1∈⋃ j,S j := by rw [hS]; exact mem_univ _
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨j,q,hj,congrArg Subtype.val (d.apply_symm_apply ⟨x,hx⟩)⟩

theorem book_native_actual_band_ambient_cell_disjoint {k : ℕ}
    (U : Opens M) (d : Diffeomorph IH IV N U ∞) (S : Fin k→Set Z) (hS : Pairwise (Disjoint on S)) :
    Pairwise (Disjoint on fun j => bookNativeActualBandAmbientCell U d (S j)) := by
  intro i j hij
  change Disjoint (bookNativeActualBandAmbientCell U d (S i)) (bookNativeActualBandAmbientCell U d (S j))
  rw [Set.disjoint_left]
  rintro x ⟨p,hp,hs⟩ ⟨q,hq,ht⟩
  have hEq : p=q := d.injective (Subtype.ext (hs.trans ht.symm))
  subst q
  exact Set.disjoint_left.mp (hS hij) hp hq

theorem book_native_actual_band_ambient_cell_test_image
    (e : J≃K⊕I) (U : Opens M) (d : Diffeomorph IH IV N U ∞)
    (z₀ : Z) (t₀ : VB) (S : Set Z) (hs : S⊆(chartAt EF z₀).source)
    (f₀ : M→Y) (hf : ∀ p : N,f₀ (d p:M)=(p.2:Y)) (T : Set Y) :
    let g := actualBookAmbientTorusInverseChart e U d z₀ t₀
    let L := bookActualTorusProductEuclideanCoordinates e
    let D := (chartAt EF z₀) '' S
    (f₀ ⁻¹' T) ∩ bookNativeActualBandAmbientCell U d S=
      g '' (L '' (D ×ˢ (T∩ball 0 c))) := by
  let g := actualBookAmbientTorusInverseChart e U d z₀ t₀
  let L := bookActualTorusProductEuclideanCoordinates e
  let C := chartAt EF z₀
  let E₀ := actualBookNativeSplitMomentChart (F:=EF) VB z₀ t₀
  have hG (p : H) (hp : p∈C.target×ˢ(VB:Set Y)) (t : VB) (ht : (t:Y)=p.2) :
      g (L p)=(d (C.symm p.1,t):M) := by
    rw [show g (L p)= (d (E₀ (L.symm (L p))):M) from
      actual_book_ambient_torus_inverse_chart_apply e U d z₀ t₀ (L p),L.symm_apply_apply]
    have he : p∈E₀.source := by
      rw [show E₀.source=_ from actual_book_native_split_chart_source VB z₀ t₀]
      exact hp
    obtain ⟨h₁,h₂⟩ := actual_book_native_split_moment_chart_value VB z₀ t₀ p he
    rw [show E₀ p=(C.symm p.1,t) from Prod.ext h₁ (Subtype.ext (h₂.trans ht.symm))]
  ext x
  constructor
  · rintro ⟨hT,⟨p,hp,rfl⟩⟩
    have hp' : p.1∈S := hp
    have hf' : (p.2:Y)∈T := by simpa only [Set.mem_preimage,hf p] using hT
    let v : H := (C p.1,(p.2:Y))
    refine ⟨L v,⟨v,⟨⟨p.1,hp',rfl⟩,hf',p.2.2⟩,rfl⟩,?_⟩
    rw [hG v ⟨C.map_source (hs hp'),p.2.2⟩ p.2 rfl,C.left_inv (hs hp')]
  · rintro ⟨y,⟨p,hp,rfl⟩,rfl⟩
    obtain ⟨z,hz,hz'⟩ := hp.1
    let t : VB := ⟨p.2,hp.2.2⟩
    have hC : p.1∈C.target := hz' ▸ C.map_source (hs hz)
    have hi : C.symm p.1=z := by rw [←hz',C.left_inv (hs hz)]
    rw [hG p ⟨hC,hp.2.2⟩ t rfl,hi]
    exact ⟨show f₀ (d (z,t):M)∈T from by rw [hf]; exact hp.2.1,⟨(z,t),hz,rfl⟩⟩

#print axioms book_native_actual_band_ambient_cell_measurable
#print axioms book_native_actual_band_ambient_cell_cover
#print axioms book_native_actual_band_ambient_cell_disjoint
#print axioms book_native_actual_band_ambient_cell_test_image
end CannasHarness.Smooth.Ch30BookCircle
