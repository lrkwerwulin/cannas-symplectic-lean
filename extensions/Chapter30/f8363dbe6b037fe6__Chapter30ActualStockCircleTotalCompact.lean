import CannasHarness.Chapter30ActualNativeStockCanonicalChern

/-! Compactness of the actual total space, by finitely many
genuine compact circle-times-base chart images. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle
universe u
variable {E F P : Type*} {B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace E B] [CompactSpace B] [T2Space B]
  [TopologicalSpace P] [ChartedSpace F P]
  {π : P→B} {act : SmoothAction StockCircleModel Circle F P}

theorem book_native_stock_circle_total_isCompact (A : BookNativeStockCircleAtlas (E:=E) π act) :
    IsCompact (univ:Set P) := by
  classical
  let j (x : B) := Classical.choose (A.cover.covers x)
  have hj (x : B) : x∈A.cover.opens (j x) := Classical.choose_spec (A.cover.covers x)
  have hL (x : B) := exists_mem_nhds_isClosed_subset ((A.cover.open_opens (j x)).mem_nhds (hj x))
  choose K hK hKc hKi using hL
  have hxK (x : B) : x∈interior (K x) := mem_interior_iff_mem_nhds.mpr (hK x)
  have hCover : (univ:Set B)⊆⋃ x,interior (K x) := by
    intro x _
    exact mem_iUnion.mpr ⟨x,hxK x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) hCover
  let D (x : B) : Circle×B→P := fun y => act.action y.1 (A.sec (j x) y.2)
  let Z (x : B) : Set P := D x '' ((univ:Set Circle)×ˢK x)
  have hZ (x : B) : IsCompact (Z x) := by
    apply (isCompact_univ.prod (hKc x).isCompact).image_of_continuousOn
    have hs' : ContinuousOn (fun y : Circle×B => A.sec (j x) y.2) ((univ:Set Circle)×ˢK x) :=
      ((A.secSmooth (j x)).continuousOn.mono (hKi x)).comp continuous_snd.continuousOn fun _ hy => hy.2
    exact act.smooth.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk hs')
  have he : (⋃ x : {x // x∈s},Z x)=univ := by
    apply eq_univ_iff_forall.mpr
    intro p
    have hp := hs (mem_univ (π p))
    obtain ⟨x,hxs,hxp⟩ := mem_iUnion₂.mp hp
    have hmem : π p∈K x := interior_subset hxp
    apply mem_iUnion.mpr
    refine ⟨⟨x,hxs⟩,⟨(A.coord (j x) p,π p),⟨mem_univ _,hmem⟩,?_⟩⟩
    exact A.coordRecovers (j x) p (hKi x hmem)
  rw [←he]
  exact isCompact_iUnion fun x => hZ x

#print axioms book_native_stock_circle_total_isCompact
end CannasHarness.Smooth.Ch30NativeChern
