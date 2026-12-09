import CannasHarness.CodexAIGCChapter27CompactLevelBand
import Mathlib.Topology.Constructions

open Set Function
open scoped Topology

namespace CannasHarness.Chapter27LevelComponentQuotient

open Chapter27CompactLevelBand

variable {M : Type*} [TopologicalSpace M]

/-- The actual equivalence relation of lying in the same connected
component of a whole scalar level. -/
def componentRel (H : M → ℝ) (p q : M) : Prop :=
  q ∈ connectedComponentIn (H ⁻¹' {H p}) p

theorem height_eq_of_componentRel {H : M → ℝ} {p q : M} (h : componentRel H p q) :
    H p = H q := by
  have hq : q ∈ H ⁻¹' {H p} := connectedComponentIn_subset (H ⁻¹' {H p}) p h
  exact (show H q = H p from hq).symm

theorem componentRel_refl (H : M → ℝ) (p : M) : componentRel H p p :=
  mem_connectedComponentIn (show p ∈ H ⁻¹' {H p} from rfl)

theorem componentRel_symm {H : M → ℝ} {p q : M} (h : componentRel H p q) :
    componentRel H q p := by
  have e := height_eq_of_componentRel h
  change p ∈ connectedComponentIn (H ⁻¹' {H q}) q
  rw [←e,←connectedComponentIn_eq h]
  exact componentRel_refl H p

theorem componentRel_trans {H : M → ℝ} {p q z : M}
    (h : componentRel H p q) (k : componentRel H q z) : componentRel H p z := by
  change z ∈ connectedComponentIn (H ⁻¹' {H p}) p
  rw [connectedComponentIn_eq h,height_eq_of_componentRel h]
  exact k

def componentSetoid (H : M → ℝ) : Setoid M :=
  ⟨componentRel H, componentRel_refl H, componentRel_symm, componentRel_trans⟩

abbrev ComponentQuotient (H : M → ℝ) := Quotient (componentSetoid H)

def project (H : M → ℝ) : M → ComponentQuotient H  := @Quotient.mk' M (componentSetoid H)

theorem project_surjective (H : M → ℝ) : Surjective (project H) :=
  @Quotient.mk'_surjective M (componentSetoid H)

theorem project_eq_iff {H : M → ℝ} {p q : M} :
    project H p = project H q ↔ componentRel H p q :=
  ⟨@Quotient.exact M (componentSetoid H) p q,@Quotient.sound M (componentSetoid H) p q⟩

theorem continuous_project (H : M → ℝ) : Continuous (project H) :=
  @continuous_quotient_mk' M _ (componentSetoid H)

def descendedHeight (H : M → ℝ) : ComponentQuotient H → ℝ :=
  Quotient.lift H (fun _ _ h ↦ height_eq_of_componentRel h)

@[simp] theorem descendedHeight_project (H : M → ℝ) (p : M) :
    descendedHeight H (project H p) = H p := rfl

theorem continuous_descendedHeight {H : M → ℝ} (hH : Continuous H) :
    Continuous (descendedHeight H) :=
  hH.quotient_lift _

/-- The quotient-topological saturation criterion for an actual open set. -/
theorem isOpen_project_image {H : M → ℝ} {W : Set M} (ho : IsOpen W)
    (hs : ∀ p ∈ W, ∀ q, componentRel H p q → q ∈ W) :
    IsOpen (project H '' W) := by
  have heq : project H ⁻¹' (project H '' W) = W := by
    ext q
    constructor
    · rintro ⟨p,hp,hpq⟩
      exact hs p hp q (project_eq_iff.mp hpq)
    · exact fun hq ↦ ⟨q,hq,rfl⟩
  have hj : Topology.IsQuotientMap (project H) := isQuotientMap_quotient_mk'
  apply hj.isCoinducing.isOpen_preimage.mp
  rwa [heq]

private theorem slab_part_saturated (H : M → ℝ) {U V : Set M} {c d : ℝ}
    (hoU : IsOpen U) (hoV : IsOpen V) (hUV : Disjoint U V)
    (hcover : H ⁻¹' Ioo (c-d) (c+d) ⊆ U ∪ V) :
    ∀ p ∈ U ∩ H ⁻¹' Ioo (c-d) (c+d), ∀ q, componentRel H p q →
      q ∈ U ∩ H ⁻¹' Ioo (c-d) (c+d) := by
  intro p hp q hpq
  let C := connectedComponentIn (H ⁻¹' {H p}) p
  have hCB : C ⊆ H ⁻¹' Ioo (c-d) (c+d) := by
    intro z hz
    have hzF : z ∈ H ⁻¹' {H p} := connectedComponentIn_subset (H ⁻¹' {H p}) p hz
    have hz' : H z = H p := hzF
    change H z ∈ Ioo (c-d) (c+d)
    rw [hz']
    exact hp.2
  have hCU := IsPreconnected.subset_left_of_subset_union hoU hoV hUV (hCB.trans hcover)
    ⟨p,componentRel_refl H p,hp.1⟩ isPreconnected_connectedComponentIn
  exact ⟨hCU hpq, hCB hpq⟩

/-- Compact slab separation yields a Hausdorff component quotient without
assuming that each whole level is connected. -/
theorem t2_componentQuotient_of_compact_slabs [T2Space M] (H : M → ℝ) (hH : Continuous H)
    (hSlab : ∀ c, IsCompact (H ⁻¹' Icc (c-1) (c+1)))
    (hFin : ∀ c, (Set.range (fun p : H ⁻¹' {c} ↦ connectedComponentIn (H ⁻¹' {c}) p.val)).Finite)
    (hEach : ∀ c, ∀ x ∈ H ⁻¹' {c}, IsCompact (connectedComponentIn (H ⁻¹' {c}) x)) :
    T2Space (ComponentQuotient H) := by
  refine ⟨fun a b hab ↦ ?_⟩
  obtain ⟨p,rfl⟩ := project_surjective H a
  obtain ⟨q,rfl⟩ := project_surjective H b
  by_cases hne : H p ≠ H q
  · obtain ⟨U,V,hoU,hoV,hp,hq,hUV⟩ := t2_separation hne
    have hc := continuous_descendedHeight hH
    exact ⟨descendedHeight H ⁻¹' U,descendedHeight H ⁻¹' V,
      hoU.preimage hc,hoV.preimage hc,hp,hq,hUV.preimage _⟩
  · have he : H p = H q := not_ne_iff.mp hne
    let c := H p
    obtain ⟨U,V,d,hoU,hoV,hUV,hd,_,hUF,hcover⟩ :=
      compactSlab_isolate_level_component H hH c 1 (by norm_num) (hSlab c)
        p rfl (hFin c) (hEach c)
    let J := H ⁻¹' Ioo (c-d) (c+d)
    have hpJ : p ∈ J := ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩
    have hqJ : q ∈ J := by change H q ∈ Ioo (c-d) (c+d); rwa [←he]
    have hpUF : p ∈ U ∩ H ⁻¹' {c} := by rw [hUF]; exact componentRel_refl H p
    have hqV : q ∈ V := by
      rcases hcover hqJ with hqU | hqV
      · have hh : q ∈ U ∩ H ⁻¹' {c} := ⟨hqU,he.symm⟩
        rw [hUF] at hh
        exact (hab (project_eq_iff.mpr hh)).elim
      · exact hqV
    refine ⟨project H '' (U ∩ J),project H '' (V ∩ J),
      isOpen_project_image (hoU.inter (isOpen_Ioo.preimage hH))
        (slab_part_saturated H hoU hoV hUV hcover),
      isOpen_project_image (hoV.inter (isOpen_Ioo.preimage hH))
        (slab_part_saturated H hoV hoU hUV.symm (hcover.trans (by rw [union_comm]))),
      ⟨p,⟨hpUF.1,hpJ⟩,rfl⟩,⟨q,⟨hqV,hqJ⟩,rfl⟩,?_⟩
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
    have hy' := slab_part_saturated H hoU hoV hUV hcover x hx y (project_eq_iff.mp hxy.symm)
    exact Set.disjoint_left.mp hUV hy'.1 hy.1

end CannasHarness.Chapter27LevelComponentQuotient
