import CannasHarness.Chapter28OriginalMultiSheetRadialSupport
import Mathlib.Topology.IsLocalHomeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28OriginalOrbitConeSynchrony
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28OriginalOrbitFiniteConeLocalization
open CannasHarness.Chapter28OriginalMultiSheetRadialSupport

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : X → E)
variable (w : (x : X) → OriginalOrbitCenteredConeChart f x)
local notation "R" => (fun x : X => (⟨f x,mem_range_self x⟩ : range f))

omit [CompactSpace X] in
private theorem cone_subset_of_open_range (hOpen : IsOpenMap R) {x y : X} (hxy : f x = f y) :
    (w x).cone ⊆ (w y).cone := by
  have hU : IsOpen (R '' (w y).source) := hOpen _ (w y).source_open
  have hRxy : R x = R y := Subtype.ext hxy
  have hx : R x ∈ R '' (w y).source := ⟨y,(w y).center_mem,hRxy.symm⟩
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hU (R x) hx
  let ε := min δ (min (w x).radius (w y).radius)
  have hε : 0 < ε := lt_min hδ (lt_min (w x).radius_pos (w y).radius_pos)
  intro d hd
  obtain ⟨t,ht,_,hSmall⟩ := exists_small_positive_ray_time d ε hε
  have hd₀ : t • d ∈ Metric.ball 0 δ := Metric.ball_subset_ball (min_le_left _ _) hSmall
  have hd₁ : t • d ∈ Metric.ball 0 (w x).radius :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hSmall
  have hd₂ : t • d ∈ Metric.ball 0 (w y).radius :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hSmall
  obtain ⟨p,hp,hfp⟩ := ((w x).mem_image_iff_cone_of_mem_ball (t • d) hd₁).mpr
    ((w x).cone_smul hd ht)
  have hpBall : R p ∈ Metric.ball (R x) δ := by
    rw [Metric.mem_ball]
    change dist (f p) (f x) < δ
    rw [hfp,dist_eq_norm,add_sub_cancel_left]
    exact mem_ball_zero_iff.mp hd₀
  obtain ⟨s,hs,he⟩ := hBall hpBall
  have he' : f s = f x + t • d := (congrArg Subtype.val he).trans hfp
  rw [hxy] at he'
  have hm : t • d ∈ (w y).cone :=
    ((w y).mem_image_iff_cone_of_mem_ball _ hd₂).mp ⟨s,hs,he'⟩
  have hinv := (w y).cone_smul hm (inv_pos.mpr ht)
  rwa [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] at hinv

private theorem open_range_of_cone_synchrony (hf : Continuous f)
    (hSync : ∀ x y : X, f x = f y → (w x).cone = (w y).cone) : IsOpenMap R := by
  intro U hU
  apply Metric.isOpen_iff.mpr
  intro q hq
  obtain ⟨x,hx,rfl⟩ := hq
  obtain ⟨δ,hδ,hSmaller⟩ := (w x).exists_image_germ_in_open U hU hx
  obtain ⟨s,_,ε,hε,hLoc⟩ := exists_actualFiniteOrbitConeLocalization f (f x) hf
    (fun y => w y.val)
  let r := min δ ε
  refine ⟨r,lt_min hδ hε,?_⟩
  intro z hz
  let d : E := z.val - f x
  have hdr : d ∈ Metric.ball 0 r := by
    apply mem_ball_zero_iff.mpr
    have hzz := Metric.mem_ball.mp hz
    change dist z.val (f x) < r at hzz
    simpa only [dist_eq_norm,d] using hzz
  have hdδ : d ∈ Metric.ball 0 δ := Metric.ball_subset_ball (min_le_left _ _) hdr
  have hdε : d ∈ Metric.ball 0 ε := Metric.ball_subset_ball (min_le_right _ _) hdr
  have hread : f x + d = z.val := by
    dsimp [d]
    rw [← add_sub_assoc,add_sub_cancel_left]
  have hm : f x + d ∈ range f := hread ▸ z.property
  obtain ⟨i,hi⟩ := (hLoc d hdε).mp hm
  have hie : f i.val.val = f x := i.val.property
  have he : d ∈ (w x).cone := (hSync i.val.val x hie).le hi
  obtain ⟨y,hy,hyf⟩ := (hSmaller d hdδ).mpr he
  exact ⟨y,hy.2,Subtype.ext (hyf.trans hread)⟩

/-- Exact obstruction to openness into the actual moment range:
every orbit over a given value has to report the same local cone.
Neither implication uses a connected-fibre assumption. -/
theorem originalOrbitRange_isOpenMap_iff_synchronizedCones (hf : Continuous f) :
    IsOpenMap R ↔ ∀ x y : X, f x = f y → (w x).cone = (w y).cone :=
  ⟨fun h _ _ hxy => Subset.antisymm (cone_subset_of_open_range f w h hxy)
    (cone_subset_of_open_range f w h hxy.symm),
   open_range_of_cone_synchrony f w hf⟩

theorem originalOrbitRange_isLocalHomeomorph_iff_synchronizedCones (hf : Continuous f) :
    IsLocalHomeomorph R ↔ ∀ x y : X, f x = f y → (w x).cone = (w y).cone := by
  constructor
  · intro h
    exact (originalOrbitRange_isOpenMap_iff_synchronizedCones f w hf).mp h.isOpenMap
  · intro h
    have hOpen := open_range_of_cone_synchrony f w hf h
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro x
    refine ⟨(w x).source,(w x).source_open.mem_nhds (w x).center_mem,?_⟩
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    have hc : Continuous R := hf.subtype_mk _
    exact ⟨hc.comp continuous_subtype_val,
      fun a b he => Subtype.ext ((w x).injOn_readout a.property b.property (congrArg Subtype.val he)),
      hOpen.comp (w x).source_open.isOpenMap_subtype_val⟩

section Original
variable {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]
variable (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x)
local notation "m" => originalOrbitMomentReadout μ hInv
local notation "Q" => MulAction.orbitRel.Quotient G M

/-- Actual original orbit classes mapped into the literal range of μ,
not a replacement polytope or homeomorphic phase-space surrogate. -/
def originalMomentToActualRange (x : Q) : range μ :=
  ⟨m x,originalOrbitMomentReadout_range μ hInv ▸ mem_range_self x⟩

theorem originalMomentToActualRange_isLocalHomeomorph_iff (hμ : Continuous μ)
    (c : (x : Q) → OriginalOrbitCenteredConeChart m x) :
    IsLocalHomeomorph (originalMomentToActualRange μ hInv) ↔
      ∀ x y : Q, m x = m y → (c x).cone = (c y).cone := by
  let e : range m ≃ₜ range μ := Homeomorph.setCongr (originalOrbitMomentReadout_range μ hInv)
  have he : originalMomentToActualRange μ hInv = e ∘
      (fun x : Q => (⟨m x,mem_range_self x⟩ : range m)) := by
    funext x
    exact Subtype.ext rfl
  have hg : (fun x : Q => (⟨m x,mem_range_self x⟩ : range m)) =
      e.symm ∘ originalMomentToActualRange μ hInv := by
    rw [he]
    funext x
    exact (e.symm_apply_apply _).symm
  have hI := originalOrbitRange_isLocalHomeomorph_iff_synchronizedCones m c
    (originalOrbitMomentReadout_continuous μ hInv hμ)
  constructor
  · intro h
    apply hI.mp
    rw [hg]
    exact e.symm.isOpenEmbedding.isLocalHomeomorph.comp h
  · intro h
    rw [he]
    exact e.isOpenEmbedding.isLocalHomeomorph.comp (hI.mpr h)
end Original

#print axioms originalOrbitRange_isOpenMap_iff_synchronizedCones
#print axioms originalOrbitRange_isLocalHomeomorph_iff_synchronizedCones
#print axioms originalMomentToActualRange_isLocalHomeomorph_iff
end CannasHarness.Chapter28OriginalOrbitConeSynchrony
