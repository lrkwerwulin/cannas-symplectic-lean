import CannasHarness.Chapter28OriginalOrbitCenteredConeChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 950000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28OriginalOrbitFiniteConeLocalization
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : X → E) (q₀ : E)

abbrev OriginalOrbitExactCenter := ↥(f ⁻¹' ({q₀} : Set E))

local notation "L" => OriginalOrbitExactCenter f q₀

/-- Simultaneous localization of the actual global range at every
orbit over the center. The finite indices enumerate the entire
center fibre, not just an arbitrarily picked branch; the radius is
valid for the true common target, including when the cones differ. -/
theorem exists_actualFiniteOrbitConeLocalization (hf : Continuous f)
    (w : (x : L) → OriginalOrbitCenteredConeChart f x.val) :
    ∃ s : Finset L, (∀ x : L, x ∈ s) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ Metric.ball 0 ε,
        (q₀ + d ∈ range f ↔ ∃ i : s, d ∈ (w i.val).cone) := by
  classical
  have hL : IsCompact (f ⁻¹' ({q₀} : Set E)) := (isClosed_singleton.preimage hf).isCompact
  have hCover : (f ⁻¹' ({q₀} : Set E)) ⊆ ⋃ x : L, (w x).source :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(w ⟨x,hx⟩).center_mem⟩
  obtain ⟨s,hs⟩ := hL.elim_finite_subcover (fun x => (w x).source)
    (fun x => (w x).source_open) hCover
  have hAll : ∀ x : L, x ∈ s := by
    intro x
    obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp (hs x.property)
    have he : x = y := Subtype.ext ((w y).injOn_readout hyx (w y).center_mem
      ((show f x.val = q₀ from x.property).trans (show f y.val = q₀ from y.property).symm))
    rwa [he]
  let W : Set X := ⋃ i : s, (w i.val).source
  have hWOpen : IsOpen W := isOpen_iUnion fun i => (w i.val).source_open
  have hLW : (f ⁻¹' ({q₀} : Set E)) ⊆ W :=
    fun x hx => mem_iUnion.mpr ⟨⟨⟨x,hx⟩,hAll ⟨x,hx⟩⟩,(w ⟨x,hx⟩).center_mem⟩
  let V : Set E := (f '' Wᶜ)ᶜ
  have hV : IsOpen V := (hWOpen.isClosed_compl.isCompact.image hf).isClosed.isOpen_compl
  have hq₀ : q₀ ∈ V := by
    rintro ⟨x,hx,hfx⟩
    exact hx (hLW (show x ∈ f ⁻¹' ({q₀} : Set E) from hfx))
  let U : Set E := (fun d => q₀ + d) ⁻¹' V ∩ ⋂ i : s, Metric.ball 0 (w i.val).radius
  have hU : IsOpen U := (hV.preimage (continuous_const.add continuous_id)).inter
    (isOpen_iInter_of_finite fun _ => Metric.isOpen_ball)
  have h0 : (0 : E) ∈ U := by
    constructor
    · change q₀ + 0 ∈ V
      simpa only [add_zero] using hq₀
    · exact mem_iInter.mpr fun i => Metric.mem_ball_self (w i.val).radius_pos
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hU 0 h0
  refine ⟨s,hAll,ε,hε,fun d hd => ?_⟩
  have hh := hBall hd
  have hVd : q₀ + d ∈ V := hh.1
  have hRad (i : s) : d ∈ Metric.ball 0 (w i.val).radius := mem_iInter.mp hh.2 i
  constructor
  · rintro ⟨x,hx⟩
    have hxW : x ∈ W := by
      by_contra hn
      exact hVd ⟨x,hn,hx⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxW
    refine ⟨i,(w i.val).mem_image_iff_cone_of_mem_ball d (hRad i) |>.mp ?_⟩
    have he : f i.val.val = q₀ := i.val.property
    rw [he]
    exact ⟨x,hi,hx⟩
  · rintro ⟨i,hi⟩
    have hh := ((w i.val).mem_image_iff_cone_of_mem_ball d (hRad i)).mpr hi
    have he : f i.val.val = q₀ := i.val.property
    obtain ⟨x,_,hx⟩ := hh
    rw [he] at hx
    exact ⟨x,hx⟩

#print axioms exists_actualFiniteOrbitConeLocalization
end CannasHarness.Chapter28OriginalOrbitFiniteConeLocalization
