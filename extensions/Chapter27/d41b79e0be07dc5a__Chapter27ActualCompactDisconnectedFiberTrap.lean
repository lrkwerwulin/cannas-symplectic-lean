import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Separation.Regular

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

noncomputable section
open Set Filter Topology Function Metric
namespace CannasHarness.Smooth.Ch27HigherRank

variable {M Y : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A disconnected ORIGINAL fibre is captured inside two disjoint
original ambient open sets. Compactness supplies a genuine
convex target ball whose ENTIRE actual inverse image remains in their
union and which meets each side. No supplied global separation or
preimage trap. -/
theorem actual_compact_disconnected_fiber_convex_trap (f : M → Y) (hf : Continuous f)
    (c : Y) (h : ¬IsPreconnected (f ⁻¹' ({c} : Set Y))) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      ∃ B : Set Y, IsOpen B ∧ Convex ℝ B ∧ c∈B ∧ f ⁻¹' B ⊆ U∪V ∧
        (U ∩ f ⁻¹' B).Nonempty ∧ (V ∩ f ⁻¹' B).Nonempty := by
  let F := f ⁻¹' ({c} : Set Y)
  have hF : IsClosed F := isClosed_singleton.preimage hf
  change ¬IsPreconnected F at h
  unfold IsPreconnected at h
  push Not at h
  obtain ⟨A,D,hA,hD,hCov,hFA,hFD,hAD⟩ := h
  have hNone : ¬(F∩(A∩D)).Nonempty := by simp [hAD]
  have heA : F∩A=F∩Dᶜ := by
    ext x
    constructor
    · rintro ⟨hx,hxA⟩
      exact ⟨hx,fun hxD => hNone ⟨x,hx,hxA,hxD⟩⟩
    · rintro ⟨hx,hxD⟩
      exact ⟨hx,(hCov hx).resolve_right hxD⟩
  have heD : F∩D=F∩Aᶜ := by
    ext x
    constructor
    · rintro ⟨hx,hxD⟩
      exact ⟨hx,fun hxA => hNone ⟨x,hx,hxA,hxD⟩⟩
    · rintro ⟨hx,hxA⟩
      exact ⟨hx,(hCov hx).resolve_left hxA⟩
  have hCA : IsClosed (F∩A) := heA.symm ▸ hF.inter hD.isClosed_compl
  have hCD : IsClosed (F∩D) := heD.symm ▸ hF.inter hA.isClosed_compl
  have hDis : Disjoint (F∩A) (F∩D) := disjoint_left.mpr
    (fun x hxA hxD => hNone ⟨x,hxA.1,hxA.2,hxD.2⟩)
  obtain ⟨U,V,hU,hV,hAU,hDV,hUV⟩ := normal_separation hCA hCD hDis
  have hFUV : F ⊆ U∪V := by
    intro x hx
    rcases hCov hx with hxA | hxD
    · exact Or.inl (hAU ⟨hx,hxA⟩)
    · exact Or.inr (hDV ⟨hx,hxD⟩)
  let T := (U∪V)ᶜ
  have hT : IsCompact T := (hU.union hV).isClosed_compl.isCompact
  let B₀ := (f '' T)ᶜ
  have hB₀ : IsOpen B₀ := (hT.image hf).isClosed.isOpen_compl
  have hc : c∈B₀ := by
    rintro ⟨x,hx,hfx⟩
    exact hx (hFUV (mem_singleton_iff.mpr hfx))
  obtain ⟨r,hr,hrB⟩ := Metric.isOpen_iff.mp hB₀ c hc
  let B := ball c r
  have hcB : c∈B := mem_ball_self hr
  have hBUV : f ⁻¹' B ⊆ U∪V := by
    intro x hx
    by_contra hxUV
    exact (hrB hx) ⟨x,hxUV,rfl⟩
  refine ⟨U,V,hU,hV,hUV,B,isOpen_ball,convex_ball c r,hcB,hBUV,?_,?_⟩
  · obtain ⟨p,hp⟩ := hFA
    refine ⟨p,hAU hp,?_⟩
    change f p∈B
    rw [show f p=c from mem_singleton_iff.mp hp.1]
    exact hcB
  · obtain ⟨q,hq⟩ := hFD
    refine ⟨q,hDV hq,?_⟩
    change f q∈B
    rw [show f q=c from mem_singleton_iff.mp hq.1]
    exact hcB

#print axioms actual_compact_disconnected_fiber_convex_trap
end CannasHarness.Smooth.Ch27HigherRank
