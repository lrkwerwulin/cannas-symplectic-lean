import Mathlib.Topology.Algebra.Module.Equiv
import CannasHarness.ConnectedIntervalPreimage
import CannasHarness.SingularFiberNeighborhood
import CannasHarness.DenseDirectionSlice
import Mathlib.Analysis.Normed.Module.Convex

/-! Conditional assembly of the regular-partial-level method. The hypotheses
distinguish geometric density and scalar connectedness from the topology. -/
set_option autoImplicit false
open Set

namespace CannasHarness.SingularSegmentAssembly

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem mem_segment_iff_split_coordinate (e : E ≃L[ℝ] Z × ℝ) {x y w : E} {b : Z}
    (hx : (e x).1 = b) (hy : (e y).1 = b) :
    w ∈ segment ℝ x y ↔ (e w).1 = b ∧ (e w).2 ∈ uIcc (e x).2 (e y).2 := by
  rw [← segment_eq_uIcc]
  constructor
  · rintro ⟨i,j,hi,hj,hij,hw⟩
    have h := congrArg e hw
    rw [map_add,map_smul,map_smul] at h
    refine ⟨?_, ⟨i,j,hi,hj,hij,congrArg Prod.snd h⟩⟩
    have h' := congrArg Prod.fst h
    change i • (e x).1 + j • (e y).1 = (e w).1 at h'
    rw [hx,hy,← add_smul,hij,one_smul] at h'
    exact h'.symm
  · rintro ⟨hw, i,j,hi,hj,hij,h₂⟩
    refine ⟨i,j,hi,hj,hij,e.injective ?_⟩
    rw [map_add,map_smul,map_smul]
    apply Prod.ext
    · change i • (e x).1 + j • (e y).1 = (e w).1
      rw [hx,hy,hw,← add_smul,hij,one_smul]
    · exact h₂

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

def partialLevel (f : X → E) (e : E ≃L[ℝ] Z × ℝ) (b : Z) : Set X :=
  {p | (e (f p)).1 = b}

def lastHeight (f : X → E) (e : E ≃L[ℝ] Z × ℝ) (b : Z) (p : partialLevel f e b) : ℝ :=
  (e (f p.val)).2

/-- The entire preimage of the segment is the image of the closed height
interval inside the actual partial-level subtype. -/
theorem preconnected_preimage_segment (f : X → E) (hf : Continuous f)
    (e : E ≃L[ℝ] Z × ℝ) (b : Z)
    (hC : IsPreconnected (partialLevel f e b))
    (hF : ∀ t : ℝ, IsPreconnected (lastHeight f e b ⁻¹' {t}))
    (x y : E) (hx : (e x).1 = b) (hy : (e y).1 = b) :
    IsPreconnected (f ⁻¹' segment ℝ x y) := by
  let A := partialLevel f e b
  have ha : IsClosed A := isClosed_singleton.preimage (e.continuous.comp hf).fst
  letI : CompactSpace A := isCompact_iff_compactSpace.mp ha.isCompact
  letI : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hC
  let h : A → ℝ := lastHeight f e b
  have hh : Continuous h := ((e.continuous.comp hf).comp continuous_subtype_val).snd
  let I := uIcc (e x).2 (e y).2
  have hpre : IsPreconnected (h ⁻¹' I) :=
    ConnectedIntervalPreimage.compact_preconnected_preimage_Icc h hh hF _ _
  have him : Subtype.val '' (h ⁻¹' I) = f ⁻¹' segment ℝ x y := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact (mem_segment_iff_split_coordinate e hx hy).2 ⟨q.property,hq⟩
    · intro hp
      obtain ⟨hb,ht⟩ := (mem_segment_iff_split_coordinate e hx hy).1 hp
      exact ⟨⟨p,hb⟩,ht,rfl⟩
  rw [← him]
  exact hpre.image _ continuous_subtype_val.continuousOn

/-- Once the dense rational-slice data and preconnected scalar fibers on
regular partial levels are supplied, no separate regularity of the vector
value being tested is required. -/
theorem preconnected_every_fiber
    [T2Space X]
    (f : X → E) (hf : Continuous f)
    (D : Set E) (hD : Dense D) (e : E → E ≃L[ℝ] Z × ℝ) (Good : E → Set Z)
    (hkill : ∀ d ∈ D, (e d d).1 = 0)
    (hdense : ∀ d ∈ D, Dense (Good d))
    (hIm : ∀ S : Set X, IsOpen S → S.Nonempty →
      ∃ O : Set E, IsOpen O ∧ O.Nonempty ∧ O ⊆ f '' S)
    (hLevel : ∀ d ∈ D, ∀ b ∈ Good d, IsPreconnected (partialLevel f (e d) b))
    (hScalar : ∀ d ∈ D, ∀ b ∈ Good d, ∀ t : ℝ,
      IsPreconnected (lastHeight f (e d) b ⁻¹' {t}))
    (c : E) : IsPreconnected (f ⁻¹' {c}) := by
  refine SingularFiberNeighborhood.preconnected_fiber_of_crossing_sets f hf hf.isClosedMap c ?_
  intro U V hU hV hnU hnV B hB hc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB c hc
  let B' := Metric.ball c r
  have hc' : c ∈ B' := Metric.mem_ball_self hr
  have hA (S : Set X) (hS : ((f ⁻¹' {c}) ∩ S).Nonempty) : (S ∩ f ⁻¹' B').Nonempty := by
    obtain ⟨p,hp,hpS⟩ := hS
    have hp' : f p = c := hp
    refine ⟨p,hpS,?_⟩
    change f p ∈ B'
    rwa [hp']
  obtain ⟨O₀,ho₀,hn₀,himg₀⟩ := hIm (U ∩ f ⁻¹' B')
      (hU.inter (Metric.isOpen_ball.preimage hf)) (hA U hnU)
  obtain ⟨O₁,ho₁,hn₁,himg₁⟩ := hIm (V ∩ f ⁻¹' B')
      (hV.inter (Metric.isOpen_ball.preimage hf)) (hA V hnV)
  have hsub (O S : Set _) (hs : O ⊆ f '' (S ∩ f ⁻¹' B')) : O ⊆ B' := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := hs hq
    exact hp.2
  let P (d : E) : E →ₗ[ℝ] Z := (LinearMap.fst ℝ Z ℝ).comp (e d).toLinearEquiv.toLinearMap
  have hP (d : E) : IsOpenMap (P d) := isOpenMap_fst.comp (e d).toHomeomorph.isOpenMap
  obtain ⟨d,hd,b,hb,x,y,hx,hy,hxy⟩ :=
    DenseDirectionSlice.exists_regular_slice_segment D hD P Good hkill (fun d _ ↦ hP d)
      hdense B' O₀ O₁ (convex_ball c r) ho₀ ho₁ hn₀ hn₁ (hsub O₀ U himg₀) (hsub O₁ V himg₁)
  have hxSeg : x ∈ segment ℝ x y := left_mem_segment ℝ x y
  have hySeg : y ∈ segment ℝ x y := right_mem_segment ℝ x y
  have hx' : (e d x).1 = b := (hxy hxSeg).2
  have hy' : (e d y).1 = b := (hxy hySeg).2
  refine ⟨f ⁻¹' segment ℝ x y,
    preconnected_preimage_segment f hf (e d) b (hLevel d hd b hb)
      (hScalar d hd b hb) x y hx' hy', ?_, ?_, ?_⟩
  · intro p hp
    exact hball (hxy hp).1
  · obtain ⟨p,hp,he⟩ := himg₀ hx
    exact ⟨p,show f p ∈ segment ℝ x y from he.symm ▸ hxSeg,hp.1⟩
  · obtain ⟨p,hp,he⟩ := himg₁ hy
    exact ⟨p,show f p ∈ segment ℝ x y from he.symm ▸ hySeg,hp.1⟩

end CannasHarness.SingularSegmentAssembly
