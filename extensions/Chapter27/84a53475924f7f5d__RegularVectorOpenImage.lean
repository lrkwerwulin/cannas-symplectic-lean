import CannasHarness.CodexAIGCChapter27PartialLevelNormalCoordinate
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
open Set
open scoped ContDiff

namespace CannasHarness.RegularVectorOpenImage

variable {K N W : Type*}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The actual map sends any chosen open through its split regular point to a
set containing a neighborhood of the image point. -/
theorem exists_open_subset_vector_image
    (f : K × N → W) (U : Set (K × N)) (hU : IsOpen U) (x : K × N) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (L : K × N →L[ℝ] W) (hd : HasFDerivAt f L x)
    (hs : Function.Surjective (fun k : K ↦ L (k,0))) :
    ∃ V : Set W, IsOpen V ∧ f x ∈ V ∧ V ⊆ f '' U := by
  let C : K →L[ℝ] W := L.comp ((ContinuousLinearMap.id ℝ K).prod (0 : K →L[ℝ] N))
  have hC : Function.Surjective C := hs
  obtain ⟨B,hBC⟩ := C.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hC)
  have hB (a : W) : L (B a,0) = a :=
    congrArg (fun g : W →L[ℝ] W ↦ g a) hBC
  obtain ⟨e,hex,heU,he0,hlinear⟩ :=
    Chapter27PartialLevelNormalCoordinate.regularVector_linear_coordinate_preserving_normal
      f U hU x hx hf L hd B hB
  let g : W → K × N := fun v ↦ (B (v - f x),0)
  let V : Set W := g ⁻¹' e.target
  have hg : Continuous g :=
    (B.continuous.comp (continuous_id.sub continuous_const)).prodMk continuous_const
  have h0 : g (f x) = 0 := by simp [g]
  refine ⟨V,e.open_target.preimage hg,?_,?_⟩
  · change g (f x) ∈ e.target
    rw [h0, ← he0]
    exact e.map_source hex
  · intro v hv
    have hgv : g v ∈ e.target := hv
    let u := e.symm (g v)
    have hu : u ∈ e.source := e.map_target hgv
    refine ⟨u,heU hu,?_⟩
    have he : e u = g v := e.right_inv hgv
    have hl := (hlinear u hu).1
    rw [he] at hl
    change L (B (v - f x),0) = f u - f x at hl
    rw [hB] at hl
    exact (sub_left_inj.mp hl).symm

/-- Local openness at a dense set of points gives the open pieces required
by the regular-slice segment argument. -/
theorem exists_open_piece_of_dense_local_image
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (Reg : Set X) (hReg : Dense Reg)
    (h : ∀ x ∈ Reg, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ V : Set Y, IsOpen V ∧ f x ∈ V ∧ V ⊆ f '' U)
    (U : Set X) (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ V ⊆ f '' U := by
  obtain ⟨x,hx,hxU⟩ := hReg.exists_mem_open hU hn
  obtain ⟨V,hV,hm,hs⟩ := h x hx U hU hxU
  exact ⟨V,hV,⟨f x,hm⟩,hs⟩

end CannasHarness.RegularVectorOpenImage
