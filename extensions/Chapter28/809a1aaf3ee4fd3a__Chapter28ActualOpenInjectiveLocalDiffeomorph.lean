import Mathlib.Geometry.Manifold.LocalDiffeomorph
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualOpenInjectiveLocalDiffeomorph
variable {E F H K M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

/-- An injective native local diffeomorphism on an actual open
domain is a partial diffeomorphism onto its actual open image.
The inverse is shown smooth in the very same local inverse charts,
not merely continuous or supplied as an additional witness. -/
theorem exists_actualPartialDiffeomorph_from_injOn
    (f : M→N) (U : Set M) (hU : IsOpen U) (x₀ : M)
    (hf : IsLocalDiffeomorphOn I J ∞ f U) (hInj : InjOn f U) :
    ∃ D : PartialDiffeomorph I J M N ∞,
      D.source=U ∧ D.target=f '' U ∧ (D:M→N)=f := by
  classical
  let T := f '' U
  let g (y : N) : M := if h : y∈T then Classical.choose h else x₀
  have hg (y : N) (hy : y∈T) : g y∈U ∧ f (g y)=y := by
    simp only [g,dif_pos hy]
    exact Classical.choose_spec hy
  have hL (x : M) (hx : x∈U) : g (f x)=x :=
    hInj (hg (f x) ⟨x,hx,rfl⟩).1 hx (hg (f x) ⟨x,hx,rfl⟩).2
  have localOpen (x : M) (hx : x∈U) :
      ∃ V : Set N,IsOpen V ∧ f x∈V ∧ V⊆T ∧ ContMDiffOn J I ∞ g V := by
    obtain ⟨C,hC,hEq⟩ := hf ⟨x,hx⟩
    let V := C '' (U∩C.source)
    have hVO : IsOpen V := C.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hU.inter C.open_source) inter_subset_right
    refine ⟨V,hVO,⟨x,⟨hx,hC⟩,(hEq hC).symm⟩,?_,?_⟩
    · rintro y ⟨a,ha,rfl⟩
      exact ⟨a,ha.1,hEq ha.2⟩
    · have hT : V⊆C.target := by
        rintro y ⟨a,ha,rfl⟩
        exact C.map_source ha.2
      have he : EqOn g C.symm V := by
        rintro y ⟨a,ha,rfl⟩
        calc
          g (C a)=g (f a) := congrArg g (hEq ha.2).symm
          _=a := hL a ha.1
          _=C.symm (C a) := (C.left_inv ha.2).symm
      exact (C.contMDiffOn_invFun.mono hT).congr he
  have hT : IsOpen T := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨V,hVO,hV,hSub,_⟩ := localOpen x hx
    exact ⟨V,hSub,hVO,hV⟩
  have hG : ContMDiffOn J I ∞ g T := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨V,hVO,hV,_hSub,hC⟩ := localOpen x hx
    exact (hC.contMDiffAt (hVO.mem_nhds hV)).contMDiffWithinAt
  let D : PartialDiffeomorph I J M N ∞ := {
    toPartialEquiv := {
      toFun := f
      invFun := g
      source := U
      target := T
      map_source' := fun x hx↦⟨x,hx,rfl⟩
      map_target' := fun y hy↦(hg y hy).1
      left_inv' := hL
      right_inv' := fun y hy↦(hg y hy).2 }
    open_source := hU
    open_target := hT
    contMDiffOn_toFun := hf.contMDiffOn
    contMDiffOn_invFun := hG }
  exact ⟨D,rfl,rfl,rfl⟩

end CannasHarness.Chapter28ActualOpenInjectiveLocalDiffeomorph
