import CannasHarness.Chapter06RiemannianCompactBranchInjectivity
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! A true local diffeomorphism along a compact set, injective on the
compact set itself, glues to one partial diffeomorphism over an open
neighborhood. Smoothness of the inverse is checked in actual branches. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [T2Space N] [Nonempty M]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}

theorem compact_partialDiffeomorph_of_local {n : WithTop ℕ∞}
    {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : M → N) (hf : ContMDiffOn I J n f U) (hInj : InjOn f K)
    (hLocal : ∀ x ∈ K, IsLocalDiffeomorphAt I J n f x) :
    ∃ e : PartialDiffeomorph I J M N n, K ⊆ e.source ∧ e.source ⊆ U ∧
      EqOn e f e.source := by
  let D := U ∩ {x | IsLocalDiffeomorphAt I J n f x}
  have hDo : IsOpen D := hU.inter (isOpen_iff_mem_nhds.mpr fun x (hx : IsLocalDiffeomorphAt I J n f x) => by
    obtain ⟨A,hAx,hEq⟩ := hx
    exact Filter.mem_of_superset (A.open_source.mem_nhds hAx) (fun y hy => ⟨A,hy,hEq⟩))
  have hKD : K ⊆ D := fun x hx => ⟨hKU hx,hLocal x hx⟩
  have hInjNear (x : M) (hx : x ∈ K) : ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ InjOn f W := by
    obtain ⟨A,hAx,hEq⟩ := hLocal x hx
    refine ⟨A.source,A.open_source,hAx,?_⟩
    intro a ha b hb hab
    exact A.toPartialEquiv.injOn ha hb ((hEq ha).symm.trans (hab.trans (hEq hb)))
  obtain ⟨V,hVo,hKV,hVD,hVI⟩ :=
    compact_injective_neighborhood_of_local hK hDo hKD f (hf.continuousOn.mono inter_subset_left) hInj hInjNear
  have hVu : V ⊆ U := hVD.trans inter_subset_left
  have hImage (W : Set M) (hWo : IsOpen W) (hWV : W ⊆ V) : IsOpen (f '' W) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨A,hAx,hEq⟩ := (hVD (hWV hx)).2
    let T := W ∩ A.source
    have hT : IsOpen (A '' T) :=
      A.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hWo.inter A.open_source) inter_subset_right
    have hmem : f x ∈ A '' T := ⟨x,⟨hx,hAx⟩,(hEq hAx).symm⟩
    apply Filter.mem_of_superset (hT.mem_nhds hmem)
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hy.1,hEq hy.2⟩
  have hOpen : IsOpenMap (V.restrict f) := by
    intro W hW
    have hM : IsOpen ((Subtype.val : V → M) '' W) := hVo.isOpenMap_subtype_val _ hW
    have hMM : ((Subtype.val : V → M) '' W) ⊆ V := by
      rintro _ ⟨x,_,rfl⟩
      exact x.prop
    have h := hImage _ hM hMM
    change IsOpen ((fun x : V => f x.val) '' W)
    simpa only [image_image] using h
  let e : OpenPartialHomeomorph M N :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict hVI.toPartialEquiv (hf.continuousOn.mono hVu) hOpen hVo
  have hES : e.source = V := rfl
  have hEF : (e : M → N) = f := rfl
  have hEsm : ContMDiffOn I J n e e.source := by
    rw [hEF,hES]
    exact hf.mono hVu
  have hInv : ContMDiffOn J I n e.symm e.target := by
    intro y hy
    let x := e.symm y
    have hx : x ∈ V := e.map_target hy
    obtain ⟨A,hAx,hEq⟩ := (hVD hx).2
    let B := A.toOpenPartialHomeomorph
    let T := B '' (V ∩ A.source)
    have hTo : IsOpen T :=
      B.isOpen_image_of_subset_source (hVo.inter A.open_source) inter_subset_right
    have hxy : f x = y := e.right_inv hy
    have hTy : y ∈ T := ⟨x,⟨hx,hAx⟩,(hEq hAx).symm.trans hxy⟩
    have hAy : y ∈ A.target := by
      obtain ⟨z,hz,h⟩ := hTy
      exact h ▸ B.map_source hz.2
    have hLocEq : e.symm =ᶠ[𝓝 y] B.symm := by
      filter_upwards [hTo.mem_nhds hTy] with w hw
      obtain ⟨z,hz,rfl⟩ := hw
      have h1 : e z = B z := hEq hz.2
      rw [← h1,e.left_inv (show z ∈ e.source from hz.1),h1,B.left_inv hz.2]
    have hA := A.symm.contMDiffOn.contMDiffAt (A.open_target.mem_nhds hAy)
    exact (hA.congr_of_eventuallyEq hLocEq).contMDiffWithinAt
  exact ⟨⟨e.toPartialEquiv,e.open_source,e.open_target,hEsm,hInv⟩,hKV,hVu,fun _ _ => rfl⟩

#print axioms compact_partialDiffeomorph_of_local
end CannasHarness.Smooth.Ch06RiemannianCoordinates
