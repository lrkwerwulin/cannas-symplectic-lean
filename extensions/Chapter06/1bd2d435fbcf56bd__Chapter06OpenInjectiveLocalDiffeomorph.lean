import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! A compatible smooth local diffeomorphism already injective on an
actual open domain is a single native smooth partial diffeomorphism
on precisely that domain. No compactness or supplied inverse. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F H H' X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]
  [Nonempty X]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}

theorem partialDiffeomorph_of_open_injective_local {n : WithTop ℕ∞}
    {U : Set X} (hU : IsOpen U) (f : X → Y) (hf : ContMDiffOn I J n f U)
    (hi : InjOn f U) (hLocal : ∀ x ∈ U, IsLocalDiffeomorphAt I J n f x) :
    ∃ e : PartialDiffeomorph I J X Y n, e.source = U ∧ e.target = f '' U ∧
      EqOn e f U := by
  have hImage (W : Set X) (hW : IsOpen W) (hWU : W ⊆ U) : IsOpen (f '' W) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨A,hAx,hEq⟩ := hLocal x (hWU hx)
    let T := W ∩ A.source
    have hT : IsOpen (A '' T) :=
      A.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hW.inter A.open_source) inter_subset_right
    have hmem : f x ∈ A '' T := ⟨x,⟨hx,hAx⟩,(hEq hAx).symm⟩
    apply Filter.mem_of_superset (hT.mem_nhds hmem)
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hz.1,hEq hz.2⟩
  have hOpen : IsOpenMap (U.restrict f) := by
    intro W hW
    have hVo : IsOpen ((Subtype.val : U → X) '' W) := hU.isOpenMap_subtype_val _ hW
    have hVu : ((Subtype.val : U → X) '' W) ⊆ U := by
      rintro _ ⟨x,_,rfl⟩
      exact x.prop
    change IsOpen ((fun x : U => f x.val) '' W)
    simpa only [image_image] using hImage _ hVo hVu
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict hi.toPartialEquiv hf.continuousOn hOpen hU
  have hE : (e : X → Y) = f := rfl
  have hs : e.source = U := rfl
  have ht : e.target = f '' U := rfl
  have hF : ContMDiffOn I J n e e.source := by simpa only [hE,hs] using hf
  have hInv : ContMDiffOn J I n e.symm e.target := by
    intro y hy
    let x := e.symm y
    have hx : x ∈ U := e.map_target hy
    obtain ⟨A,hAx,hEq⟩ := hLocal x hx
    let B := A.toOpenPartialHomeomorph
    let T := B '' (U ∩ A.source)
    have hTo : IsOpen T :=
      B.isOpen_image_of_subset_source (hU.inter A.open_source) inter_subset_right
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
  exact ⟨⟨e.toPartialEquiv,e.open_source,e.open_target,hF,hInv⟩,hs,ht,fun _ _ => rfl⟩

#print axioms partialDiffeomorph_of_open_injective_local
end CannasHarness.Smooth.Ch06RiemannianCoordinates
