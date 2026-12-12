import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.OpenPartialHomeomorph.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09InjectiveLocalDiffeomorph
variable {E F H H' X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
  [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Y] [ChartedSpace H' Y]

def restrictPartial (e : PartialDiffeomorph I J X Y ∞) (U : Set X) (hU : IsOpen U) :
    PartialDiffeomorph I J X Y ∞ where
  toPartialEquiv := (e.toOpenPartialHomeomorph.restrOpen U hU).toPartialEquiv
  open_source := (e.toOpenPartialHomeomorph.restrOpen U hU).open_source
  open_target := (e.toOpenPartialHomeomorph.restrOpen U hU).open_target
  contMDiffOn_toFun := e.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := e.contMDiffOn_invFun.mono inter_subset_left

/-- A genuine single native smooth partial diffeomorphism, constructed
from local germs and injection. No global inverse or its smoothness
is supplied: local inverses are proved to agree by actual injectivity. -/
theorem exists_partialDiffeomorph [Nonempty X]
    (f : X→Y) (U : Set X) (hU : IsOpen U) (hinj : InjOn f U)
    (hf : IsLocalDiffeomorphOn I J ∞ f U) :
    ∃ e : PartialDiffeomorph I J X Y ∞,
      e.source=U ∧ (∀ x : X,e x=f x) := by
  have hLH : IsLocalHomeomorphOn f U := hf.isLocalHomeomorphOn
  have hopen : IsOpenMap (U.restrict f) := by
    apply IsOpenMap.of_nhds_le
    intro x
    change 𝓝 (f x.val) ≤ Filter.map (f ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map,hU.isOpenEmbedding_subtypeVal.map_nhds_eq x,
      hLH.map_nhds_eq x.property]
  let a := Set.InjOn.toPartialEquiv f U hinj
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict a hLH.continuousOn hopen hU
  have hsource : e.source=U := rfl
  have heq (x : X) : e x=f x := rfl
  refine ⟨{
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := hf.contMDiffOn
    contMDiffOn_invFun := ?_ },hsource,heq⟩
  intro y hy
  let x := e.symm y
  have hxU : x∈U := by
    exact e.map_target hy
  obtain ⟨Φ,hxΦ,hΦf⟩ := hf ⟨x,hxU⟩
  let r := restrictPartial I J Φ U hU
  have hxR : x∈r.source := ⟨hxΦ,hxU⟩
  have hxy : f x=y := e.right_inv hy
  have hrx : r x=f x := (hΦf hxΦ).symm
  have hyr : y∈r.target := by
    have h := r.toOpenPartialHomeomorph.map_source hxR
    change r x∈r.target at h
    rwa [hrx,hxy] at h
  have hinv : EqOn e.symm r.symm r.target := by
    intro z hz
    have hzR := r.toOpenPartialHomeomorph.map_target hz
    change r.symm z∈Φ.source∩U at hzR
    have hrz : f (r.symm z)=z := by
      have hright : r (r.symm z)=z := r.toOpenPartialHomeomorph.right_inv hz
      exact (hΦf hzR.1).trans hright
    have hzE : z∈e.target := by
      change z∈f '' U
      exact ⟨r.symm z,hzR.2,hrz⟩
    have hzU : e.symm z∈U := e.map_target hzE
    exact hinj hzU hzR.2 ((e.right_inv hzE).trans hrz.symm)
  have hrSmooth : ContMDiffAt J I ∞ r.symm y :=
    r.contMDiffOn_invFun.contMDiffAt (r.open_target.mem_nhds hyr)
  have hlocal : e.symm =ᶠ[𝓝 y] r.symm :=
    Filter.eventuallyEq_of_mem (r.open_target.mem_nhds hyr) hinv
  exact (hrSmooth.congr_of_eventuallyEq hlocal).contMDiffWithinAt

#print axioms exists_partialDiffeomorph
end CannasHarness.Smooth.Ch09InjectiveLocalDiffeomorph
