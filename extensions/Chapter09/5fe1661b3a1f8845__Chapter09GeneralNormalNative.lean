import CannasHarness.Chapter09GeneralNormalAtlas
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09GeneralNormalNative
open Ch09GeneralNormalFrames Ch09GeneralNormalTrivialization Ch09GeneralNormalAtlas
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IZ" => ModelWithCorners.prod IF (ModelWithCorners.tangent IE)

/-- The real normal inclusion is C-infinity for the constructed atlas
on the ORIGINAL subspace topology, in arbitrary codimension. -/
theorem native_inclusion_smooth (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ContMDiff IE IZ ∞ (Subtype.val : OrthogonalNormalBundle S g→N×TangentBundle IE M) := by
  letI := nativeAtlas S g
  letI := native_manifold S g
  intro n
  let c := chart S g n.1.1
  have hn : n∈c.source := (chart_source S g _ n).mpr (data S g n.1.1).center
  have hc : ContMDiffAt IE IE ∞ c n :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas n) hn
  have hi := inverse_ambient_smoothAt S g n.1.1 (c n) (c.map_source hn)
  apply (hi.comp n hc).congr_of_eventuallyEq
  have hN : ∀ᶠ z : OrthogonalNormalBundle S g in 𝓝 n,z∈c.source := c.open_source.mem_nhds hn
  exact hN.mono (fun z hz=>(congrArg Subtype.val (c.left_inv hz)).symm)

/-- The constructed native normal inclusion is a genuine immersion.
A smooth local chart extension supplies its actual differential left
inverse; no immersion or normal atlas hypothesis is supplied. -/
theorem native_inclusion_injective_mfderiv (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∀ n : OrthogonalNormalBundle S g,Function.Injective
      (mfderiv IE IZ (Subtype.val : OrthogonalNormalBundle S g→N×TangentBundle IE M) n) := by
  letI := nativeAtlas S g
  letI := native_manifold S g
  intro n
  let c := chart S g n.1.1
  let f : OrthogonalNormalBundle S g→N×TangentBundle IE M := Subtype.val
  let R := Ch09GeneralNormalAtlas.extension S g n.1.1
  have hn : n∈c.source := (chart_source S g _ n).mpr (data S g n.1.1).center
  have hR := Ch09GeneralNormalAtlas.extension_smoothAt S g n.1.1 n hn
  have hf := (native_inclusion_smooth S g n).mdifferentiableAt (by simp)
  have hd := mfderiv_comp n (hR.mdifferentiableAt (by simp)) hf
  have heq : R ∘ f=(c : OrthogonalNormalBundle S g→E) := rfl
  rw [heq] at hd
  have hcinj : Function.Injective (mfderiv IE IE c n) :=
    ((mdifferentiable_chart (I := IE) n).mfderiv hn).injective
  intro u v huv
  apply hcinj
  rw [hd]
  exact congrArg (mfderiv IZ IE R (f n)) huv

theorem native_projection_smooth (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ContMDiff IE IF ∞ (fun n : OrthogonalNormalBundle S g=>n.1.1) := by
  letI := nativeAtlas S g
  exact (native_inclusion_smooth S g).fst

/-- The original local trivialization's actual inverse is native smooth;
this is proved from the genuine normal charts, not declared by transport. -/
theorem inverse_native_smoothAt (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (z : N×fixedNormal S g p) (hz : z.1∈(data S g p).domain) :
    letI := nativeAtlas S g
    ContMDiffAt ((IF).prod 𝓘(ℝ,fixedNormal S g p)) IE ∞
      (inverse S g p (data S g p)) z := by
  letI := nativeAtlas S g
  letI := native_manifold S g
  let t := localTriv S g p (data S g p)
  let c := chart S g p
  let j := productChart S g p
  have hzt : z∈t.target := ⟨hz,mem_univ _⟩
  have hzj : z∈j.source := by
    change (z.1∈(chartAt F p).source ∧ z.2∈(univ : Set (fixedNormal S g p))) ∧
      ((chartAt F p) z.1,z.2)∈(univ : Set (F×fixedNormal S g p))
    exact ⟨⟨((data S g p).domain_patch hz).1,mem_univ _⟩,mem_univ _⟩
  have hzct : j z∈c.target := by
    change j z∈j.target ∧ j.symm (j z)∈t.target
    refine ⟨j.toOpenPartialHomeomorph.map_source hzj,?_⟩
    have hjz : j.symm (j z)=z := j.toOpenPartialHomeomorph.left_inv hzj
    rw [hjz]
    exact hzt
  have hmem : c∈IsManifold.maximalAtlas IE ∞ (OrthogonalNormalBundle S g) := by
    exact IsManifold.chart_mem_maximalAtlas (orthogonalNormalPoint (S := S) (g := g) p 0)
  have hc := (contMDiffOn_symm_of_mem_maximalAtlas hmem).contMDiffAt (c.open_target.mem_nhds hzct)
  have hj := j.contMDiffOn_toFun.contMDiffAt (j.open_source.mem_nhds hzj)
  apply (hc.comp z hj).congr_of_eventuallyEq
  have hN : ∀ᶠ a : N×fixedNormal S g p in 𝓝 z,a∈j.source := j.open_source.mem_nhds hzj
  filter_upwards [hN] with a ha
  change inverse S g p (data S g p) a=
    inverse S g p (data S g p) (j.symm (j a))
  have hja : j.symm (j a)=a := j.toOpenPartialHomeomorph.left_inv ha
  exact congrArg (inverse S g p (data S g p)) hja.symm

/-- Forward coefficient smoothness in the actual normal atlas. -/
theorem forward_native_smoothAt (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (p : N) (n : OrthogonalNormalBundle S g) (hn : n.1.1∈(data S g p).domain) :
    letI := nativeAtlas S g
    ContMDiffAt IE ((IF).prod 𝓘(ℝ,fixedNormal S g p)) ∞ (forward S g p) n := by
  letI := nativeAtlas S g
  letI := native_manifold S g
  let c := chart S g p
  let j := productChart S g p
  have hnc : n∈c.source := (chart_source S g p n).mpr hn
  have hnj : forward S g p n∈j.source := hnc.2
  have hcy : c n∈j.target := j.toOpenPartialHomeomorph.map_source hnj
  have hmem : c∈IsManifold.maximalAtlas IE ∞ (OrthogonalNormalBundle S g) :=
    IsManifold.chart_mem_maximalAtlas (orthogonalNormalPoint (S := S) (g := g) p 0)
  have hc := (contMDiffOn_of_mem_maximalAtlas hmem).contMDiffAt (c.open_source.mem_nhds hnc)
  have hj := j.contMDiffOn_invFun.contMDiffAt (j.open_target.mem_nhds hcy)
  apply (hj.comp n hc).congr_of_eventuallyEq
  have hN : ∀ᶠ a : OrthogonalNormalBundle S g in 𝓝 n,a∈c.source := c.open_source.mem_nhds hnc
  filter_upwards [hN] with a ha
  change forward S g p a=j.symm (j (forward S g p a))
  exact (j.toOpenPartialHomeomorph.left_inv ha.2).symm

def nativeTriv (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p : N) :
    letI := nativeAtlas S g
    PartialDiffeomorph IE ((IF).prod 𝓘(ℝ,fixedNormal S g p))
      (OrthogonalNormalBundle S g) (N×fixedNormal S g p) ∞ := by
  letI := nativeAtlas S g
  exact {
    toPartialEquiv := (localTriv S g p (data S g p)).toPartialEquiv
    open_source := (localTriv S g p (data S g p)).open_source
    open_target := (localTriv S g p (data S g p)).open_target
    contMDiffOn_toFun := fun n hn=>(forward_native_smoothAt S g p n hn).contMDiffWithinAt
    contMDiffOn_invFun := fun z hz=>(inverse_native_smoothAt S g p z hz.1).contMDiffWithinAt }

#print axioms native_inclusion_smooth
#print axioms native_inclusion_injective_mfderiv
#print axioms native_projection_smooth
#print axioms inverse_native_smoothAt
#print axioms forward_native_smoothAt
#print axioms nativeTriv
end CannasHarness.Smooth.Ch09GeneralNormalNative
