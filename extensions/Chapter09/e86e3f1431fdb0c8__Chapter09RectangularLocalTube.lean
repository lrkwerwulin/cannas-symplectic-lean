import CannasHarness.Chapter09NativeLocalTubular
import Mathlib.Analysis.Normed.Module.Convex
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09RectangularLocalTube
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
def restrictTube (C : Submodule ℝ E)
    (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞)
    (O : Set (N×C)) (hO : IsOpen O) :
    PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞ where
  toPartialEquiv := (e.toOpenPartialHomeomorph.restrOpen O hO).toPartialEquiv
  open_source := (e.toOpenPartialHomeomorph.restrOpen O hO).open_source
  open_target := (e.toOpenPartialHomeomorph.restrOpen O hO).open_target
  contMDiffOn_toFun := e.contMDiffOn_toFun.mono inter_subset_left
  contMDiffOn_invFun := e.contMDiffOn_invFun.mono inter_subset_left

/-- A real product ball source with convex fibers, whose zero section
is the original embedding on a genuine open base neighborhood.
This is constructed for every original point; it does not assert a
single compatible tube along all of N. -/
theorem exists_product_tube (S : ClosedSubmanifold F N E M) (p : N) :
    ∃ C : Submodule ℝ E,
      IsCompl (show Submodule ℝ E from
        (mfderiv IF IE S.inclusion p).toLinearMap.range) C ∧
      ∃ U : Set N, IsOpen U ∧ p∈U ∧ ∃ r : ℝ, 0<r ∧
        ∃ e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞,
          e.source=U×ˢball (0:C) r ∧
          (∀ q∈U,e (q,0)=S.inclusion q) ∧
          ∀ z∈e.source,
            e z=(chartAt E (S.inclusion p)).symm
              ((chartAt E (S.inclusion p)) (S.inclusion z.1)+(z.2:E)) := by
  obtain ⟨C,hC,e,he,he0,heq⟩ :=
    Ch09NativeLocalTubular.exists_local_tubular_coordinates S p
  obtain ⟨U,V,hU,hp,hV,hv,hUV⟩ :=
    mem_nhds_prod_iff'.mp (e.open_source.mem_nhds he)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hv)
  let O := U×ˢball (0:C) r
  have hO : IsOpen O := hU.prod isOpen_ball
  have hOe : O⊆e.source := fun _ hz=>hUV ⟨hz.1,hrV hz.2⟩
  let d := restrictTube C e O hO
  have hd : d.source=O := by
    change e.source∩O=O
    exact inter_eq_right.mpr hOe
  refine ⟨C,hC,U,hU,hp,r,hr,d,hd,?_,?_⟩
  · intro q hq
    exact he0 q (hOe ⟨hq,Metric.mem_ball_self hr⟩)
  · intro z hz
    exact heq z (hOe (hd ▸ hz))

#print axioms exists_product_tube
end CannasHarness.Smooth.Ch09RectangularLocalTube
