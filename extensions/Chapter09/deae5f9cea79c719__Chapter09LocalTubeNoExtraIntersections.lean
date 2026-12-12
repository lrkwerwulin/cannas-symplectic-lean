import CannasHarness.Chapter09LocalTubeContraction
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09LocalTubeNoExtraIntersections
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
open Ch09RectangularLocalTube Ch09LocalTubeContraction

omit [FiniteDimensional ℝ F] in
theorem inclusion_isClosedMap (S : ClosedSubmanifold F N E M) :
    IsClosedMap S.inclusion := by
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IE
  have hp : IsProperMap S.inclusion := isProperMap_iff_isCompact_preimage.mpr
    ⟨S.closedEmbedding.1.1.continuous,fun K hK=>S.closedEmbedding.2.2 K hK⟩
  exact hp.isClosedMap

/-- The actual open target has no extra intersections with any other
part of the original embedded submanifold. Properness is used to
remove the global outside branch before shrinking a genuine product
tube. The local inverse and tube are still constructed, not supplied. -/
theorem exists_exact_local_tube (S : ClosedSubmanifold F N E M) (p : N) :
    ∃ C : Submodule ℝ E,
      IsCompl (show Submodule ℝ E from
        (mfderiv IF IE S.inclusion p).toLinearMap.range) C ∧
      ∃ U : Set N, IsOpen U ∧ p∈U ∧ ∃ r : ℝ, 0<r ∧
        ∃ e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞,
          e.source=U×ˢball (0:C) r ∧
          (∀ q∈U,e (q,0)=S.inclusion q) ∧
          (∀ q : N,S.inclusion q∈e.target↔q∈U) := by
  obtain ⟨C,hC,U,hU,hp,r,hr,e,hs,hz,_⟩ := exists_product_tube S p
  let W := (S.inclusion '' Uᶜ)ᶜ
  have hW : IsOpen W := ((inclusion_isClosedMap S) Uᶜ hU.isClosed_compl).isOpen_compl
  have hpW : S.inclusion p∈W := by
    rintro ⟨q,hq,hqp⟩
    exact hq (S.closedEmbedding.2.1 hqp ▸ hp)
  let O := e.source∩e ⁻¹' W
  have hO : IsOpen O := e.toOpenPartialHomeomorph.isOpen_inter_preimage hW
  have hpO : (p,(0:C))∈O := by
    refine ⟨hs ▸ ⟨hp,Metric.mem_ball_self hr⟩,?_⟩
    change e (p,0)∈W
    rw [hz p hp]
    exact hpW
  obtain ⟨U₁,V,hU₁,hp₁,hV,hv,hUV⟩ := mem_nhds_prod_iff'.mp (hO.mem_nhds hpO)
  obtain ⟨r₁,hr₁,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hv)
  let O₁ := U₁×ˢball (0:C) r₁
  have hO₁ : IsOpen O₁ := hU₁.prod isOpen_ball
  have hO₁O : O₁⊆O := fun _ hx=>hUV ⟨hx.1,hrV hx.2⟩
  let d := restrictTube C e O₁ hO₁
  have hd : d.source=O₁ := by
    change e.source∩O₁=O₁
    exact inter_eq_right.mpr (fun _ hx=>(hO₁O hx).1)
  have hU₁U {q : N} (hq : q∈U₁) : q∈U := by
    have hh := (hO₁O (show (q,(0:C))∈O₁ from ⟨hq,Metric.mem_ball_self hr₁⟩)).1
    rw [hs] at hh
    exact hh.1
  have hz₁ (q : N) (hq : q∈U₁) : d (q,0)=S.inclusion q := hz q (hU₁U hq)
  have htW {m : M} (hm : m∈d.target) : m∈W := by
    have hx := d.toOpenPartialHomeomorph.map_target hm
    change d.symm m∈d.source at hx
    rw [hd] at hx
    have hh := (hO₁O hx).2
    change d (d.symm m)∈W at hh
    have hright : d (d.symm m)=m := d.toOpenPartialHomeomorph.right_inv hm
    rwa [hright] at hh
  refine ⟨C,hC,U₁,hU₁,hp₁,r₁,hr₁,d,hd,hz₁,?_⟩
  intro q
  constructor
  · intro hq
    have hqU : q∈U := by
      by_contra hn
      exact htW hq ⟨q,hn,rfl⟩
    have hleft : e.symm (S.inclusion q)=(q,0) := by
      rw [← hz q hqU]
      exact e.toOpenPartialHomeomorph.left_inv (hs ▸ ⟨hqU,Metric.mem_ball_self hr⟩)
    have hx := d.toOpenPartialHomeomorph.map_target hq
    change e.symm (S.inclusion q)∈d.source at hx
    rw [hleft,hd] at hx
    exact hx.1
  · intro hq
    have hx : (q,(0:C))∈d.source := hd ▸ ⟨hq,Metric.mem_ball_self hr₁⟩
    have hh : d (q,0)∈d.target := d.toOpenPartialHomeomorph.map_source hx
    rwa [hz₁ q hq] at hh

/-- Exact native pointwise tube together with its actual smooth
closed-strip contraction. Only S and the original point are inputs.
The global whole-N normal-bundle assembly remains separate. -/
theorem exists_exact_local_tube_contraction (S : ClosedSubmanifold F N E M) (p : N) :
    ∃ C : Submodule ℝ E,
      IsCompl (show Submodule ℝ E from
        (mfderiv IF IE S.inclusion p).toLinearMap.range) C ∧
      ∃ U : Set N, IsOpen U ∧ p∈U ∧ ∃ r : ℝ, 0<r ∧
        ∃ e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞,
          e.source=U×ˢball (0:C) r ∧
          (∀ q∈U,e (q,0)=S.inclusion q) ∧
          (∀ q : N,S.inclusion q∈e.target↔q∈U) ∧
          ContMDiffOn IE IF ∞ (retract C e) e.target ∧
          ContMDiffOn ((IR).prod IE) IE ∞ (radial C e) (Icc (0:ℝ) 1×ˢe.target) ∧
          MapsTo (radial C e) (Icc (0:ℝ) 1×ˢe.target) e.target ∧
          (∀ m∈e.target,radial C e (0,m)=S.inclusion (retract C e m)) ∧
          (∀ m∈e.target,radial C e (1,m)=m) ∧
          (∀ q∈U,retract C e (S.inclusion q)=q) ∧
          (∀ (t : ℝ) (q : N),q∈U→ radial C e (t,S.inclusion q)=S.inclusion q) := by
  obtain ⟨C,hC,U,hU,hp,r,hr,e,hs,hz,hintersection⟩ := exists_exact_local_tube S p
  obtain ⟨h0,hrq,hfixed⟩ := endpoints C e S hs hr hz
  exact ⟨C,hC,U,hU,hp,r,hr,e,hs,hz,hintersection,retract_smooth C e,radial_smooth C e hs hr,
    radial_mapsTo C e hs hr,h0,radial_one C e,hrq,hfixed⟩

#print axioms inclusion_isClosedMap
#print axioms exists_exact_local_tube
#print axioms exists_exact_local_tube_contraction
end CannasHarness.Smooth.Ch09LocalTubeNoExtraIntersections
