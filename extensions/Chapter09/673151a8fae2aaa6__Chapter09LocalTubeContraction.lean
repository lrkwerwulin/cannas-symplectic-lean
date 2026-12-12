import CannasHarness.Chapter09RectangularLocalTube
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09LocalTubeContraction
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

def retract (C : Submodule ℝ E)
    (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞) (m : M) : N := (e.symm m).1

def radial (C : Submodule ℝ E)
    (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞) (tm : ℝ×M) : M :=
  e ((e.symm tm.2).1,tm.1 • (e.symm tm.2).2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold IE ∞ M] [IsManifold IF ∞ N] in
theorem retract_smooth (C : Submodule ℝ E)
    (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞) : ContMDiffOn IE IF ∞ (retract C e) e.target :=
  fun m hm=>(e.contMDiffOn_invFun m hm).fst

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold IE ∞ M] [IsManifold IF ∞ N] in
theorem radial_source (C : Submodule ℝ E)
    (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞) {U : Set N} {r : ℝ}
    (hs : e.source=U×ˢball (0:C) r) (hr : 0<r)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (m : M) (hm : m∈e.target) :
    ((e.symm m).1,t • (e.symm m).2)∈e.source := by
  have hx := e.toOpenPartialHomeomorph.map_target hm
  change e.symm m∈e.source at hx
  rw [hs] at hx ⊢
  exact ⟨hx.1,(convex_ball (0:C) r).smul_mem_of_zero_mem
    (Metric.mem_ball_self hr) hx.2 ht⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold IE ∞ M] [IsManifold IF ∞ N] in
theorem radial_mapsTo (C : Submodule ℝ E)
    (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞) {U : Set N} {r : ℝ}
    (hs : e.source=U×ˢball (0:C) r) (hr : 0<r) :
    MapsTo (radial C e) (Icc (0:ℝ) 1×ˢe.target) e.target :=
  fun tm htm=>e.toOpenPartialHomeomorph.map_source
    (radial_source C e hs hr tm.1 htm.1 tm.2 htm.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold IE ∞ M] [IsManifold IF ∞ N] in
theorem radial_smooth (C : Submodule ℝ E)
    (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞) {U : Set N} {r : ℝ}
    (hs : e.source=U×ˢball (0:C) r) (hr : 0<r) :
    ContMDiffOn ((IR).prod IE) IE ∞ (radial C e) (Icc (0:ℝ) 1×ˢe.target) := by
  have hi : ContMDiffOn ((IR).prod IE) ((IF).prod 𝓘(ℝ,C)) ∞
      (fun tm : ℝ×M=>e.symm tm.2) (Icc (0:ℝ) 1×ˢe.target) :=
    e.contMDiffOn_invFun.comp contMDiff_snd.contMDiffOn (fun _ ht=>ht.2)
  have hp : ContMDiffOn ((IR).prod IE) ((IF).prod 𝓘(ℝ,C)) ∞
      (fun tm : ℝ×M=>((e.symm tm.2).1,tm.1 • (e.symm tm.2).2))
      (Icc (0:ℝ) 1×ˢe.target) :=
    fun tm ht=>(hi tm ht).fst.prodMk (contMDiffWithinAt_fst.smul (hi tm ht).snd)
  exact e.contMDiffOn_toFun.comp hp
    (fun tm ht=>radial_source C e hs hr tm.1 ht.1 tm.2 ht.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold IE ∞ M] [IsManifold IF ∞ N] in
theorem radial_one (C : Submodule ℝ E)
    (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞) (m : M) (hm : m∈e.target) : radial C e (1,m)=m := by
  change e ((e.symm m).1,(1:ℝ) • (e.symm m).2)=m
  rw [one_smul]
  exact e.toOpenPartialHomeomorph.right_inv hm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem endpoints (C : Submodule ℝ E)
    (e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞) (S : ClosedSubmanifold F N E M) {U : Set N} {r : ℝ}
    (hs : e.source=U×ˢball (0:C) r) (hr : 0<r)
    (hz : ∀ q∈U,e (q,0)=S.inclusion q) :
    (∀ m∈e.target,radial C e (0,m)=S.inclusion (retract C e m)) ∧
      (∀ q∈U,retract C e (S.inclusion q)=q) ∧
      (∀ (t : ℝ) (q : N),q∈U→ radial C e (t,S.inclusion q)=S.inclusion q) := by
  have hleft (q : N) (hq : q∈U) : e.symm (S.inclusion q)=(q,0) := by
    rw [← hz q hq]
    exact e.toOpenPartialHomeomorph.left_inv (hs ▸ ⟨hq,Metric.mem_ball_self hr⟩)
  refine ⟨?_,?_,?_⟩
  · intro m hm
    have hx := e.toOpenPartialHomeomorph.map_target hm
    change e.symm m∈e.source at hx
    rw [hs] at hx
    simpa only [radial,zero_smul,retract] using hz (e.symm m).1 hx.1
  · intro q hq
    exact congrArg Prod.fst (hleft q hq)
  · intro t q hq
    simp only [radial,hleft q hq,smul_zero]
    exact hz q hq

/-- Native locally constructed smooth deformation retraction onto the
original embedded open base piece, with an actual convex-fiber tube.
This supplies no global compatible tube along all of N and therefore
is explicitly only a local ingredient of original Theorem9.2. -/
theorem exists_local_tube_contraction (S : ClosedSubmanifold F N E M) (p : N) :
    ∃ C : Submodule ℝ E,
      IsCompl (show Submodule ℝ E from
        (mfderiv IF IE S.inclusion p).toLinearMap.range) C ∧
      ∃ U : Set N, IsOpen U ∧ p∈U ∧ ∃ r : ℝ, 0<r ∧
        ∃ e : PartialDiffeomorph ((IF).prod 𝓘(ℝ,C)) IE (N×C) M ∞,
          e.source=U×ˢball (0:C) r ∧
          (∀ q∈U,e (q,0)=S.inclusion q) ∧
          ContMDiffOn IE IF ∞ (retract C e) e.target ∧
          ContMDiffOn ((IR).prod IE) IE ∞ (radial C e) (Icc (0:ℝ) 1×ˢe.target) ∧
          MapsTo (radial C e) (Icc (0:ℝ) 1×ˢe.target) e.target ∧
          (∀ m∈e.target,radial C e (0,m)=S.inclusion (retract C e m)) ∧
          (∀ m∈e.target,radial C e (1,m)=m) ∧
          (∀ q∈U,retract C e (S.inclusion q)=q) ∧
          (∀ (t : ℝ) (q : N),q∈U→ radial C e (t,S.inclusion q)=S.inclusion q) := by
  obtain ⟨C,hC,U,hU,hp,r,hr,e,hs,hz,_⟩ := Ch09RectangularLocalTube.exists_product_tube S p
  obtain ⟨h0,hrq,hfixed⟩ := endpoints C e S hs hr hz
  exact ⟨C,hC,U,hU,hp,r,hr,e,hs,hz,retract_smooth C e,radial_smooth C e hs hr,
    radial_mapsTo C e hs hr,h0,radial_one C e,hrq,hfixed⟩

#print axioms retract_smooth
#print axioms radial_mapsTo
#print axioms radial_smooth
#print axioms radial_one
#print axioms endpoints
#print axioms exists_local_tube_contraction
end CannasHarness.Smooth.Ch09LocalTubeContraction
