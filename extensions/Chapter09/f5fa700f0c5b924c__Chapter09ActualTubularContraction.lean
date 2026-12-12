import CannasHarness.Chapter09NormalRadialCore
import CannasHarness.Chapter09NoncompactNormalTube
import CannasHarness.Chapter13SmoothMetricExhaustion
import CannasHarness.CodexAIGCFlow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09ActualTubularContraction
open Ch09GeneralNormalAtlas Ch09GeneralNormalNative Ch09NativeNormalScaling Ch09NormalRadialCore
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- A genuine normal tubular diffeomorphism yields a genuine smooth
radial deformation retraction after a proved OPEN invariant shrinkage.
The result retains the actual original closed-strip convention. -/
theorem retracts_from_actual_normal_tube (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∀ e : PartialDiffeomorph IE IE (OrthogonalNormalBundle S g) M ∞,
      (∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈e.source ∧
        e (orthogonalNormalPoint p 0)=S.inclusion p) →
      ∃ U : Set M,SmoothlyRetractsTo S U := by
  letI := nativeAtlas S g
  letI := native_manifold S g
  intro e he
  let O := radialCore S g e.source
  have hO : IsOpen O := radialCore_open S g e.source e.open_source
  have hsub : O⊆e.source := radialCore_subset S g e.source
  have hOz (p : N) : orthogonalNormalPoint (S := S) (g := g) p 0∈O :=
    zero_mem_radialCore S g e.source (fun p=>(he p).1) p
  let U : Set M := e.target ∩ e.invFun⁻¹' O
  have hU : IsOpen U :=
    e.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hO
  have hinv (q : N) : e.invFun (S.inclusion q)=orthogonalNormalPoint (S := S) (g := g) q 0 := by
    rw [←(he q).2]
    exact e.toPartialEquiv.left_inv (he q).1
  have hiU (q : N) : S.inclusion q∈U := by
    refine ⟨?_,?_⟩
    · have h := e.toPartialEquiv.map_source (he q).1
      rwa [(he q).2] at h
    · change e.invFun (S.inclusion q)∈O
      rw [hinv]
      exact hOz q
  let r : M→N := fun x=>(e.invFun x).1.1
  let H : M×ℝ→M := fun z=>e (scale S g z.2 (e.invFun z.1))
  have hr : ContMDiffOn IE IF ∞ r U := by
    intro x hx
    have hInv : ContMDiffAt IE IE ∞ e.invFun x :=
      e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hx.1)
    have hP : ContMDiffAt IE IF ∞
        (fun n : OrthogonalNormalBundle S g=>n.1.1) (e.invFun x) :=
      native_projection_smooth S g (e.invFun x)
    exact (ContMDiffAt.comp (f := e.invFun)
      (g := fun n : OrthogonalNormalBundle S g=>n.1.1) x hP hInv).contMDiffWithinAt
  have hH : ContMDiffOn ((IE).prod IR) IE ∞ H (U×ˢtimeInterval) := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have hn : e.invFun x∈O := hx.2
    have hscale : scale S g t (e.invFun x)∈e.source :=
      hsub (scale_mem_radialCore S g e.source (e.invFun x) hn t ht)
    have hInv : ContMDiffAt IE IE ∞ e.invFun x :=
      e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hx.1)
    have hInvF : ContMDiffAt ((IE).prod IR) IE ∞
        (fun z : M×ℝ=>e.invFun z.1) (x,t) :=
      hInv.comp (x,t) contMDiffAt_fst
    have hSc : ContMDiffAt ((IE).prod IR) IE ∞
        (fun z : M×ℝ=>scale S g z.2 (e.invFun z.1)) (x,t) :=
      (scale_smooth S g (t,e.invFun x)).comp (x,t)
        (contMDiffAt_snd.prodMk hInvF)
    exact ((e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hscale)).comp
      (x,t) hSc).contMDiffWithinAt
  refine ⟨U,hU,?_,r,H,hr,hH,?_,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact hiU q
  · intro x hx
    constructor
    · change e (scale S g 0 (e.invFun x))=S.inclusion ((e.invFun x).1.1)
      rw [scale_zero]
      exact (he _).2
    · change e (scale S g 1 (e.invFun x))=x
      rw [scale_one]
      exact e.toPartialEquiv.right_inv hx.1
  · intro x hx t ht
    have hn : scale S g t (e.invFun x)∈O :=
      scale_mem_radialCore S g e.source (e.invFun x) hx.2 t ht
    refine ⟨e.toPartialEquiv.map_source (hsub hn),?_⟩
    change e.invFun (e (scale S g t (e.invFun x)))∈O
    have hleft : e.invFun (e (scale S g t (e.invFun x)))=scale S g t (e.invFun x) :=
      e.toPartialEquiv.left_inv (hsub hn)
    exact hleft.symm ▸ hn
  · intro q t _
    change e (scale S g t (e.invFun (S.inclusion q)))=S.inclusion q
    rw [hinv,scale_normalPoint,smul_zero]
    exact (he q).2

/-- Actual tubular-neighborhood deformation retraction for every
properly embedded nonempty source. No tube, contraction, radial
invariance, metric or flow is supplied. Nonempty here is solely the
historical total retraction M→N convention, not a geometry limitation. -/
theorem exists_original_tubular_retraction [SigmaCompactSpace M] [Nonempty N]
    (S : ClosedSubmanifold F N E M) : ∃ U : Set M,SmoothlyRetractsTo S U := by
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IE
  let g := Ch13SmoothMetricExhaustion.smoothMetricOfExhaustion (E := E) (CompactExhaustion.choice M)
  letI := nativeAtlas S g
  obtain ⟨e,he⟩ := Ch09NoncompactNormalTube.exists_noncompact_normal_tube S g
  exact retracts_from_actual_normal_tube S g e he

#print axioms retracts_from_actual_normal_tube
#print axioms exists_original_tubular_retraction
end CannasHarness.Smooth.Ch09ActualTubularContraction
