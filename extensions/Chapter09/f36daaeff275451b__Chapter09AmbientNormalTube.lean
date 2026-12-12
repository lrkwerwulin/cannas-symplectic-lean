import CannasHarness.Chapter09AmbientNormalNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09AmbientNormalTube
open Ch09AmbientNormalTopology
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)

def openInclusionPartial (W : TopologicalSpace.Opens M) [Nonempty W] :
    PartialDiffeomorph IE IE W M ∞ := by
  let h := W.openPartialHomeomorphSubtypeCoe (inferInstance : Nonempty W)
  refine {
    toPartialEquiv := h.toPartialEquiv
    open_source := h.open_source
    open_target := h.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ }
  · exact (contMDiff_subtype_val (I := IE) (U := W) (n := ∞)).contMDiffOn
  · intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply (ContMDiffAt.subtypeVal_comp_iff W h.symm y).mp
    have heq : (Subtype.val : W→M) ∘ h.symm=ᶠ[𝓝 y] id := by
      filter_upwards [h.open_target.mem_nhds hy] with z hz
      exact h.right_inv hz
    exact contMDiffAt_id.congr_of_eventuallyEq heq

variable (W : TopologicalSpace.Opens M) [SigmaCompactSpace W]
  (S : ClosedSubmanifold F N E W) (g : SmoothRiemannianMetric E W)
local notation "NX" => NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g)
local instance : ChartedSpace E (OrthogonalNormalBundle S g) := Ch09GeneralNormalAtlas.nativeAtlas S g
local instance : IsManifold IE ∞ (OrthogonalNormalBundle S g) := Ch09GeneralNormalAtlas.native_manifold S g

/-- A genuine ambient-M whole-zero tubular diffeomorphism, constructed
through the actual ambient open and the proved ORIGINAL normal
transport. No ambient properness is required. -/
theorem exists_ambient_normal_tube [Nonempty N] :
    letI := Ch09AmbientNormalNative.nativeAtlas W S g
    ∃ e : PartialDiffeomorph IE IE NX M ∞,
      ∀ p : N,normalPoint (E := E) (F := F) (i := ambientInclusion W S)
        (b := metricAlong W S g) p 0∈e.source ∧
        e (normalPoint (E := E) (F := F) p 0)=ambientInclusion W S p := by
  letI := Ch09AmbientNormalNative.nativeAtlas W S g
  letI := Ch09AmbientNormalNative.native_manifold W S g
  letI : Nonempty W := ⟨S.inclusion (Classical.arbitrary N)⟩
  obtain ⟨f,hf⟩ := Ch09NoncompactNormalTube.exists_noncompact_normal_tube S g
  let d := Ch09AmbientNormalNative.nativeDiffeomorph W S g
  let j := openInclusionPartial (E := E) W
  let e := d.symm.toPartialDiffeomorph.trans (f.trans j)
  have hd0 (p : N) : d.symm
      (normalPoint (E := E) (F := F) (i := ambientInclusion W S) (b := metricAlong W S g) p 0)=
      orthogonalNormalPoint (S := S) (g := g) p 0 := by
    apply Subtype.ext
    rfl
  refine ⟨e,?_⟩
  intro p
  constructor
  · change _∈d.symm.toPartialDiffeomorph.source ∧
      d.symm (normalPoint (E := E) (F := F) p 0)∈(f.trans j).source
    refine ⟨mem_univ _,?_,mem_univ _⟩
    rw [hd0]
    exact (hf p).1
  · change (f (d.symm (normalPoint (E := E) (F := F) p 0)) : M)=_
    rw [hd0,(hf p).2]
    rfl

/-- Actual original ambient-normal/open-target tubular theorem,
including empty N and nonproper original embeddings once the actual
proper model in W has been constructed. -/
theorem intrinsic_ambient_normal_tubular :
    letI := Ch09AmbientNormalNative.nativeAtlas W S g
    ∃ (U : TopologicalSpace.Opens NX) (V : TopologicalSpace.Opens M)
      (hz : ∀ p : N,normalPoint (E := E) (F := F) (i := ambientInclusion W S)
        (b := metricAlong W S g) p 0∈U)
      (_ : ∀ p : N,ambientInclusion W S p∈V) (ψ : U≃ₘ⟮IE,IE⟯V),
      ∀ p : N,(ψ ⟨normalPoint (E := E) (F := F) p 0,hz p⟩ : M)=ambientInclusion W S p := by
  letI := Ch09AmbientNormalNative.nativeAtlas W S g
  letI := Ch09AmbientNormalNative.native_manifold W S g
  rcases isEmpty_or_nonempty N with hN | hN
  · letI := hN
    refine ⟨⊥,⊥,(fun p=>isEmptyElim p),(fun p=>isEmptyElim p),?_,(fun p=>isEmptyElim p)⟩
    exact Ch09EmptyTubeRepresentation.empty_open_diffeomorph (E := E) (F := E) (N := NX) (M := M)
  · letI := hN
    obtain ⟨e,he⟩ := exists_ambient_normal_tube W S g
    let U : TopologicalSpace.Opens NX := ⟨e.source,e.open_source⟩
    let V : TopologicalSpace.Opens M := ⟨e.target,e.open_target⟩
    have hz (p : N) : normalPoint (E := E) (F := F) (i := ambientInclusion W S)
        (b := metricAlong W S g) p 0∈U := (he p).1
    have hi (p : N) : ambientInclusion W S p∈V := by
      have h := e.toOpenPartialHomeomorph.map_source (hz p)
      change e (normalPoint (E := E) (F := F) p 0)∈V at h
      rwa [(he p).2] at h
    exact ⟨U,V,hz,hi,Ch09IntrinsicCompactTube.openSubsetDiffeomorph IE IE e,fun p=>(he p).2⟩

#print axioms openInclusionPartial
#print axioms exists_ambient_normal_tube
#print axioms intrinsic_ambient_normal_tubular
end CannasHarness.Smooth.Ch09AmbientNormalTube
