import CannasHarness.CodexAIGCChapter24NativeSliceTangentSplitting
import CannasHarness.CodexAIGCChapter24NativeLocalBasicPullback

/-! The actual disk pullback is nondegenerate at every regular disk
point and invariant under both its finite stabilizer and the actual
smooth overlap lifts. This is local basic descent, not an assumed
global reduced symplectic form. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ} {p : M}
  {P : E →L[ℝ] (orbitLinear ψ p).range}
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

local notation "Iᴅ" => 𝓘(ℝ,D)
local notation "Iₑ" => 𝓘(ℝ,E)

/-- The local reduced pairing candidate is specifically the real
pullback of the ambient symplectic form along the true disk. -/
abbrev NativeSmoothOverlapDisk.restrictedForm
    (S : NativeSmoothOverlapDisk ψ μ p P K) (η : SymplecticForm E M) : Form K K 2 :=
  Form.pullback (E := K) S.param η.form

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem NativeSmoothOverlapDisk.restrictedForm_eval
    (S : NativeSmoothOverlapDisk ψ μ p P K) (η : SymplecticForm E M) (u v w : K) :
    Form.eval₂ (S.restrictedForm η) u v w =
      nativeLevelAmbientBilin η (S.param u) (S.sliceTangent u v) (S.sliceTangent u w) := by
  rw [nativeLevelAmbientBilin_eval]
  exact nativeForm_pullback_eval₂ S.param η.form u v w

section Nondegenerate

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ K]

/-- The genuine local pairing is pointwise nondegenerate at every
regular point of the whole verified transverse disk. -/
theorem NativeSmoothOverlapDisk.restrictedForm_nondegenerate
    (S : NativeSmoothOverlapDisk ψ μ p P K) (hμ : IsMomentMap ψ η μ)
    (hreg₀ : Function.Surjective (momentLinear (E := E) μ p))
    (u : K) (hu : u ∈ S.disk)
    (hreg : Function.Surjective (momentLinear (E := E) μ (S.param u)))
    (v : K) (hv : ∀ w : K, Form.eval₂ (S.restrictedForm η) u v w = 0) :
    v = 0 := by
  let x := S.param u
  let T := S.sliceTangent u v
  have hT : T ∈ momentKernel (E := E) μ x := (S.tangentInMomentKernel hμ u hu v).property
  obtain ⟨_,A,hA⟩ := S.actual_tangent_splitting hμ hreg₀ u hu hreg
  have hRad : ∀ d ∈ momentKernel (E := E) μ x, nativeLevelAmbientBilin η x T d = 0 := by
    intro d hd
    obtain ⟨⟨a,w⟩,ha⟩ := A.surjective ⟨d,hd⟩
    have he : orbitLinear ψ x a + S.sliceTangent u w = d := (hA a w).symm.trans
      (congrArg (fun q : momentKernel (E := E) μ x ↦ q.val) ha)
    have ho : nativeLevelAmbientBilin η x T (orbitLinear ψ x a) = 0 :=
      (nativeLevel_pairing_vertical_zero hμ x ⟨a,rfl⟩ hT).2
    have hs : nativeLevelAmbientBilin η x T (S.sliceTangent u w) = 0 :=
      (S.restrictedForm_eval η u v w).symm.trans (hv w)
    rw [← he,map_add,ho,hs,add_zero]
  obtain ⟨d,hd⟩ := (nativeLevel_restricted_radical hμ x T).mpr ⟨hT,hRad⟩
  exact (S.sliceTangent_eq_orbit_only_zero u hu v d hd.symm).1

end Nondegenerate

/-- The genuine local two-form is invariant under the actual linear
action of each element of the whole finite chart stabilizer. -/
theorem NativeSmoothOverlapDisk.restrictedForm_stabilizer_invariant
    (S : NativeSmoothOverlapDisk ψ μ p P K) (hμ : IsMomentMap ψ η μ)
    (hα : ψ.IsSymplectic η) (h : ψ.stabilizer p) (u : K) (hu : u ∈ S.disk) :
    Form.pullback (E := K) (S.linear h) (S.restrictedForm η) u = S.restrictedForm η u := by
  let g : K → K := S.linear h
  have hb : EqOn (S.param ∘ g) (fun v ↦ ψ.action h.val (S.param v)) S.disk :=
    fun v hv ↦ S.inverse_equivariant h v hv
  have hn : g u ∈ S.disk := S.invariant h hu
  have hf := ((S.smooth_param (g u) hn).contMDiffAt
    (S.disk_open.mem_nhds hn)).mdifferentiableAt (by simp)
  have he : Form.pullback (E := K) (S.param ∘ g) η.form u =
      Form.pullback (E := K) g (S.restrictedForm η) u :=
    nativeForm_pullback_comp_at g S.param η.form u (S.linear h).differentiableAt.mdifferentiableAt hf
  rw [← he]
  exact nativeLevel_basic_pullback_of_eqOn_move hμ hα (μ p) S.disk S.disk_open
    S.param (S.param ∘ g) (fun _ ↦ h.val) S.smooth_param contMDiff_const.contMDiffOn
    (fun v hv ↦ (S.level_and_zero v hv).1) hb hu

variable {p₁ p₂ : M}
  {P₁ : E →L[ℝ] (orbitLinear ψ p₁).range} {P₂ : E →L[ℝ] (orbitLinear ψ p₂).range}
  {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
  [NormedAddCommGroup K₂] [NormedSpace ℝ K₂]
  {S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁}
  {S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂}
  {g : G} {u₀ : K₁} {v₀ : K₂}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The group mover actually used by the native overlap is smooth
on its verified open domain. -/
theorem NativeOverlapLiftPatch.smooth_move
    (Q : NativeOverlapLiftPatch S₁ S₂ g u₀ v₀) :
    ContMDiffOn 𝓘(ℝ,K₁) Iᴅ ∞ (nativeOverlapMove S₁ S₂ g) Q.domain := by
  have hInput : ContMDiffOn 𝓘(ℝ,K₁) Iₑ ∞ (nativeOverlapInput S₁ g) Q.domain :=
    (fixedElement_contMDiff ψ g).comp_contMDiffOn (S₁.smooth_param.mono Q.in_source)
  exact (S₂.gauge.smooth_move.comp hInput Q.in_gauge).mul contMDiff_const.contMDiffOn

/-- Actual basic descent across the very same native smooth lifts
whose quotient transitions were verified. The equation uses genuine
differential-form pullback, not simply equality of orbit classes. -/
theorem NativeOverlapLiftPatch.restrictedForm_pullback
    (Q : NativeOverlapLiftPatch S₁ S₂ g u₀ v₀) (hμ : IsMomentMap ψ η μ) (hα : ψ.IsSymplectic η)
    (u : K₁) (hu : u ∈ Q.domain) :
    Form.pullback (E := K₁) (nativeOverlapLift S₁ S₂ g) (S₂.restrictedForm η) u =
      S₁.restrictedForm η u := by
  let f := nativeOverlapLift S₁ S₂ g
  have hT : f u ∈ S₂.disk := Q.lands_in hu
  have hs := ((S₂.smooth_param (f u) hT).contMDiffAt
    (S₂.disk_open.mem_nhds hT)).mdifferentiableAt (by simp)
  have ht := ((Q.smooth_lift u hu).contMDiffAt (Q.open_domain.mem_nhds hu)).mdifferentiableAt (by simp)
  have he : Form.pullback (E := K₁) (S₂.param ∘ f) η.form u =
      Form.pullback (E := K₁) f (S₂.restrictedForm η) u :=
    nativeForm_pullback_comp_at f S₂.param η.form u ht hs
  rw [← he]
  exact nativeLevel_basic_pullback_of_eqOn_move hμ hα (μ p₁) Q.domain Q.open_domain
    S₁.param (S₂.param ∘ f) (nativeOverlapMove S₁ S₂ g) (S₁.smooth_param.mono Q.in_source)
    Q.smooth_move (fun v hv ↦ (S₁.level_and_zero v (Q.in_source hv)).1) Q.lifted hu

end CannasHarness.Smooth.Ch24FiniteSlice
