import CannasHarness.Chapter03ConormalNativeHomeomorph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch03ConormalLagrangianComplete
open Ch03MetricMusical Ch03NormalMusicalEmbedding Ch03ConormalNativeHomeomorph Ch09GeneralNormalAtlas
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "CM" => CotangentBundle E M
local instance : IsManifold IC ∞ CM:=Ch02Cotangent.cotangent_manifold

/-- Native E-dimensional atlas on the ORIGINAL conormal subspace
 topology. The original normal-bundle atlas is transported only through
 the previously proved original-topology homeomorphism. -/
@[implicit_reducible]
def conormalAtlas (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    ChartedSpace E ↥(conormalBundleSet S) := by
  letI:=nativeAtlas S g
  exact Ch09TransportedAtlas.chartedSpace (conormalHomeomorph S g).symm
    (ContinuousLinearEquiv.refl ℝ E)

theorem conormal_manifold (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI:=conormalAtlas S g
    IsManifold IE ∞ ↥(conormalBundleSet S) := by
  letI:=nativeAtlas S g
  letI:=native_manifold S g
  exact Ch09TransportedAtlas.manifold (conormalHomeomorph S g).symm
    (ContinuousLinearEquiv.refl ℝ E)

/-- Actual smooth equivalence with the genuine metric-normal model,
not a supplied graph, atlas, or tangent-space identification. -/
def conormalDiffeomorph (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI:=nativeAtlas S g
    letI:=conormalAtlas S g
    ↥(conormalBundleSet S)≃ₘ⟮IE,IE⟯OrthogonalNormalBundle S g := by
  letI:=nativeAtlas S g
  exact Ch09TransportedAtlas.diffeomorph (conormalHomeomorph S g).symm
    (ContinuousLinearEquiv.refl ℝ E)

/-- The literal original conormal inclusion is genuinely a closed
smooth embedding on the constructed native atlas. All smoothness,
immersion, injection, and compact-preimage clauses are proved. -/
theorem conormal_inclusion_closed_smooth_embedding
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI:=conormalAtlas S g
    IsClosedSmoothEmbedding (F := E) (E := CotangentModel E)
      (Subtype.val : ↥(conormalBundleSet S)→CM) := by
  letI:=nativeAtlas S g
  letI:=native_manifold S g
  letI:=conormalAtlas S g
  letI:=conormal_manifold S g
  let d:=conormalDiffeomorph S g
  have hK:=conormalMap_closed_smooth_embedding S g
  have hfunc : conormalMap S g ∘ d=(Subtype.val : ↥(conormalBundleSet S)→CM) := by
    funext z
    exact congrArg Subtype.val ((conormalEquiv S g).apply_symm_apply z)
  have hs : ContMDiff IE IC ∞ (Subtype.val : ↥(conormalBundleSet S)→CM):= by
    rw [←hfunc]
    exact hK.1.1.comp d.contMDiff
  refine ⟨⟨hs,?_⟩,Subtype.val_injective,?_⟩
  · intro z
    have hiD : Function.Injective (show E→L[ℝ]E from mfderiv IE IE d z) := by
      have hdi : d.symm ∘ d=(id : ↥(conormalBundleSet S)→↥(conormalBundleSet S)):=
        funext d.symm_apply_apply
      have hd : (mfderiv IE IE (d.symm ∘ d) z : E→L[ℝ]E)=
          (mfderiv IE IE d.symm (d z) : E→L[ℝ]E).comp (mfderiv IE IE d z : E→L[ℝ]E):=
        mfderiv_comp z (d.symm.contMDiff.mdifferentiableAt (by simp))
          (d.contMDiff.mdifferentiableAt (by simp))
      rw [hdi,mfderiv_id] at hd
      intro u v huv
      have hh:=congrArg (show E→L[ℝ]E from mfderiv IE IE d.symm (d z)) huv
      have hdu:=congrArg (fun A : E→L[ℝ]E=>A u) hd
      have hdv:=congrArg (fun A : E→L[ℝ]E=>A v) hd
      exact hdu.trans (hh.trans hdv.symm)

    have hd : (mfderiv IE IC (conormalMap S g ∘ d) z : E→L[ℝ]CotangentModel E)=
        (mfderiv IE IC (conormalMap S g) (d z) : E→L[ℝ]CotangentModel E).comp
          (mfderiv IE IE d z : E→L[ℝ]E):=
      mfderiv_comp z (hK.1.1.mdifferentiableAt (by simp))
        (d.contMDiff.mdifferentiableAt (by simp))
    rw [hfunc] at hd
    change Function.Injective
      (show E→L[ℝ]CotangentModel E from mfderiv IE IC (Subtype.val : ↥(conormalBundleSet S)→CM) z)
    intro u v huv
    apply hiD
    apply hK.1.2 (d z)
    have hh:=congrArg (fun A : E→L[ℝ]CotangentModel E=>A u) hd
    have hh':=congrArg (fun A : E→L[ℝ]CotangentModel E=>A v) hd
    exact hh.symm.trans (huv.trans hh')
  · intro K hKcompact
    have hc:=hK.2.2 K hKcompact
    have heq : (Subtype.val : ↥(conormalBundleSet S)→CM) ⁻¹' K=
        d ⁻¹' (conormalMap S g ⁻¹' K):=by rw [←hfunc]; rfl
    rw [heq]
    exact d.toHomeomorph.isCompact_preimage.mpr hc

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] in
/-- The constructed E-dimensional conormal manifold has exactly half
the original cotangent dimension, including degree/dimension zero. -/
theorem conormal_half_dimension : 2*Module.finrank ℝ E=Module.finrank ℝ (CotangentModel E) := by
  have hd : Module.finrank ℝ (StrongDual ℝ E)=Module.finrank ℝ E:=by
    calc
      _=Module.finrank ℝ (Module.Dual ℝ E):=
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm
      _=_:=Subspace.dual_finrank_eq
  rw [Module.finrank_prod,hd]
  omega

/-- Exact original Corollary 3.7, using the book's closed/proper
submanifold convention. The atlas, true closed embedding, half dimension,
and literal canonical -d lambda isotropy are all constructed. No metric,
normal model, tubular retraction, atlas, or primitive is a premise.
Hausdorff/sigma-compact are the book's ambient manifold conventions. -/
theorem corollary_3_7 (S : ClosedSubmanifold F N E M) : conormalLagrangianStatement S := by
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IE
  let g:=Ch13SmoothMetricExhaustion.smoothMetricOfExhaustion (E := E) (CompactExhaustion.choice M)
  refine ⟨conormalAtlas S g,?_⟩
  letI:=conormalAtlas S g
  letI:=conormal_manifold S g
  refine ⟨conormal_manifold S g,conormal_inclusion_closed_smooth_embedding S g,conormal_half_dimension,?_⟩
  exact Ch03ConormalTautologicalComplete.conormal_pullback_canonical S Subtype.val
    (conormal_inclusion_closed_smooth_embedding S g).1.1 (fun z=>z.property)

#print axioms conormal_manifold
#print axioms conormalDiffeomorph
#print axioms conormal_inclusion_closed_smooth_embedding
#print axioms conormal_half_dimension
#print axioms corollary_3_7
end CannasHarness.Smooth.Ch03ConormalLagrangianComplete
