import CannasHarness.Chapter09EmbeddedTubularBook
import Mathlib.Topology.Order.DenselyOrdered
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasEmbeddedTubularIndependentGate
open CannasHarness.Smooth
open Ch09AmbientNormalTopology
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IZ" => ModelWithCorners.prod IF (ModelWithCorners.tangent IE)

theorem raw_original_embedded_no_proper_compact_or_nonempty (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) :
    ∃ (b : N→PositiveInnerProduct E)
      (a : ChartedSpace E (NormalBundle (E := E) (F := F) i b)),
      letI := a
      ∃ _ : IsManifold IE ∞ (NormalBundle (E := E) (F := F) i b),
        ContMDiff IE IZ ∞ (Subtype.val : NormalBundle (E := E) (F := F) i b→N×TangentBundle IE M) ∧
        (∀ n : NormalBundle (E := E) (F := F) i b,Function.Injective
          (mfderiv IE IZ (Subtype.val : NormalBundle (E := E) (F := F) i b→N×TangentBundle IE M) n)) ∧
        (∀ p : N,Nonempty
          ((E ⧸ (show F→L[ℝ]E from mfderiv IF IE i p).toLinearMap.range) ≃ₗ[ℝ]
            normalFiber (E := E) (F := F) i b p)) ∧
        ∃ (U : TopologicalSpace.Opens (NormalBundle (E := E) (F := F) i b))
          (V : TopologicalSpace.Opens M)
          (hz : ∀ p : N,normalPoint (E := E) (F := F) (i := i) (b := b) p 0∈U)
          (_ : ∀ p : N,i p∈V) (ψ : U≃ₘ⟮IE,IE⟯V),
          ∀ p : N,(ψ ⟨normalPoint (E := E) (F := F) p 0,hz p⟩ : M)=i p :=
  Ch09EmbeddedTubularBook.original_embedded_tubular i hi

theorem raw_actual_both_native_inverse_directions (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) :
    ∃ (b : N→PositiveInnerProduct E)
      (a : ChartedSpace E (NormalBundle (E := E) (F := F) i b)),
      letI := a
      ∃ _ : IsManifold IE ∞ (NormalBundle (E := E) (F := F) i b),
        ContMDiff IE IZ ∞ (Subtype.val : NormalBundle (E := E) (F := F) i b→N×TangentBundle IE M) ∧
        (∀ n : NormalBundle (E := E) (F := F) i b,Function.Injective
          (mfderiv IE IZ (Subtype.val : NormalBundle (E := E) (F := F) i b→N×TangentBundle IE M) n)) ∧
        (∀ p : N,Nonempty
          ((E ⧸ (show F→L[ℝ]E from mfderiv IF IE i p).toLinearMap.range) ≃ₗ[ℝ]
            normalFiber (E := E) (F := F) i b p)) ∧
        ∃ (U : TopologicalSpace.Opens (NormalBundle (E := E) (F := F) i b))
          (V : TopologicalSpace.Opens M)
          (hz : ∀ p : N,normalPoint (E := E) (F := F) (i := i) (b := b) p 0∈U)
          (_ : ∀ p : N,i p∈V) (ψ : U≃ₘ⟮IE,IE⟯V),
          (∀ p : N,(ψ ⟨normalPoint (E := E) (F := F) p 0,hz p⟩ : M)=i p) ∧
            (∀ x : U,ψ.symm (ψ x)=x) ∧ (∀ y : V,ψ (ψ.symm y)=y) ∧
            ContMDiff IE IE ∞ ψ ∧ ContMDiff IE IE ∞ ψ.symm := by
  obtain ⟨b,a,hr⟩ := raw_original_embedded_no_proper_compact_or_nonempty i hi
  letI := a
  rcases hr with ⟨hMan,hSm,hInj,hQ,U,V,hz,hiV,ψ,hψ⟩
  exact ⟨b,a,hMan,hSm,hInj,hQ,U,V,hz,hiV,ψ,hψ,ψ.left_inv,ψ.right_inv,ψ.contMDiff,ψ.symm.contMDiff⟩


omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
theorem raw_constructed_proper_open_model (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) :
    ∃ (W : TopologicalSpace.Opens M) (S : ClosedSubmanifold F N E W),
      ((Subtype.val : W→M) ∘ S.inclusion=i) ∧
      IsProperMap S.inclusion ∧
      ∀ p : N,(mfderiv IF IE S.inclusion p : F→L[ℝ]E)=mfderiv IF IE i p := by
  let W := Ch09NonproperProperReduction.ambientOpen i hi
  let S := Ch09NonproperProperReduction.properModel i hi
  refine ⟨W,S,Ch09NonproperProperReduction.properModel_original i hi,?_,
    Ch09NonproperProperReduction.lift_derivative_original i hi⟩
  letI : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional IF
  exact Ch09EmbeddedLocallyClosed.lift_isProper i hi.2

omit [SigmaCompactSpace M] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem raw_actual_locallyClosed_range (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) :
    IsLocallyClosed (range i) :=
  Ch09EmbeddedLocallyClosed.native_embedding_locallyClosed i hi

omit [SigmaCompactSpace M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem raw_original_normal_topology (W : TopologicalSpace.Opens M)
    (S : ClosedSubmanifold F N E W) (g : SmoothRiemannianMetric E W) :
    ∃ h : OrthogonalNormalBundle S g≃ₜNormalBundle (E := E) (F := F)
      (ambientInclusion W S) (metricAlong W S g),
      (∀ n,h.symm (h n)=n) ∧ (∀ n,h (h.symm n)=n) ∧
      ∀ n : OrthogonalNormalBundle S g,
        (h n).val.1=n.val.1 ∧ (h n).val.2.proj=(n.val.2.proj:M) ∧
        (show E from (h n).val.2.snd)=n.val.2.snd := by
  let h := normalHomeomorph W S g
  exact ⟨h,h.left_inv,h.right_inv,fun _=>⟨rfl,rfl,rfl⟩⟩

omit [SigmaCompactSpace M] [FiniteDimensional ℝ F] [T2Space M] in
theorem raw_actual_original_quotient (W : TopologicalSpace.Opens M)
    (S : ClosedSubmanifold F N E W) (g : SmoothRiemannianMetric E W) (p : N) :
    Nonempty ((E ⧸ (show F→L[ℝ]E from mfderiv IF IE (ambientInclusion W S) p).toLinearMap.range)
      ≃ₗ[ℝ] normalFiber (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g) p) :=
  ⟨quotientNormal W S g p⟩

omit [SigmaCompactSpace M] in
theorem raw_actual_ambient_normal_immersion (W : TopologicalSpace.Opens M)
    (S : ClosedSubmanifold F N E W) (g : SmoothRiemannianMetric E W) :
    ∃ a : ChartedSpace E (NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g)),
      letI := a
      IsManifold IE ∞ (NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g)) ∧
      ContMDiff IE IZ ∞ (Subtype.val : NormalBundle (E := E) (F := F)
        (ambientInclusion W S) (metricAlong W S g)→N×TangentBundle IE M) ∧
      (∀ n : NormalBundle (E := E) (F := F) (ambientInclusion W S) (metricAlong W S g),
        Function.Injective (mfderiv IE IZ Subtype.val n)) ∧
      ContMDiff IE IF ∞ (fun n : NormalBundle (E := E) (F := F)
        (ambientInclusion W S) (metricAlong W S g)=>n.val.1) := by
  refine ⟨Ch09AmbientNormalNative.nativeAtlas W S g,?_⟩
  letI := Ch09AmbientNormalNative.nativeAtlas W S g
  exact ⟨Ch09AmbientNormalNative.native_manifold W S g,
    Ch09AmbientNormalNative.native_inclusion_smooth W S g,
    Ch09AmbientNormalNative.native_inclusion_derivative_injective W S g,
    Ch09AmbientNormalNative.native_projection_smooth W S g⟩

omit [SigmaCompactSpace M] [FiniteDimensional ℝ E] [T2Space M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem raw_actual_tangent_open_diffeomorphism (W : TopologicalSpace.Opens M) :
    ∃ e : TangentBundle IE W≃ₘ⟮(IE).tangent,(IE).tangent⟯
      Ch09OpenTangentTransport.tangentOpen (E := E) W,
      ContMDiff (IE).tangent (IE).tangent ∞ e ∧
      ContMDiff (IE).tangent (IE).tangent ∞ e.symm ∧
      (∀ u,e.symm (e u)=u) ∧ (∀ u,e (e.symm u)=u) ∧
      ∀ (p : W) (v : E),(e (⟨p,v⟩ : TangentBundle IE W)).val=(⟨(p:M),v⟩ : TangentBundle IE M) := by
  let e := Ch09OpenTangentTransport.tangentDiffeomorph (E := E) W
  exact ⟨e,e.contMDiff,e.symm.contMDiff,e.left_inv,e.right_inv,
    Ch09OpenTangentTransport.tangentMap_subtype_fiber W⟩

def interval : TopologicalSpace.Opens ℝ := ⟨Ioo (0:ℝ) 1,isOpen_Ioo⟩

theorem raw_interval_actual_embedding :
    IsSmoothEmbedding (E := ℝ) (F := ℝ) (Subtype.val : interval→ℝ) := by
  refine ⟨⟨contMDiff_subtype_val,?_⟩,Topology.IsEmbedding.subtypeVal⟩
  intro p
  change Function.Injective (show ℝ→L[ℝ]ℝ from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : interval→ℝ) p)
  rw [Ch09OpenAmbientDerivative.subtype_mfderiv (E := ℝ)]
  exact Function.injective_id

theorem raw_interval_is_genuinely_nonproper :
    ¬IsProperMap (Subtype.val : interval→ℝ) := by
  intro hp
  have hc := hp.isClosedMap.isClosed_range
  have hr : range (Subtype.val : interval→ℝ)=Ioo (0:ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [hr] at hc
  have hz : (0:ℝ)∈closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]
    exact ⟨le_rfl,by norm_num⟩
  have hbad := hc.closure_subset hz
  exact (lt_irrefl (0:ℝ)) hbad.1

theorem raw_nonproper_interval_actual_tube :
    ∃ (b : interval→PositiveInnerProduct ℝ)
      (a : ChartedSpace ℝ (NormalBundle (E := ℝ) (F := ℝ) (Subtype.val : interval→ℝ) b)),
      letI := a
      ∃ (U : TopologicalSpace.Opens (NormalBundle (E := ℝ) (F := ℝ) (Subtype.val : interval→ℝ) b))
        (V : TopologicalSpace.Opens ℝ)
        (hz : ∀ p : interval,normalPoint (E := ℝ) (F := ℝ) (i := Subtype.val) (b := b) p 0∈U)
        (_ : ∀ p : interval,(p:ℝ)∈V) (ψ : U≃ₘ⟮𝓘(ℝ,ℝ),𝓘(ℝ,ℝ)⟯V),
        ∀ p : interval,(ψ ⟨normalPoint (E := ℝ) (F := ℝ) p 0,hz p⟩ : ℝ)=p := by
  obtain ⟨b,a,hr⟩ := Ch09EmbeddedTubularBook.original_embedded_tubular
    (Subtype.val : interval→ℝ) raw_interval_actual_embedding
  letI := a
  rcases hr with ⟨_,_,_,_,U,V,hz,hi,ψ,hψ⟩
  exact ⟨b,a,U,V,hz,hi,ψ,hψ⟩

theorem raw_empty_actual_open_subset_diffeomorphism [IsEmpty N]
    (i : N→M) (hi : IsSmoothEmbedding (E := E) (F := F) i) :
    ∃ (b : N→PositiveInnerProduct E) (a : ChartedSpace E (NormalBundle (E := E) (F := F) i b)),
      letI := a
      ∃ ψ : (⊥ : TopologicalSpace.Opens (NormalBundle (E := E) (F := F) i b))
        ≃ₘ⟮IE,IE⟯(⊥ : TopologicalSpace.Opens M),
        ContMDiff IE IE ∞ ψ ∧ ContMDiff IE IE ∞ ψ.symm := by
  obtain ⟨b,a,_⟩ := Ch09EmbeddedTubularBook.original_embedded_tubular i hi
  letI := a
  let ψ := Ch09EmptyTubeRepresentation.empty_open_diffeomorph (E := E) (F := E)
    (N := NormalBundle (E := E) (F := F) i b) (M := M)
  exact ⟨b,a,ψ,ψ.contMDiff,ψ.symm.contMDiff⟩

#print axioms raw_original_embedded_no_proper_compact_or_nonempty
#print axioms raw_actual_both_native_inverse_directions
#print axioms raw_constructed_proper_open_model
#print axioms raw_actual_locallyClosed_range
#print axioms raw_original_normal_topology
#print axioms raw_actual_original_quotient
#print axioms raw_actual_ambient_normal_immersion
#print axioms raw_actual_tangent_open_diffeomorphism
#print axioms raw_interval_actual_embedding
#print axioms raw_interval_is_genuinely_nonproper
#print axioms raw_nonproper_interval_actual_tube
#print axioms raw_empty_actual_open_subset_diffeomorphism
end CannasEmbeddedTubularIndependentGate
