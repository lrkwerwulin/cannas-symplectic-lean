import CannasHarness.CodexAIGCUnnumbered04CotangentChartOverlap
import CannasHarness.CodexAIGCUnnumbered04MixedHessianLocalDomain
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Local generating symplectomorphisms on the actual cotangent bundles

Cannas da Silva §4.2, printed p. 23, PDF p. 31
(`cannas-lsg-2006:p000031:b015–b018`). Transfer the smooth coordinate
graph through the actual bundle charts and their whole-chart canonical
form identities. The result preserves the actual manifold tensor.
-/

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Smooth

open scoped ContDiff Manifold
open Filter Topology Set

private theorem model_chart_roundtrip_deriv {V X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ,V) ∞ X] (a x : X) (hx : x ∈ (chartAt V a).source) :
    (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V a).symm (chartAt V a x)).comp
      (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (chartAt V a) x) = (ContinuousLinearMap.id ℝ V) := by
  let C := chartAt V a
  have hc : C x ∈ C.target := C.map_source hx
  have h₁ : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ C x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,V)) a) hx
  have h₂ : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ C.symm (C x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,V)) a) hc
  have hh := mfderiv_comp x (h₂.mdifferentiableAt (by simp)) (h₁.mdifferentiableAt (by simp))
  have he : C.symm ∘ C =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (C.open_source.mem_nhds hx) (fun _ ↦ C.left_inv)
  have hE := he.mfderiv_eq (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,V))
  change (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) (C.symm ∘ C) x : V →L[ℝ] V) =
    (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) id x : V →L[ℝ] V) at hE
  exact hh.symm.trans (hE.trans (mfderiv_id (I := 𝓘(ℝ,V))))

variable {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "VE" => CotangentModel E
local notation "VF" => CotangentModel F
local notation "TE" => CotangentBundle E M
local notation "TF" => CotangentBundle F N
local notation "IE" => 𝓘(ℝ, CotangentModel E)
local notation "IF" => 𝓘(ℝ, CotangentModel F)

private theorem cotangent_model_smooth :
    IsManifold IE ∞ TE := by
  rw [modelWithCornersSelf_prod]
  exact Bundle.TotalSpace.isManifold (IB := 𝓘(ℝ,E)) (F := E →L[ℝ] ℝ)
    (E := CotangentFiber E M)

/-- A chart expression for the actual canonical two-form at every point
of the source of a fixed induced cotangent chart. -/
theorem canonicalCotangentForm_eq_chart_pullback (a x : TE)
    (hx : x ∈ (chartAt VE a).source) :
    canonicalCotangentForm x =
      (generatingCoordinateOmega E).compContinuousLinearMap
        (mfderiv IE IE (chartAt VE a) x) := by
  let _ := cotangent_model_smooth (E := E) (M := M)
  let C := chartAt VE a
  have h := canonicalCotangentForm_inCotangentChart a (C.map_source hx)
  change (canonicalCotangentForm (C.symm (C x))).compContinuousLinearMap
    (mfderiv IE IE C.symm (C x)) = generatingCoordinateOmega E at h
  have he := model_chart_roundtrip_deriv a x hx
  have h' := congrArg (fun (η : VE [⋀^Fin 2]→L[ℝ] ℝ) ↦
    η.compContinuousLinearMap (mfderiv IE IE C x)) h
  have hcx : C.symm (C x) = x := C.left_inv hx
  refine Eq.trans ?_ h'
  ext v
  change canonicalCotangentForm x v = canonicalCotangentForm (C.symm (C x))
    (fun i ↦ mfderiv IE IE C.symm (C x) (mfderiv IE IE C x (v i)))
  have hev : (fun i ↦ mfderiv IE IE C.symm (C x) (mfderiv IE IE C x (v i))) = v :=
    funext fun i ↦ congrArg (fun L : VE →L[ℝ] VE ↦ L (v i)) he
  exact (congrArg₂ (fun q : TE ↦ fun w : Fin 2 → VE ↦ canonicalCotangentForm q w)
    hcx hev).symm

/-- Transport a genuinely smooth coordinate symplectomorphism between open
cotangent chart patches to a smooth open partial homeomorphism of the actual
cotangent bundles. Its actual canonical tensor pulls back to the source
canonical tensor at every point of its source. -/
theorem cotangentChart_transport_symplectic
    (a : TE) (b : TF) (U : OpenPartialHomeomorph VE VF)
    (h₁ : U.source ⊆ (chartAt VE a).target)
    (h₂ : U.target ⊆ (chartAt VF b).target)
    (hU : ContDiffOn ℝ ∞ U U.source)
    (hUi : ContDiffOn ℝ ∞ U.symm U.target)
    (hω : ∀ z ∈ U.source,
      (generatingCoordinateOmega F).compContinuousLinearMap (fderiv ℝ U z) =
        generatingCoordinateOmega E) :
    let P := ((chartAt VE a).trans U).trans (chartAt VF b).symm
    ContMDiffOn IE IF ∞ P P.source ∧ ContMDiffOn IF IE ∞ P.symm P.target ∧
    ∀ x ∈ P.source,
      Form.pullback (E := VE) (F := VF) P canonicalCotangentForm x = canonicalCotangentForm x := by
  let _ := cotangent_model_smooth (E := E) (M := M)
  let _ := cotangent_model_smooth (E := F) (M := N)
  let C := chartAt VE a
  let D := chartAt VF b
  let P := (C.trans U).trans D.symm
  change ContMDiffOn IE IF ∞ P P.source ∧ ContMDiffOn IF IE ∞ P.symm P.target ∧ _
  have hC (x : TE) (hx : x ∈ C.source) : ContMDiffAt IE IE ∞ C x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IE) a) hx
  have hCi (z : VE) (hz : z ∈ C.target) : ContMDiffAt IE IE ∞ C.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IE) a) hz
  have hD (y : TF) (hy : y ∈ D.source) : ContMDiffAt IF IF ∞ D y :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IF) b) hy
  have hDi (w : VF) (hw : w ∈ D.target) : ContMDiffAt IF IF ∞ D.symm w :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IF) b) hw
  have hUAt (z : VE) (hz : z ∈ U.source) : ContMDiffAt IE IF ∞ U z :=
    ((hU z hz).contDiffAt (U.open_source.mem_nhds hz)).contMDiffAt
  have hUiAt (w : VF) (hw : w ∈ U.target) : ContMDiffAt IF IE ∞ U.symm w :=
    ((hUi w hw).contDiffAt (U.open_target.mem_nhds hw)).contMDiffAt
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hxC : x ∈ C.source := hx.1.1
    have hxU : C x ∈ U.source := hx.1.2
    exact ((hDi _ (h₂ (U.map_source hxU))).comp x
      ((hUAt _ hxU).comp x (hC x hxC))).contMDiffWithinAt
  · intro y hy
    have hyD : y ∈ D.source := hy.1
    have hyU : D y ∈ U.target := hy.2.1
    exact ((hCi _ (h₁ (U.map_target hyU))).comp y
      ((hUiAt _ hyU).comp y (hD y hyD))).contMDiffWithinAt
  · intro x hx
    have hxC : x ∈ C.source := hx.1.1
    have hxU : C x ∈ U.source := hx.1.2
    have hxD : U (C x) ∈ D.target := h₂ (U.map_source hxU)
    have hyD : P x ∈ D.source := D.map_target hxD
    have hmul₁ := mfderiv_comp x ((hUAt _ hxU).mdifferentiableAt (by simp))
      ((hC x hxC).mdifferentiableAt (by simp))
    have hmul₂ := mfderiv_comp x ((hDi _ hxD).mdifferentiableAt (by simp))
      (((hUAt _ hxU).comp x (hC x hxC)).mdifferentiableAt (by simp))
    have hfd : (mfderiv IE IF U (C x) : VE →L[ℝ] VF) = fderiv ℝ U (C x) := by
      rw [mfderiv_eq_fderiv] <;> rfl
    have htrans : (mfderiv IE IF P x : VE →L[ℝ] VF) =
        (mfderiv IF IF D.symm (U (C x))).comp
          ((fderiv ℝ U (C x)).comp (mfderiv IE IE C x)) := by
      exact hmul₂.trans (congrArg (fun L : VE →L[ℝ] VF ↦
        (mfderiv IF IF D.symm (U (C x))).comp L)
          (hmul₁.trans (congrArg (fun L : VE →L[ℝ] VF ↦ L.comp (mfderiv IE IE C x)) hfd)))
    have htarget := canonicalCotangentForm_inCotangentChart b hxD
    change (canonicalCotangentForm (P x)).compContinuousLinearMap
      (mfderiv IF IF D.symm (U (C x))) = generatingCoordinateOmega F at htarget
    change (canonicalCotangentForm (P x)).compContinuousLinearMap (mfderiv IE IF P x) =
      canonicalCotangentForm x
    have hs := canonicalCotangentForm_eq_chart_pullback a x hxC
    calc
      _ = ((canonicalCotangentForm (P x)).compContinuousLinearMap
          (mfderiv IF IF D.symm (U (C x)))).compContinuousLinearMap
            ((fderiv ℝ U (C x)).comp (mfderiv IE IE C x)) := by
              ext v
              exact congrArg (fun L : VE →L[ℝ] VF ↦ canonicalCotangentForm (P x)
                (fun i ↦ L (v i))) htrans
      _ = _ := by
        rw [htarget, hs]
        exact (show _ = ((generatingCoordinateOmega F).compContinuousLinearMap
            (fderiv ℝ U (C x))).compContinuousLinearMap (mfderiv IE IE C x) from rfl).trans
          (congrArg (fun (η : VE [⋀^Fin 2]→L[ℝ] ℝ) ↦
            η.compContinuousLinearMap (mfderiv IE IE C x)) (hω _ hxU))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The sufficient generating-function criterion on actual cotangent
bundles in arbitrary fixed induced charts. Chart membership of the
two marked covectors is the only extra domain condition. -/
theorem generatingCotangentLocalSymplectomorphism_of_smoothOn
    (a : TE) (b : TF) (f : E × F → ℝ) (p : E × F) {Q : Set (E × F)}
    (hQo : IsOpen Q) (hp : p ∈ Q) (hf : ContDiffOn ℝ ∞ f Q)
    (e : F ≃L[ℝ] (E →L[ℝ] ℝ))
    (he : (e : F →L[ℝ] (E →L[ℝ] ℝ)) = generatingMixedHessian f p)
    (hpC : generatingLeftProjection f p ∈ (chartAt VE a).target)
    (hpD : generatingRightProjection f p ∈ (chartAt VF b).target) :
    ∃ P : OpenPartialHomeomorph TE TF,
      (chartAt VE a).symm (generatingLeftProjection f p) ∈ P.source ∧
      P ((chartAt VE a).symm (generatingLeftProjection f p)) =
        (chartAt VF b).symm (generatingRightProjection f p) ∧
      ContMDiffOn IE IF ∞ P P.source ∧ ContMDiffOn IF IE ∞ P.symm P.target ∧
      (∀ x ∈ P.source,
        Form.pullback (E := VE) (F := VF) P canonicalCotangentForm x = canonicalCotangentForm x) ∧
      ∃ A : Set (E × F), IsOpen A ∧ p ∈ A ∧ A ⊆ Q ∧
        ∀ x : TE, ∀ y : TF, (x ∈ P.source ∧ y = P x) ↔
          x ∈ (chartAt VE a).source ∧ y ∈ (chartAt VF b).source ∧
          ∃ z ∈ A, (chartAt VE a x, chartAt VF b y) =
            (generatingLeftProjection f z, generatingRightProjection f z) := by
  obtain ⟨U, W, hWo, _, hpW, _, hWs, hU, hUi, hω, A, hAo, hpA, hAQ, hgraph⟩ :=
    generatingSignedCoordinateEquivalence_of_smoothOn f p hQo hp hf e he
  let C := chartAt VE a
  let D := chartAt VF b
  let S := (W ∩ C.target) ∩ U ⁻¹' D.target
  have hSo : IsOpen S := by
    simpa only [S, Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using
      (hU.continuousOn.isOpen_inter_preimage hWo D.open_target).inter C.open_target
  have hSU : S ⊆ U.source := fun _ h ↦ hWs h.1.1
  let V := U.restrOpen S hSo
  have hVS : V.source = S := Set.inter_eq_right.mpr hSU
  have hVT : V.target = U '' S := by
    rw [← V.image_source_eq_target, hVS]
    rfl
  have hVC : V.source ⊆ C.target := by rw [hVS]; exact fun _ h ↦ h.1.2
  have hVD : V.target ⊆ D.target := by
    rw [hVT]
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  have hVs : ContDiffOn ℝ ∞ V V.source := by
    rw [hVS]
    exact hU.mono (fun _ h ↦ h.1.1)
  have hVi : ContDiffOn ℝ ∞ V.symm V.target := by
    rw [hVT]
    exact hUi.mono (Set.image_mono fun _ h ↦ h.1.1)
  have hVω (z : VE) (hz : z ∈ V.source) :
      (generatingCoordinateOmega F).compContinuousLinearMap (fderiv ℝ V z) =
        generatingCoordinateOmega E := by
    rw [hVS] at hz
    exact hω z hz.1.1
  let P := (C.trans V).trans D.symm
  have hpPair := (Set.ext_iff.mp hgraph
    (generatingLeftProjection f p, generatingRightProjection f p)).mpr ⟨p, hpA, rfl⟩
  have hUp : U (generatingLeftProjection f p) = generatingRightProjection f p := hpPair.2.symm
  have hpS : generatingLeftProjection f p ∈ S :=
    ⟨⟨hpW, hpC⟩, show U (generatingLeftProjection f p) ∈ D.target from hUp ▸ hpD⟩
  have hc := C.right_inv hpC
  have hpx : C.symm (generatingLeftProjection f p) ∈ P.source := by
    refine ⟨⟨C.map_target hpC, ?_⟩, ?_⟩
    · change C (C.symm (generatingLeftProjection f p)) ∈ V.source
      rw [hc, hVS]
      exact hpS
    · change U (C (C.symm (generatingLeftProjection f p))) ∈ D.target
      rw [hc, hUp]
      exact hpD
  have hpy : P (C.symm (generatingLeftProjection f p)) =
      D.symm (generatingRightProjection f p) := by
    change D.symm (U (C (C.symm (generatingLeftProjection f p)))) = _
    rw [hc, hUp]
  obtain ⟨hfP, hiP, hPω⟩ := cotangentChart_transport_symplectic a b V hVC hVD hVs hVi hVω
  refine ⟨P, hpx, hpy, hfP, hiP, hPω, A, hAo, hpA, hAQ, ?_⟩
  intro x y
  constructor
  · rintro ⟨hx, rfl⟩
    have hz : C x ∈ V.source := hx.1.2
    rw [hVS] at hz
    have hw : U (C x) ∈ D.target := hz.2
    refine ⟨hx.1.1, D.map_target hw, ?_⟩
    change ∃ z ∈ A, (C x, D (D.symm (U (C x)))) = _
    rw [D.right_inv hw]
    exact (Set.ext_iff.mp hgraph (C x, U (C x))).mp ⟨hz.1.1, rfl⟩
  · rintro ⟨hx, hy, z, hz, hxy⟩
    have hq := (Set.ext_iff.mp hgraph (C x, D y)).mpr ⟨z, hz, hxy⟩
    have hw : U (C x) ∈ D.target := by
      have hq' : D y = U (C x) := hq.2
      rw [← hq']
      exact D.map_source hy
    have hzV : C x ∈ V.source := by
      rw [hVS]
      exact ⟨⟨hq.1, C.map_source hx⟩, hw⟩
    refine ⟨⟨⟨hx, hzV⟩, hw⟩, ?_⟩
    change y = D.symm (U (C x))
    have hq' : D y = U (C x) := hq.2
    rw [← hq', D.left_inv hy]

#print axioms generatingCotangentLocalSymplectomorphism_of_smoothOn
#print axioms canonicalCotangentForm_eq_chart_pullback
#print axioms cotangentChart_transport_symplectic
end CannasHarness.Smooth
