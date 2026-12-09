import CannasHarness.CodexAIGCChapter25GaugePairingLeibniz
import CannasHarness.CodexAIGCChapter25IntegratedCurvatureVariation
import CannasHarness.CodexAIGCChapter25PairedWedgeDescent
import CannasHarness.CodexAIGCUnnumbered25Bilinearity

/-! §25.4, physical PDF167:b002–004: actual compact Stokes comparison
between the variation of the curvature functional and the native affine pairing. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25InvariantWedge Ch25BasicDescent Ch25IntegratedWedge
  Ch17EuclideanStokes Ch17HodgeOverlap Ch17TopFormLinearity Ch17CompactTopIntegral

variable {D G E M B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace SurfaceModel B] [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
theorem curvatureVariationField_eval_horizontal
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (a : differenceForms ψ)
    (p : M) (u v : E) :
    let H := horizontalProjection ψ A.1 p
    curvatureVariationField ψ A a p ![u,v] = exteriorDerivative a.1 p ![H u,H v] := by
  rw [curvatureVariationField_eval]
  exact (hasDerivAt_curvatureVariationEval ψ A a p ![u,v]).unique
    (curvature_affineLine_hasDerivAt_horizontal ψ A a p u v)

theorem gaugeParameterScalarDerivative_eq_baseForms
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : M → D) (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hAd : ∀ g p, ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p))
    (β : Form SurfaceModel B 1) (hs : β.IsSmooth)
    (hβ : Form.pullback (E := E) π β = gaugeParameterScalarForm κ ξ a.1) :
    let hn : HasPairedWedgeDescent ψ π κ := hasPairedWedgeDescent_native ψ π hπ κ hκ
    let δ := gaugeParameterCovariantDifferenceForm ψ A ξ hξ hAd
    Form.exteriorDerivative β =
      (descendedWedge hn δ a).1 +
        (pairedCurvatureVariationBaseForm ψ π hπ A a κ hκ ξ hξ hAd).1 := by
  let hn : HasPairedWedgeDescent ψ π κ := hasPairedWedgeDescent_native ψ π hπ κ hκ
  let δ := gaugeParameterCovariantDifferenceForm ψ A ξ hξ hAd
  let W := (descendedWedge hn δ a).1
  let K := (pairedCurvatureVariationBaseForm ψ π hπ A a κ hκ ξ hξ hAd).1
  change Form.exteriorDerivative β = W + K
  apply principalFormPullback_injective hπ 2
  have hpβ := gaugeParameterScalarForm_descent_exteriorDerivative_pullback ψ π hπ κ ξ a β hs hβ
  have hW := descendedWedge_pullback hn δ a
  have hK : Form.pullback (E := E) π K =
      pairedLieTwoForm κ ξ (curvatureVariationField ψ A a) :=
    (pairedCurvatureVariation_descends_native ψ π hπ A a κ hκ ξ hξ hAd).exists.choose_spec.2
  funext p
  ext w
  let u : E := w 0
  let v : E := w 1
  have hw : (![u,v] : Fin 2 → E) = w := by funext i; fin_cases i <;> rfl
  rw [← hw]
  let H := horizontalProjection ψ A.1 p
  let dp : E →L[ℝ] SurfaceModel := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,SurfaceModel) π p
  have hh (z : E) : dp (H z) = dp z := by
    rw [horizontalProjection_apply, map_sub]
    let y : E := ψ.fundamental (A.1 p z) p
    let S : Set E := ((verticalSpace (E := E) (F := SurfaceModel) π p) :
      Set (TangentSpace 𝓘(ℝ,E) p))
    let R : D → E := fun X => ψ.fundamental X p
    have he : Set.range R = S := fundamental_image_eq_vertical ψ π hπ p
    have hr : y ∈ Set.range R := ⟨A.1 p z,rfl⟩
    have hv : y ∈ S := he ▸ hr
    have hz : dp y = 0 := hv
    change dp z - dp y = dp z
    rw [hz, sub_zero]
  have hrep : (Form.pullback (E := E) π (Form.exteriorDerivative β)) p ![u,v] =
      (Form.pullback (E := E) π (Form.exteriorDerivative β)) p ![H u,H v] := by
    change Form.exteriorDerivative β (π p) (fun i : Fin 2 => dp (![u,v] i)) =
      Form.exteriorDerivative β (π p) (fun i : Fin 2 => dp (![H u,H v] i))
    congr 1
    funext i
    fin_cases i
    · exact (hh u).symm
    · exact (hh v).symm
  refine hrep.trans ?_
  rw [hpβ]
  have hadd : Form.pullback (E := E) π (W + K) =
      Form.pullback (E := E) π W + Form.pullback (E := E) π K := rfl
  rw [hadd,hW,hK]
  have hL := gaugeParameterScalarForm_horizontal_Leibniz ψ A κ ξ hξ hAd a p u v
  change _ = (κ (δ.1 p u) (a.1 p v) - κ (δ.1 p v) (a.1 p u)) +
    κ (ξ p) (exteriorDerivative a.1 p ![H u,H v]) at hL
  change _ = Form.eval₂ (pairedWedge κ δ.1 a.1) p u v +
    κ (ξ p) (curvatureVariationField ψ A a p ![u,v])
  rw [pairedWedge_eval, curvatureVariationField_eval_horizontal]
  exact hL

variable [T2Space B] [CompactSpace B]

theorem pairedCurvatureIntegral_hasDerivAt_AtiyahBott
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : M → D) (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hAd : ∀ g p, ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p)) :
    let I := compactTopIntegralLinear (M := B) (volume : Measure SurfaceModel) (l2Frame 1)
    let hn := hasPairedWedgeDescent_native ψ π hπ κ hκ
    let δ := gaugeParameterCovariantDifferenceForm ψ A ξ hξ hAd
    HasDerivAt
      (fun t : ℝ => I (pairedCurvatureBaseForm ψ π hπ (curvatureConnectionLine ψ A a t) κ hκ ξ hξ hAd))
      (-(variationIntegral ho hn δ a)) 0 := by
  let I := compactTopIntegralLinear (M := B) (volume : Measure SurfaceModel) (l2Frame 1)
  let hn := hasPairedWedgeDescent_native ψ π hπ κ hκ
  let δ := gaugeParameterCovariantDifferenceForm ψ A ξ hξ hAd
  let W := descendedWedge hn δ a
  let K := pairedCurvatureVariationBaseForm ψ π hπ A a κ hκ ξ hξ hAd
  obtain ⟨β,⟨hs,hβ⟩,_⟩ := gaugeParameterScalarForm_existsUnique_smoothDescent ψ π hπ κ hκ ξ hξ hAd a
  let dβ : SmoothForms (E := SurfaceModel) (M := B) 2 :=
    ⟨Form.exteriorDerivative β, realExteriorDerivative_isSmooth β hs⟩
  have he : dβ = W + K :=
    Subtype.ext (gaugeParameterScalarDerivative_eq_baseForms ψ π hπ A a κ hκ ξ hξ hAd β hs hβ)
  have hz : I dβ = 0 :=
    Ch17L2GlobalStokes.compactTopIntegral_exteriorDerivative_eq_zero ho β hs
  rw [he,map_add] at hz
  have hK : I K = -(I W) := by linarith
  have hD := pairedCurvatureIntegral_hasDerivAt_zero (volume : Measure SurfaceModel) (l2Frame 1)
    ψ π hπ A a κ hκ ξ hξ hAd
  change HasDerivAt _ (I K) 0 at hD
  rw [hK] at hD
  exact hD

#print axioms curvatureVariationField_eval_horizontal
#print axioms gaugeParameterScalarDerivative_eq_baseForms
#print axioms pairedCurvatureIntegral_hasDerivAt_AtiyahBott

/-- The same verified derivative paired with the signed affine
infinitesimal direction from the inverse gauge action. -/
theorem pairedCurvatureIntegral_hasDerivAt_signedGaugeDirection
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : M → D) (hξ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ)
    (hAd : ∀ g p, ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p)) :
    let I := compactTopIntegralLinear (M := B) (volume : Measure SurfaceModel) (l2Frame 1)
    let hn := hasPairedWedgeDescent_native ψ π hπ κ hκ
    let δ := gaugeParameterCovariantDifferenceForm ψ A ξ hξ hAd
    HasDerivAt
      (fun t : ℝ => I (pairedCurvatureBaseForm ψ π hπ (curvatureConnectionLine ψ A a t) κ hκ ξ hξ hAd))
      (variationIntegral ho hn (-δ) a) 0 := by
  intro I hn δ
  rw [← variationIntegralLeft_apply ho hn, map_neg, variationIntegralLeft_apply ho hn]
  exact pairedCurvatureIntegral_hasDerivAt_AtiyahBott ho ψ π hπ A a κ hκ ξ hξ hAd

#print axioms pairedCurvatureIntegral_hasDerivAt_signedGaugeDirection
end CannasHarness.Smooth.Ch25Curvature
