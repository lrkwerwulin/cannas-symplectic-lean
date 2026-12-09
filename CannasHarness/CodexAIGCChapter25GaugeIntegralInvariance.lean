import CannasHarness.CodexAIGCChapter25WeakNondegeneracy

/-! Cannas §25.4, PDF167:b002, printed p.158.
Actual invariance of the oriented pairing under the gauge action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function
namespace CannasHarness.Smooth.Ch25IntegratedWedge
open Ch25InvariantWedge Ch25ConnectionAffine Ch25BasicDescent

variable {D G E M B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace SurfaceModel B] [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B]

open Ch25Curvature

local notation "X" => SurfaceModel

open Ch17HodgeOverlap Ch17TopFormChartIntegral Ch17CompactTopIntegral Ch17EuclideanStokes MeasureTheory

variable [T2Space B] [CompactSpace B]

local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

open Ch25GaugeAction Ch25BasicDescent

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,X) ∞ B] [T2Space B] [CompactSpace B] in
omit [TopologicalSpace B] [ChartedSpace X B] in
theorem pairedWedge_differencePullback (ψ : SmoothAction D G E M) (π : M → B)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (f : GaugeTransformations ψ π)
    (a b : differenceForms ψ) :
    pairedWedge κ (differencePullback ψ π f a).val (differencePullback ψ π f b).val =
      Form.pullback (E := E) f.val (pairedWedge κ a.val b.val) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  let df : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f.val p
  have hw : (fun i => df (v i)) = ![df (v 0),df (v 1)] := by funext i; fin_cases i <;> rfl
  change pairedWedge κ (differencePullback ψ π f a).val (differencePullback ψ π f b).val p v =
    pairedWedge κ a.val b.val (f.val p) (fun i => df (v i))
  rw [hw]
  conv_lhs => rw [hv]
  change Form.eval₂ (pairedWedge κ (differencePullback ψ π f a).val
    (differencePullback ψ π f b).val) p (v 0) (v 1) =
    Form.eval₂ (pairedWedge κ a.val b.val) (f.val p) (df (v 0)) (df (v 1))
  rw [pairedWedge_eval, pairedWedge_eval]
  rfl

omit [IsManifold 𝓘(ℝ,X) ∞ B] [T2Space B] [CompactSpace B] in
theorem descendedWedge_differencePullback (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := X) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (h : HasPairedWedgeDescent ψ π κ)
    (f : GaugeTransformations ψ π) (a b : differenceForms ψ) :
    descendedWedge h (differencePullback ψ π f a) (differencePullback ψ π f b) =
      descendedWedge h a b := by
  apply Subtype.ext
  apply principalFormPullback_injective hπ 2
  rw [descendedWedge_pullback, pairedWedge_differencePullback, ← descendedWedge_pullback h a b]
  have hπf : π ∘ f.val = π := funext f.property.2
  rw [← ch24_formPullback_comp (f.val.contMDiff.mdifferentiable (by simp))
    (hπ.projection_smooth.mdifferentiable (by simp)), hπf]

theorem variationIntegral_gaugeAction (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := X) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (h : HasPairedWedgeDescent ψ π κ)
    (ho : PositiveAtlas (l2Frame 1) B)
    (f : GaugeTransformations ψ π) (a b : differenceForms ψ) :
    variationIntegral ho h (differencePullback ψ π f⁻¹ a) (differencePullback ψ π f⁻¹ b) =
      variationIntegral ho h a b := by
  unfold variationIntegral
  rw [descendedWedge_differencePullback ψ π hπ κ h f⁻¹ a b]

theorem variationIntegral_gaugeAction_native (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := X) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hAd : IsAdInvariant (G := G) κ)
    (ho : PositiveAtlas (l2Frame 1) B)
    (f : GaugeTransformations ψ π) (a b : differenceForms ψ) :
    let h := hasPairedWedgeDescent_native ψ π hπ κ hAd
    variationIntegral ho h (differencePullback ψ π f⁻¹ a) (differencePullback ψ π f⁻¹ b) =
      variationIntegral ho h a b :=
  variationIntegral_gaugeAction ψ π hπ κ _ ho f a b

#print axioms variationIntegral_gaugeAction_native
#print axioms pairedWedge_differencePullback
#print axioms descendedWedge_differencePullback
#print axioms variationIntegral_gaugeAction
end CannasHarness.Smooth.Ch25IntegratedWedge
