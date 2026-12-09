import CannasHarness.CodexAIGCChapter17NativeActualClassicalScalarPoisson
import CannasHarness.CodexAIGCChapter17NativeScalarPoissonEnergy
import CannasHarness.CodexAIGCChapter17NativeScalarHodgeAdjoint

/-! Explicit standard-frame comparison of the recovered historical scalar
operators and the actual active native smooth carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxSynthPendingDepth 8
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Filter MeasureTheory Module
open scoped ContDiff Manifold Topology InnerProductSpace

namespace CannasHarness.Smooth.Ch17NativeHistoricalScalarOperatorBridge
open Ch17FlatTwoGaffney Ch17TopFormLinearity Ch17EuclideanStokes Ch17ScalarHodge
  Ch17NativeScalarPoissonEnergy Ch17NativeDeRhamOneFinite Ch17NativeHarmonicOneFinite
  Ch17ManifoldHodgeLaplacian Ch17HodgeOverlap Ch17CanonicalHodgePairing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold 𝓘(ℝ,K) ∞ M] [T2Space M] [CompactSpace M]

local notation "Z" => SmoothForms (E := K) (M := M) 0
local notation "O" => SmoothForms (E := K) (M := M) 1
private abbrev δ (G : NativeScalarEnergyData M) : O →ₗ[ℝ] Z :=
  degreeOneDelta G.metric G.positiveAtlas G.metricSmooth

/-- The historical scalar coordinate evaluation is the active
empty-tuple readback on the same native zero-form. -/
theorem historicalZeroFormFunction_eq_native (F : Z) :
    zeroFormFunction F.val = nativeZeroFormFunction F.val := by
  funext x
  unfold zeroFormFunction nativeZeroFormFunction
  apply congrArg (F.val x)
  funext i
  exact Fin.elim0 i

/-- The historical smooth scalar differential is literally the current
native differential, with both domain and codomain fully typed. -/
theorem historicalScalarD_eq_native (f : Z) :
    (scalarD f : O) = nativeScalarDifferential f := by
  apply Subtype.ext
  rfl

/-- The recovered historical degree-one codifferential acts on exactly
the same smooth carrier and has exactly the current native value. -/
theorem historicalDegreeOneDelta_eq_native (G : NativeScalarEnergyData M) (A : O) :
    (δ G A : Z) = nativeScalarPoissonSource G A := by
  apply Subtype.ext
  exact degreeOneDelta_val G.metric G.positiveAtlas G.metricSmooth A

/-- The actual scalar Hodge Laplacian is the historical composition δd;
no analytic equation or extra regularity hypothesis is used here. -/
theorem historicalScalarDeltaD_eq_nativeLaplacian (G : NativeScalarEnergyData M) (f : Z) :
    (δ G (scalarD f)).val =
      manifoldHodgeLaplacian (l2Frame 3) G.metric 0 (Nat.zero_le 4) f.val := by
  exact (manifoldLaplacian_zero_eq (l2Frame 3) G.metric (by decide : (1:ℕ)≤4) f.val).symm

/-- The exact classical equation in the historical linear maps has the
same meaning on the active native forms. This is a literal equation
comparison, not a transfer of an assumed elliptic theorem. -/
theorem historicalScalarDeltaD_eq_delta_iff_native (G : NativeScalarEnergyData M)
    (A : O) (f : Z) :
    δ G (scalarD f) = δ G A ↔
      manifoldHodgeLaplacian (l2Frame 3) G.metric 0 (Nat.zero_le 4) f.val =
        (nativeScalarPoissonSource G A).val := by
  constructor
  · intro h
    exact (historicalScalarDeltaD_eq_nativeLaplacian G f).symm.trans
      ((congrArg (fun a : Z => a.val) h).trans
        (congrArg (fun a : Z => a.val) (historicalDegreeOneDelta_eq_native G A)))
  · intro h
    apply Subtype.ext
    exact (historicalScalarDeltaD_eq_nativeLaplacian G f).trans
      (h.trans (congrArg (fun a : Z => a.val) (historicalDegreeOneDelta_eq_native G A)).symm)

/-- A historical classical solution represents exactly the same weak
gradient in the active canonical Dirichlet energy, and conversely. -/
theorem historicalScalarDeltaD_eq_delta_iff_activeWeakGradient (G : NativeScalarEnergyData M)
    (A : O) (f : Z) :
    δ G (scalarD f) = δ G A ↔
      nativeScalarWeakGradient G A = nativeScalarGradient G f :=
  (historicalScalarDeltaD_eq_delta_iff_native G A f).trans
    (nativeScalarWeakGradient_eq_gradient_iff_poisson G A f).symm


/-- The active harmonic class map is onto precisely when the historical
literal scalar equation is solvable for every active closed one-form.
The criterion does not assume or assert smooth solvability. -/
theorem historicalStandardHarmonicClass_surjective_iff_deltaD
    (G : NativeScalarEnergyData M) :
    Function.Surjective (nativeHarmonicOneClass (l2Frame 3)
      G.metric G.positiveAtlas G.metricSmooth) ↔
      ∀ a : nativeClosedOne M, ∃ f : Z,
        δ G (scalarD f) = δ G (⟨a.val,a.property.1⟩ : O) := by
  let L := nativeHarmonicOneClass (l2Frame 3) G.metric G.positiveAtlas G.metricSmooth
  let H (a : nativeClosedOne M) :=
    nativeOneClass_in_harmonic_range_iff_poisson (l2Frame 3)
      G.metric G.positiveAtlas G.metricSmooth a
  constructor
  · intro h a
    obtain ⟨v,hv⟩ := h (nativeDeRhamOneClass a)
    obtain ⟨f,hf⟩ := (H a).mp ⟨v,hv⟩
    exact ⟨f,(historicalScalarDeltaD_eq_delta_iff_native G ⟨a.val,a.property.1⟩ f).mpr hf⟩
  · intro h q
    refine Quotient.inductionOn q ?_
    intro a
    change ∃ v, L v = nativeDeRhamOneClass a
    obtain ⟨f,hf⟩ := h a
    exact (H a).mpr ⟨f,(historicalScalarDeltaD_eq_delta_iff_native G ⟨a.val,a.property.1⟩ f).mp hf⟩


section ReusedClassical
open Ch17ChartPoincare Ch17KahlerSurfaceAlgebra

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

/-- Reuse the fully verified historical compact connected classical
solution on its original model. The output solves the active literal
scalar Hodge equation on the same native smooth forms. -/
theorem nativeHistoricalScalarPoisson_hasSmoothSolution
    (G : NativeScalarEnergyData M) (A : O) :
    ∃ f : Z, manifoldHodgeLaplacian (l2Frame 3) G.metric 0 (Nat.zero_le 4) f.val =
      (nativeScalarPoissonSource G A).val := by
  let hodge₀ := hodgeScalarIntoCompletion G.metric G.positiveAtlas G.metricSmooth
  have hμ : (∫ x, zeroFormFunction (δ G A).val x ∂nativeRiemannianBorelMeasure G.metric) = 0 := by
    rw [← nativeScalarCompletionMean_eq_metricIntegral G.metric G.positiveAtlas G.metricSmooth]
    change ⟪hodge₀ (scalarOne : Z),hodge₀ (δ G A)⟫_ℝ = 0
    rw [hodgeScalarIntoCompletion_inner G.metric G.positiveAtlas G.metricSmooth]
    exact degreeOneDelta_mean_zero G.metric G.positiveAtlas G.metricSmooth A
  obtain ⟨f,hf,_⟩ := nativeCompactConnected_existsUnique_classicalScalarPoisson
    G.metric G.positiveAtlas G.metricSmooth (δ G A) hμ
  exact ⟨f,(historicalScalarDeltaD_eq_delta_iff_native G A f).mp hf.2⟩

/-- The active native completed-energy solution is realized by the
derivative of an actual smooth scalar in the proved historic scope. -/
theorem nativeHistoricalScalarPoisson_weakGradient_isSmooth
    (G : NativeScalarEnergyData M) (A : O) :
    ∃ f : Z, nativeScalarWeakGradient G A = nativeScalarGradient G f := by
  obtain ⟨f,hf⟩ := nativeHistoricalScalarPoisson_hasSmoothSolution G A
  exact ⟨f,(nativeScalarWeakGradient_eq_gradient_iff_poisson G A f).mpr hf⟩

/-- Each actual active de Rham class has a harmonic representative,
by a literal transported smooth scalar Poisson correction. -/
theorem nativeHistoricalHarmonicOneClass_surjective (G : NativeScalarEnergyData M) :
    Function.Surjective (nativeHarmonicOneClass (l2Frame 3)
      G.metric G.positiveAtlas G.metricSmooth) := by
  apply (historicalStandardHarmonicClass_surjective_iff_deltaD G).mpr
  intro a
  obtain ⟨f,hf⟩ := nativeHistoricalScalarPoisson_hasSmoothSolution G ⟨a.val,a.property.1⟩
  exact ⟨f,(historicalScalarDeltaD_eq_delta_iff_native G ⟨a.val,a.property.1⟩ f).mpr hf⟩

/-- The active harmonic-versus-de Rham class map itself is an isomorphism,
not only an unidentified equicardinality or dimension comparison. -/
def nativeHistoricalHarmonicOneDeRhamEquiv (G : NativeScalarEnergyData M) :
    nativeHarmonicOneSubmodule (l2Frame 3) G.metric G.positiveAtlas G.metricSmooth ≃ₗ[ℝ]
      NativeSmoothDeRhamOne M :=
  LinearEquiv.ofBijective (nativeHarmonicOneClass (l2Frame 3)
      G.metric G.positiveAtlas G.metricSmooth)
    ⟨nativeHarmonicOneClass_injective (l2Frame 3) G.metric G.positiveAtlas G.metricSmooth,
      nativeHistoricalHarmonicOneClass_surjective G⟩

/-- Actual harmonic forms identify with the project's literal real first
de Rham cohomology on the same compact connected manifold. -/
def nativeHistoricalHarmonicOneProjectDeRhamEquiv (G : NativeScalarEnergyData M) :
    nativeHarmonicOneSubmodule (l2Frame 3) G.metric G.positiveAtlas G.metricSmooth ≃ₗ[ℝ]
      DeRhamCohomology K M (univ : Set M) 1 :=
  (nativeHistoricalHarmonicOneDeRhamEquiv G).trans nativeSmoothDeRhamOne_equiv_project

/-- For a compact connected Kähler surface in the original standard-frame
scope, the real dimension of the actual first smooth de Rham quotient
is even. No singular cohomology comparison is claimed here. -/
theorem nativeHistoricalKahler_deRhamOne_even_finrank
    (w : SymplecticForm K M) (g : SmoothRiemannianMetric K M)
    (J : AlmostComplexStructure K M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour (l2Frame 3) w.form)
    (ha : PositiveAtlas (l2Frame 3) M) :
    Even (Module.finrank ℝ (NativeSmoothDeRhamOne M)) := by
  let G : NativeScalarEnergyData M :=
    ⟨g.metric,ha,kahler_metricCoefficientsSmooth_of_compatible (l2Frame 3) w g J hg⟩
  have h := nativeKahler_harmonicOne_even_finrank (l2Frame 3) w g J hJ hg ho ha
  exact (nativeHistoricalHarmonicOneDeRhamEquiv G).finrank_eq ▸ h

/-- The same evenness for the existing named project cohomology type. -/
theorem nativeHistoricalKahler_projectDeRhamOne_even_finrank
    (w : SymplecticForm K M) (g : SmoothRiemannianMetric K M)
    (J : AlmostComplexStructure K M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour (l2Frame 3) w.form)
    (ha : PositiveAtlas (l2Frame 3) M) :
    Even (Module.finrank ℝ (DeRhamCohomology K M (univ : Set M) 1)) := by
  exact (nativeSmoothDeRhamOne_equiv_project (M:=M)).finrank_eq ▸
    nativeHistoricalKahler_deRhamOne_even_finrank w g J hJ hg ho ha

end ReusedClassical

end CannasHarness.Smooth.Ch17NativeHistoricalScalarOperatorBridge
