import CannasHarness.Chapter30ActualOriginalCrossWindowBetaDensity

/-! Raw original phase-cover input and a literal full matched
coordinate-patch equality on one genuine open original quotient.
No chart, even rank, density, Jacobian or measure is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualReducedBeta.Independent
open Ch30FiniteCoverVolume Ch30ActualSliceLevelAtlas Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualCrossWindow

section Literal
variable {V W L N Q : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace L] [ChartedSpace V L] [IsManifold 𝓘(ℝ,V) ∞ L]
  [TopologicalSpace N] [ChartedSpace W N] [IsManifold 𝓘(ℝ,W) ∞ N]
  [TopologicalSpace Q] [MeasurableSpace Q]

def RawBetaCoordinatePatch (α : SymplecticForm V L) (β : SymplecticForm W N)
    (f : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,W) L N ∞) (π₁ : L→Q) (π₂ : N→Q) (p : L) : Prop :=
  ∃ (m : ℕ) (a : RealCoordinates (2*m)≃L[ℝ]V) (b : RealCoordinates (2*m)≃L[ℝ]W),
    let q := f p
    let A := actualBetaOverlap (W:=W) a p q f
    let t := actualBetaTransition a b p q f
    Module.finrank ℝ V=2*m ∧ Module.finrank ℝ W=2*m ∧
    IsOpen A ∧ A.Nonempty ∧ MeasurableSet (t '' A) ∧
    (∀ x∈A,0<actualBetaChartDensity α a p x ∧
      actualBetaChartDensity α a p x =
        |LinearMap.det (fderiv ℝ t x).toLinearMap| * actualBetaChartDensity β b q (t x)) ∧
    Measure.map (fun x : A=>π₁ (actualBetaChartParam a p x.val))
      (Measure.comap (Subtype.val : A→RealCoordinates (2*m))
        (volume.withDensity (fun x=>ENNReal.ofReal |actualBetaChartSigned α a p x|))) =
    Measure.map (fun y : t '' A=>π₂ (actualBetaChartParam b q y.val))
      (Measure.comap (Subtype.val : (t '' A)→RealCoordinates (2*m))
        (volume.withDensity (fun y=>ENNReal.ofReal |actualBetaChartSigned β b q y|)))

omit [TopologicalSpace Q] in
theorem raw_unbundle_beta_coordinate_patch (α : SymplecticForm V L) (β : SymplecticForm W N)
    (f : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,W) L N ∞) (π₁ : L→Q) (π₂ : N→Q) (p : L)
    (H : ActualBetaMatchedQuotientPieces α β f π₁ π₂ p) :
    RawBetaCoordinatePatch α β f π₁ π₂ p := by
  obtain ⟨m,a,b,h₁,h₂,ho,hn,_,_,hJ,hM⟩ := H
  obtain ⟨hImage,hEq⟩ := hM _ ho.measurableSet Subset.rfl
  exact ⟨m,a,b,h₁,h₂,ho,hn,hImage,fun x hx=>⟨(hJ x hx).1,(hJ x hx).2.2.2.1⟩,hEq⟩
end Literal

variable {G D B₁ B₂ X₁ X₂ M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace X₁] [ChartedSpace B₁ X₁] [IsManifold 𝓘(ℝ,B₁) ∞ X₁] [T2Space X₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace X₂] [ChartedSpace B₂ X₂] [IsManifold 𝓘(ℝ,B₂) ∞ X₂] [T2Space X₂]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K₁S" => ActualStandardLevelCoordinates B₁ TD
local notation "K₂S" => ActualStandardLevelCoordinates B₂ TD

theorem raw_actual_original_beta_on_same_quotient_coordinate_patch
    (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M) (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O₁ O₂ : Opens M) (s₁ : X₁→M) (s₂ : X₂→M)
    (q₁ : G×X₁→O₁) (q₂ : G×X₂→O₂)
    (hQ₁ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B₁)) IS ∞ q₁)
    (hQ₂ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B₂)) IS ∞ q₂)
    (hE₁ : (Subtype.val : O₁→M)∘q₁=fun t=>ψ.action t.1 (s₁ t.2))
    (hE₂ : (Subtype.val : O₂→M)∘q₂=fun t=>ψ.action t.1 (s₂ t.2))
    (H₁ H₂ : Subgroup G) [Finite H₁] [Finite H₂] [MulAction H₁ X₁] [MulAction H₂ X₂]
    (hC₁ : letI := actualDiagonalSliceAction (S:=X₁) H₁; IsQuotientCoveringMap q₁ H₁)
    (hC₂ : letI := actualDiagonalSliceAction (S:=X₂) H₂; IsQuotientCoveringMap q₂ H₂)
    (hS₁ : ∀ k : H₁,ContMDiff 𝓘(ℝ,B₁) 𝓘(ℝ,B₁) ∞ (fun x : X₁=>k•x))
    (hS₂ : ∀ k : H₂,ContMDiff 𝓘(ℝ,B₂) 𝓘(ℝ,B₂) ∞ (fun x : X₂=>k•x))
    (c : TD) (u : ActualNativeFixedLevel (μ∘s₁) c) (v : ActualNativeFixedLevel (μ∘s₂) c)
    (hSame : actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₁ u.val,u.property⟩=
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₂ v.val,v.property⟩) :
    let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hE₁⟩
    let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hE₂⟩
    let K := ψ.stabilizer (W₁.levelAnchor μ c u)
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    letI : IsManifold 𝓘(ℝ,K₁S) ∞ (W₁.Level μ c) := W₁.levelIsManifold μ c hμ hmul
    letI : IsManifold 𝓘(ℝ,K₂S) ∞ (W₂.Level μ c) := W₂.levelIsManifold μ c hμ hmul
    Finite K ∧ ψ.stabilizer (s₂ v.val)=K ∧
    ∃ (h₁ : K≤H₁) (h₂ : K≤H₂),
      letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K h₁
      letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K h₂
      ∃ (g : G) (A : ActualCrossWindowPhaseLift (K₁:=K₁S) (K₂:=K₂S)
            ψ (W₁.levelAnchor μ c) (W₂.levelAnchor μ c) g u v)
        (P : ActualCrossWindowInvariantOpenDiffeomorph (H:=K) A),
        letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
        letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
        ∃ (O : Opens (ActualOriginalLiteralMomentOrbitSpace μ hμ c))
          (χ₁ : ActualNativeOrbitQuotient K P.source≃ₜO)
          (χ₂ : ActualNativeOrbitQuotient K P.target≃ₜO)
          (α : SymplecticForm K₁S P.source) (β : SymplecticForm K₂S P.target),
          letI : MeasurableSpace O := borel O
          let π₁ := χ₁∘actualNativeOrbitClass (G:=K)
          let π₂ := χ₂∘actualNativeOrbitClass (G:=K)
          actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₁ u.val,u.property⟩∈O ∧
          (∀ x : P.source,(π₁ x).val=actualOriginalLiteralFixedLevelOrbitClass μ hμ c
            ⟨s₁ x.val.val,x.val.property⟩) ∧
          (∀ y : P.target,(π₂ y).val=actualOriginalLiteralFixedLevelOrbitClass μ hμ c
            ⟨s₂ y.val.val,y.val.property⟩) ∧
          α.form=Form.pullback (E:=K₁S) (Subtype.val : P.source→W₁.Level μ c)
            (Form.pullback (E:=K₁S) (s₁∘(Subtype.val : W₁.Level μ c→X₁)) η.form) ∧
          β.form=Form.pullback (E:=K₂S) (Subtype.val : P.target→W₂.Level μ c)
            (Form.pullback (E:=K₂S) (s₂∘(Subtype.val : W₂.Level μ c→X₂)) η.form) ∧
          RawBetaCoordinatePatch α β P.diffeo π₁ π₂ ⟨u,P.center_mem⟩ := by
  let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hE₁⟩
  let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hE₂⟩
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  let K := ψ.stabilizer (W₁.levelAnchor μ c u)
  letI : IsManifold 𝓘(ℝ,K₁S) ∞ (W₁.Level μ c) := W₁.levelIsManifold μ c hμ hmul
  letI : IsManifold 𝓘(ℝ,K₂S) ∞ (W₂.Level μ c) := W₂.levelIsManifold μ c hμ hmul
  obtain ⟨hFin,hK,h₁,h₂,g,A,P,O,χ₁,χ₂,α,β,hu,hx,hy,ha,hb,h⟩ :=
    exists_actual_original_cross_window_beta_weighted_quotient_pieces hω μ hμ hmul
      W₁ W₂ H₁ H₂ hC₁ hC₂ hS₁ hS₂ c u v hSame
  letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K h₁
  letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K h₂
  letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
  letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
  letI : MeasurableSpace O := borel O
  exact ⟨hFin,hK,h₁,h₂,g,A,P,O,χ₁,χ₂,α,β,hu,hx,hy,ha,hb,
    raw_unbundle_beta_coordinate_patch α β P.diffeo _ _ ⟨u,P.center_mem⟩ h⟩

#print axioms raw_actual_original_beta_on_same_quotient_coordinate_patch
#print axioms raw_unbundle_beta_coordinate_patch
#print axioms actual_beta_signed_and_absolute_chart_jacobian
end CannasHarness.Smooth.Ch30ActualReducedBeta.Independent
