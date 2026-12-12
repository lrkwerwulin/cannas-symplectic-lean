import CannasHarness.Chapter30ActualReducedBetaBorelJacobian
import CannasHarness.Chapter30ActualOriginalCrossWindowOpenQuotientOverlap

/-! The actual two regular windows of the same original level,
on their genuine common open orbit patch. Their reduced signed
forms induce the actual positive coordinate densities; matched
Borel chart pieces push to the very same measure on that open
patch. This makes no atlas-wide or reduced-volume assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
noncomputable section
open Set Function Topology TopologicalSpace Module MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualReducedBeta
open Ch30FiniteCoverVolume Ch30ActualNativeOrbitWindow
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30ActualLiteralImageLevelOrbitQuotient

section Coordinated
variable {V W L₁ L₂ Q : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace L₁] [ChartedSpace V L₁] [IsManifold 𝓘(ℝ,V) ∞ L₁]
  [TopologicalSpace L₂] [ChartedSpace W L₂] [IsManifold 𝓘(ℝ,W) ∞ L₂]
  [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
local notation "IV" => 𝓘(ℝ,V)
local notation "IW" => 𝓘(ℝ,W)

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ L₁] in
private theorem native_open_beta_val_isLocalDiffeomorph (U : Opens L₁) :
    IsLocalDiffeomorph IV IV ∞ (Subtype.val : U→L₁) := by
  intro x
  let d := actualNativeOpenInclusionPartial (E:=V) U x
  have hx : x∈d.source := by
    rw [actual_native_open_inclusion_partial_source (E:=V)]
    exact mem_univ _
  exact ⟨d,hx,fun _ _=>rfl⟩

def actualBetaOpenSymplectic (α : SymplecticForm V L₁) (U : Opens L₁) : SymplecticForm V U :=
  actualNativeLocalDiffPullbackSymplectic (Subtype.val : U→L₁) (native_open_beta_val_isLocalDiffeomorph U) α

/-- An existence claim about the exact chart of an actual open
lift; no measure witness is an input. Both weights are defined
from the actual native forms and the same normalized reference
Euclidean volume in their respective Euclidean chart parameters. -/
def ActualBetaMatchedQuotientPieces
    (α : SymplecticForm V L₁) (β : SymplecticForm W L₂)
    (f : Diffeomorph IV IW L₁ L₂ ∞) (π₁ : L₁→Q) (π₂ : L₂→Q) (p : L₁) : Prop :=
  ∃ (m : ℕ) (a : RealCoordinates (2*m)≃L[ℝ]V) (b : RealCoordinates (2*m)≃L[ℝ]W),
    let q := f p
    let U := actualBetaOverlap (W:=W) a p q f
    let t := actualBetaTransition a b p q f
    Module.finrank ℝ V=2*m ∧ Module.finrank ℝ W=2*m ∧ IsOpen U ∧ U.Nonempty ∧
    ContDiffOn ℝ ∞ (actualBetaChartDensity α a p) (actualBetaChartDomain a p) ∧
    ContDiffOn ℝ ∞ (actualBetaChartDensity β b q) (actualBetaChartDomain b q) ∧
    (∀ x∈U,
      let J := LinearMap.det (fderiv ℝ t x).toLinearMap
      0<actualBetaChartDensity α a p x ∧ 0<actualBetaChartDensity β b q (t x) ∧
        actualBetaChartSigned α a p x=J*actualBetaChartSigned β b q (t x) ∧
        actualBetaChartDensity α a p x= |J| * actualBetaChartDensity β b q (t x) ∧ J≠0) ∧
    ∀ (A : Set (RealCoordinates (2*m))),MeasurableSet A → A⊆U →
      MeasurableSet (t '' A) ∧
      Measure.map (fun y : A=>π₁ (actualBetaChartParam a p y.val)) (actualBetaWeightedPiece α a p A)=
        Measure.map (fun z : t '' A=>π₂ (actualBetaChartParam b q z.val))
          (actualBetaWeightedPiece β b q (t '' A))

theorem actual_beta_diffeomorph_matched_quotient_pieces
    (α : SymplecticForm V L₁) (β : SymplecticForm W L₂)
    (f : Diffeomorph IV IW L₁ L₂ ∞) (hω : Form.pullback f β.form=α.form)
    (π₁ : L₁→Q) (π₂ : L₂→Q) (h₂ : Continuous π₂) (hπ : π₂∘f=π₁) (p : L₁) :
    ActualBetaMatchedQuotientPieces α β f π₁ π₂ p := by
  obtain ⟨m,hV⟩ := actual_reduced_beta_model_even α p
  let D : V≃L[ℝ]W := f.mfderivToContinuousLinearEquiv (by simp) p
  have hW : Module.finrank ℝ W=2*m := D.toLinearEquiv.finrank_eq.symm.trans hV
  let a : RealCoordinates (2*m)≃L[ℝ]V :=
    (LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin,hV])).toContinuousLinearEquiv
  let b : RealCoordinates (2*m)≃L[ℝ]W :=
    (LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin,hW])).toContinuousLinearEquiv
  let q := f p
  let y := a.symm ((chartAt V p) p)
  have hy : y∈actualBetaChartDomain a p := by
    change a (a.symm ((chartAt V p) p))∈(chartAt V p).target
    rw [a.apply_symm_apply]
    exact (chartAt V p).map_source (mem_chart_source V p)
  have hyP : actualBetaChartParam a p y=p := by
    change (chartAt V p).symm (a (a.symm ((chartAt V p) p)))=p
    rw [a.apply_symm_apply,(chartAt V p).left_inv (mem_chart_source V p)]
  have hyU : y∈actualBetaOverlap (W:=W) a p q f := by
    refine ⟨hy,?_⟩
    change f (actualBetaChartParam a p y)∈(chartAt W q).source
    rw [hyP]
    exact mem_chart_source W q
  refine ⟨m,a,b,hV,hW,actual_beta_overlap_open (W:=W) a p q f f.contMDiff,⟨y,hyU⟩,
    actual_beta_chart_density_smoothOn α a p,actual_beta_chart_density_smoothOn β b q,?_,?_⟩
  · intro z hz
    exact ⟨actual_beta_chart_density_positive α a p z hz.1,
      actual_beta_chart_density_positive β b q _
        (actual_beta_transition_maps_to_chart a b p q f z hz).1,
      actual_beta_signed_and_absolute_chart_jacobian α β a b p q f f.contMDiff hω z hz⟩
  · intro A hA hU
    exact ⟨(actual_beta_Borel_piece_weighted_mass α β a b p q f f.contMDiff f.injective hω A hA hU).1,
      actual_beta_weighted_pieces_to_same_quotient α β a b p q f
        f.contMDiff f.injective hω π₁ π₂ h₂ hπ A hA hU⟩
end Coordinated

section Original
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
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K₁S" => ActualStandardLevelCoordinates B₁ TD
local notation "K₂S" => ActualStandardLevelCoordinates B₂ TD
local notation "IK₁" => 𝓘(ℝ,K₁S)
local notation "IK₂" => 𝓘(ℝ,K₂S)

theorem exists_actual_original_cross_window_beta_weighted_quotient_pieces
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁)
    (W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂)
    (H₁ H₂ : Subgroup G) [Finite H₁] [Finite H₂] [MulAction H₁ X₁] [MulAction H₂ X₂]
    (hC₁ : W₁.DeckCover H₁) (hC₂ : W₂.DeckCover H₂)
    (hS₁ : ∀ k : H₁,ContMDiff 𝓘(ℝ,B₁) 𝓘(ℝ,B₁) ∞ (fun x : X₁=>k•x))
    (hS₂ : ∀ k : H₂,ContMDiff 𝓘(ℝ,B₂) 𝓘(ℝ,B₂) ∞ (fun x : X₂=>k•x))
    (c : TD) (u : W₁.Level μ c) (v : W₂.Level μ c)
    (hSame : W₁.originalOrbitAnchor μ hμ c u=W₂.originalOrbitAnchor μ hμ c v) :
    let K := ψ.stabilizer (W₁.levelAnchor μ c u)
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    letI : IsManifold IK₁ ∞ (W₁.Level μ c) := W₁.levelIsManifold μ c hμ hmul
    letI : IsManifold IK₂ ∞ (W₂.Level μ c) := W₂.levelIsManifold μ c hμ hmul
    Finite K ∧ ψ.stabilizer (W₂.levelAnchor μ c v)=K ∧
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
          W₁.originalOrbitAnchor μ hμ c u∈O ∧
          (∀ x,(π₁ x).val=W₁.originalOrbitAnchor μ hμ c x.val) ∧
          (∀ y,(π₂ y).val=W₂.originalOrbitAnchor μ hμ c y.val) ∧
          α.form=Form.pullback (E:=K₁S) (Subtype.val : P.source→W₁.Level μ c)
            (Form.pullback (E:=K₁S) (W₁.levelAnchor μ c) η.form) ∧
          β.form=Form.pullback (E:=K₂S) (Subtype.val : P.target→W₂.Level μ c)
            (Form.pullback (E:=K₂S) (W₂.levelAnchor μ c) η.form) ∧
          ActualBetaMatchedQuotientPieces α β P.diffeo π₁ π₂ ⟨u,P.center_mem⟩ := by
  let K := ψ.stabilizer (W₁.levelAnchor μ c u)
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  letI : IsManifold IK₁ ∞ (W₁.Level μ c) := W₁.levelIsManifold μ c hμ hmul
  letI : IsManifold IK₂ ∞ (W₂.Level μ c) := W₂.levelIsManifold μ c hμ hmul
  obtain ⟨hFin,hK,h₁,h₂,g,A,P,O,χ₁,χ₂,e,hu,_,_,hχ₁,hχ₂,hE,_,hComm,hβ⟩ :=
    exists_actual_original_cross_window_invariant_open_quotient_overlap hω μ hμ hmul
      W₁ W₂ H₁ H₂ hC₁ hC₂ hS₁ hS₂ c u v hSame
  letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K h₁
  letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K h₂
  letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
  letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
  letI : MeasurableSpace O := borel O
  letI : BorelSpace O := ⟨rfl⟩
  let w₁ : SymplecticForm K₁S (W₁.Level μ c) :=
    ⟨Form.pullback (E:=K₁S) (W₁.levelAnchor μ c) η.form,
      (W₁.canonical_level_symplectic_and_product μ c hμ hmul hω).2.1⟩
  let w₂ : SymplecticForm K₂S (W₂.Level μ c) :=
    ⟨Form.pullback (E:=K₂S) (W₂.levelAnchor μ c) η.form,
      (W₂.canonical_level_symplectic_and_product μ c hμ hmul hω).2.1⟩
  let α := actualBetaOpenSymplectic w₁ P.source
  let β := actualBetaOpenSymplectic w₂ P.target
  let π₁ : P.source→O := χ₁∘actualNativeOrbitClass (G:=K)
  let π₂ : P.target→O := χ₂∘actualNativeOrbitClass (G:=K)
  have hC : Continuous π₂ := χ₂.continuous.comp isQuotientMap_quotient_mk'.continuous
  have hπ : π₂∘P.diffeo=π₁ := by
    funext x
    change χ₂ (actualNativeOrbitClass (G:=K) (P.diffeo x))=χ₁ (actualNativeOrbitClass (G:=K) x)
    rw [←hE x]
    exact congrFun hComm _
  have hh : Form.pullback (E:=K₁S) (P.diffeo : P.source→P.target) β.form=α.form := hβ
  exact ⟨hFin,hK,h₁,h₂,g,A,P,O,χ₁,χ₂,α,β,hu,hχ₁,hχ₂,rfl,rfl,
    actual_beta_diffeomorph_matched_quotient_pieces α β P.diffeo hh π₁ π₂ hC hπ ⟨u,P.center_mem⟩⟩
end Original

#print axioms actualBetaOpenSymplectic
#print axioms ActualBetaMatchedQuotientPieces
#print axioms actual_beta_diffeomorph_matched_quotient_pieces
#print axioms exists_actual_original_cross_window_beta_weighted_quotient_pieces
end CannasHarness.Smooth.Ch30ActualReducedBeta
