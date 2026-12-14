import CannasHarness.Chapter30ActualOriginalOpenCoverMeasure
import CannasHarness.Chapter30ActualSmoothSymplecticVolumeForm

/-! Toward §30.3 b011: actual signed Borel volume transfer in
degree one. The same source topological space is given explicit
compatible charts, and the measure of every chart piece is
independently checked by the genuine inverse before it is called
the Liouville measure. No cover multiplicity or measure oracle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
noncomputable section
open Set Function Topology TopologicalSpace Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30ActualCoverLiouville Ch30LiteralLiouville Ch30FiniteCoverVolume Ch30ActualTopWedge
variable {n : ℕ} {E P M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  [MeasurableSpace P] [BorelSpace P]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "ES" => RealCoordinates (2*n)
local notation "IP" => 𝓘(ℝ,E)
local notation "IM" => 𝓘(ℝ,ES)
variable (O : Opens M)
  (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,RealCoordinates (2*n)) P O ∞)
local notation "ι" => (Subtype.val:O→M)
local notation "loc" => Diffeomorph.isLocalDiffeomorph e

@[reducible]
def actualSignedVolumeSourceAtlas : ChartedSpace ES P :=
  actualCoverAdaptedChartedSpace (E:=ES) IP e loc

omit [MeasurableSpace P] [BorelSpace P] [MeasurableSpace M] [BorelSpace M] in
theorem actual_signed_volume_source_isManifold :
    letI := actualSignedVolumeSourceAtlas O e
    IsManifold IM ∞ P :=
  actual_cover_adapted_isManifold IP e loc

def actualSignedVolumeSourceSymplectic (w : SymplecticForm ES M) :
    letI := actualSignedVolumeSourceAtlas O e
    letI := actual_signed_volume_source_isManifold O e
    SymplecticForm ES P :=
  actualCoverAdaptedSignedPullback (n:=n) IP e loc (actual_dh_original_open_symplectic w O)

/-- The inverse pullback of the actual restricted ambient Borel
measure has the independently checked Liouville densities in
the genuine compatible source coordinates. -/
def actualSignedVolumeSourceLiouville (w : SymplecticForm ES M) (η : LiouvilleMeasure w) :
    letI := actualSignedVolumeSourceAtlas O e
    letI := actual_signed_volume_source_isManifold O e
    LiouvilleMeasure (actualSignedVolumeSourceSymplectic O e w) := by
  letI := actualSignedVolumeSourceAtlas O e
  letI := actual_signed_volume_source_isManifold O e
  let W := actual_dh_original_open_symplectic w O
  let ν := actual_dh_original_open_liouville w η O
  let m := Measure.map e.symm ν.measure
  have hl (S : Set P) (hS : MeasurableSet S) (_ : InjOn e S) :
      m S=ν.measure (e '' S) := by
    rw [show m=Measure.map e.symm ν.measure from rfl,Measure.map_apply e.symm.continuous.measurable hS]
    congr 1
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x,hx,e.apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      change e.symm (e y)∈S
      simpa using hy
  exact actualCoverAdaptedLiouvilleFromBorelLift (n:=n) IP e loc W ν m hl

theorem actual_signed_volume_source_pushforward (w : SymplecticForm ES M) (η : LiouvilleMeasure w) :
    letI := actualSignedVolumeSourceAtlas O e
    letI := actual_signed_volume_source_isManifold O e
    Measure.map (ι ∘ e) (actualSignedVolumeSourceLiouville O e w η).measure=
      η.measure.restrict O := by
  letI := actualSignedVolumeSourceAtlas O e
  letI := actual_signed_volume_source_isManifold O e
  let ν := actual_dh_original_open_liouville w η O
  change Measure.map (ι ∘ e) (Measure.map e.symm ν.measure)=_
  have he : Measurable e := e.continuous.measurable
  have hi : Measurable ι := measurable_subtype_coe
  rw [Measure.map_map (hi.comp he) e.symm.continuous.measurable]
  rw [show (ι ∘ e) ∘ e.symm = ι from funext (fun x=>congrArg ι (e.apply_symm_apply x))]
  exact actual_dh_original_open_liouville_map w η O

omit [MeasurableSpace P] [BorelSpace P] [MeasurableSpace M] [BorelSpace M] in
/-- No silent substitution of charted space: the same signed
model form is on the original atlas, related by this smooth
identity to the adapted Liouville charts. -/
theorem actual_signed_volume_source_form (w : SymplecticForm ES M) (σ : Form E P 2)
    (hσ : Form.pullback (E:=E) (F:=ES) (ι ∘ e) w.form=σ) :
    letI := actualSignedVolumeSourceAtlas O e
    letI := actual_signed_volume_source_isManifold O e
    Form.pullback (E:=E) (F:=ES) (id : P→P) (actualSignedVolumeSourceSymplectic O e w).form=σ := by
  letI := actualSignedVolumeSourceAtlas O e
  letI := actual_signed_volume_source_isManifold O e
  let q : P→O := e
  have hq := (actual_cover_adapted_local_diffeomorph IP q loc).contMDiff
  have hid := (actual_cover_adapted_identity_smooth_both IP q loc).1
  have hι : ContMDiff IM IM ∞ ι := contMDiff_subtype_val
  have hw : (actual_dh_original_open_symplectic w O).form=Form.pullback (E:=ES) ι w.form := rfl
  change Form.pullback (E:=E) (F:=ES) (id : P→P)
    (Form.pullback (E:=ES) (F:=ES) q (actual_dh_original_open_symplectic w O).form)=σ
  rw [hw,←actual_native_cover_form_pullback_comp q ι hq hι,
    ←actual_native_cover_form_pullback_comp (id : P→P) (ι ∘ q) hid (hι.comp hq)]
  exact hσ

omit [MeasurableSpace P] [BorelSpace P] [MeasurableSpace M] [BorelSpace M] in
/-- The same sigma's genuine signed n-th-power divided by n!,
not just a measure with absolute chart weights. -/
theorem actual_signed_volume_source_normalized_top (w : SymplecticForm ES M) (σ : Form E P 2)
    (hσ : Form.pullback (E:=E) (F:=ES) (ι ∘ e) w.form=σ) (x : P) :
    letI := actualSignedVolumeSourceAtlas O e
    letI := actual_signed_volume_source_isManifold O e
    ((Form.pullback (E:=E) (F:=ES) (id : P→P)
      (actualOriginalSmoothSymplecticVolume (actualSignedVolumeSourceSymplectic O e w))) x).toAlternatingMap=
      actualNormalizedTopExterior (actualPairedChartOrder n) (σ x).toAlternatingMap := by
  letI := actualSignedVolumeSourceAtlas O e
  letI := actual_signed_volume_source_isManifold O e
  let S := actualSignedVolumeSourceSymplectic O e w
  let L : E→ₗ[ℝ]ES := (mfderiv IP IM (id : P→P) x).toLinearMap
  have h := actual_signed_volume_source_form O e w σ hσ
  have ht : (S.form x).toAlternatingMap.compLinearMap L=(σ x).toAlternatingMap :=
    congrArg (fun A : Form E P 2=>(A x).toAlternatingMap) h
  change ((actualOriginalSmoothSymplecticVolume S x).toAlternatingMap).compLinearMap L=_
  rw [actual_original_symplectic_volume_exact_intrinsic,←ht,actual_normalized_top_exterior_pullback]
  rfl

#print axioms actualSignedVolumeSourceLiouville
#print axioms actual_signed_volume_source_pushforward
#print axioms actual_signed_volume_source_form
#print axioms actual_signed_volume_source_normalized_top
end CannasHarness.Smooth.Ch30ActualFullSignedBand
