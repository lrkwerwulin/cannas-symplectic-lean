import CannasHarness.Chapter30ActualOriginalPhaseProductLevelForm
import CannasHarness.Chapter30ActualNativeOrbitTranslation
import CannasHarness.Chapter30ActualNativeFixedLevelSmoothLift

/-! An original phase window retains its actual ambient projection.
Expose the canonical literal level atlas (needed for smooth lifting)
and the previously computed signed reduced form in that same atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3950000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30FiniteCoverVolume Ch30ActualCoverLiouville Ch30ActualNativeOrbitWindow
open Ch30ActualFreePhaseReduction Ch30ActualSliceLevelAtlas Ch30ActualSliceReducedForm
open Ch30ActualProductLevelForm Ch30ActualFiniteLevelSliceAction

section Window
variable {G D E M : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

structure ActualNativeMomentWindow (ψ : SmoothAction D G E M) (B X : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X] where
  image : Opens M
  slice : X→M
  projection : G×X→image
  localDiff : IsLocalDiffeomorph (𝓘(ℝ,D).prod 𝓘(ℝ,B)) 𝓘(ℝ,E) ∞ projection
  projection_eq : (Subtype.val : image→M)∘projection=fun t=>ψ.action t.1 (slice t.2)
end Window

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IK" => 𝓘(ℝ,KS)
local notation "IT" => 𝓘(ℝ,D×KS)

namespace ActualNativeMomentWindow
variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow (D:=D) (E:=RealCoordinates (2*n)) ψ B X)

def ambient : G×X→M := (Subtype.val : W.image→M)∘W.projection

theorem ambient_apply (t : G×X) : W.ambient t=ψ.action t.1 (W.slice t.2) :=
  congrFun W.projection_eq t

theorem ambient_unit (x : X) : W.ambient (1,x)=W.slice x :=
  (W.ambient_apply (1,x)).trans (ψ.one _)

theorem ambient_localDiff : IsLocalDiffeomorph IP IS ∞ W.ambient :=
  fun y=>(W.localDiff y).comp IS M (actual_dh_open_inclusion_local_diff (n:=n) W.image (W.projection y))

theorem slice_smooth : ContMDiff IB IS ∞ W.slice :=
  actual_original_phase_slice_inclusion_smooth ψ W.slice W.ambient W.projection_eq
    W.ambient_localDiff.contMDiff

variable (μ : M→(D→L[ℝ]ℝ)) (c : D→L[ℝ]ℝ)
abbrev moment : X→TD := μ∘W.slice
abbrev Level := ActualNativeFixedLevel (W.moment μ) c
abbrev levelAnchor : W.Level μ c→M := W.slice∘Subtype.val
def levelProductAnchor (t : G×W.Level μ c) : M := ψ.action t.1 (W.levelAnchor μ c t.2)

theorem levelAnchor_moment (x : W.Level μ c) : μ (W.levelAnchor μ c x)=c := x.property

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ B]
  [IsManifold 𝓘(ℝ,B) ∞ X] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  {w : SymplecticForm (RealCoordinates (2*n)) M} (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) ∞ (fun t : G×G=>t.1*t.2))

include w hμ hmul

omit [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ X] in
theorem moment_submersion :
    ContMDiff IB Iμ ∞ (W.moment μ) ∧
      ∀ x : X,Surjective (mfderiv IB Iμ (W.moment μ) x : B→L[ℝ]TD) :=
  actual_native_phase_slice_moment_submersion ψ w μ hμ hmul W.slice W.ambient W.ambient_localDiff W.projection_eq

@[reducible]
def levelChart : ChartedSpace KS (W.Level μ c) :=
  let h := W.moment_submersion μ hμ hmul
  let hR (x : W.Level μ c) := h.2 x.val
  actualNativeFixedLevelChartedSpace (W.moment μ) h.1 c hR
    (actual_native_fixed_level_standard_finrank (W.moment μ) c hR)

theorem levelIsManifold :
    letI := W.levelChart μ c hμ hmul
    IsManifold IK ∞ (W.Level μ c) :=
  let h := W.moment_submersion μ hμ hmul
  let hR (x : W.Level μ c) := h.2 x.val
  actual_native_fixed_level_isManifold (W.moment μ) h.1 c hR
    (actual_native_fixed_level_standard_finrank (W.moment μ) c hR)

theorem levelIncl_smooth :
    letI := W.levelChart μ c hμ hmul
    ContMDiff IK IB ∞ (Subtype.val : W.Level μ c→X) :=
  let h := W.moment_submersion μ hμ hmul
  let hR (x : W.Level μ c) := h.2 x.val
  actual_native_fixed_level_inclusion_smooth (W.moment μ) h.1 c hR
    (actual_native_fixed_level_standard_finrank (W.moment μ) c hR)

theorem levelAnchor_smooth :
    letI := W.levelChart μ c hμ hmul
    ContMDiff IK IS ∞ (W.levelAnchor μ c) := by
  letI := W.levelChart μ c hμ hmul
  exact W.slice_smooth.comp (W.levelIncl_smooth μ c hμ hmul)

theorem levelLift_smooth {A P : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace P] [ChartedSpace A P]
    (j : P→X) (hj : ContMDiff 𝓘(ℝ,A) IB ∞ j) (h : ∀ x,W.moment μ (j x)=c) :
    letI := W.levelChart μ c hμ hmul
    ContMDiff 𝓘(ℝ,A) IK ∞ (actualNativeFixedLevelLift (W.moment μ) c j h) :=
  let hs := W.moment_submersion μ hμ hmul
  let hR (x : W.Level μ c) := hs.2 x.val
  actual_native_fixed_level_smooth_lift (W.moment μ) hs.1 c hR
    (actual_native_fixed_level_standard_finrank (W.moment μ) c hR) j hj h

/-- This is the signed original form, with its true product pullback
on the canonical native atlas, rather than an arbitrary level atlas. -/
theorem canonical_level_symplectic_and_product (hω : ψ.IsSymplectic w) :
    letI := W.levelChart μ c hμ hmul
    letI := actualPhaseLevelProductCharts (D:=D) (K:=KS) (G:=G) (W.moment μ) c
    let β := Form.pullback (E:=KS) (F:=ES) (W.levelAnchor μ c) w.form
    ContMDiff IT IS ∞ (W.levelProductAnchor μ c) ∧ β.IsSymplectic ∧
      Form.pullback (E:=D×KS) (W.levelProductAnchor μ c) w.form =
        Form.pullback (E:=D×KS) (Prod.snd : G×W.Level μ c→W.Level μ c) β := by
  let q := W.projection
  let hQ := W.localDiff
  let O := W.image
  let m := W.moment μ
  letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hQ
  letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP q hQ
  let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hQ (actual_dh_original_open_symplectic (n:=n) w O)
  let f := μ∘W.ambient
  obtain ⟨_,_,_,hPres,hHam,hFact⟩ :=
    actual_signed_phase_cover_free_hamiltonian (n:=n) ψ w hω μ hμ hmul O W.slice q hQ W.projection_eq
  have hm := (W.moment_submersion μ hμ hmul).1
  let hR (x : W.Level μ c) := (W.moment_submersion μ hμ hmul).2 x.val
  letI := W.levelChart μ c hμ hmul
  letI : IsManifold IK ∞ (W.Level μ c) := W.levelIsManifold μ c hμ hmul
  letI := actualPhaseLevelProductCharts (D:=D) (K:=KS) (G:=G) m c
  have hi := W.levelIncl_smooth μ c hμ hmul
  obtain ⟨β,hβ,_⟩ := actual_canonical_phase_slice_reduced_form hmul q hQ f m c hm hFact hR wUp hHam
  have hOriginal := actual_original_phase_slice_unit_pullback_eq ψ w O W.slice q hQ W.projection_eq m c hi
  have hβ₀ : β.form=Form.pullback (E:=KS) (F:=ES) (W.levelAnchor μ c) w.form := hβ.trans hOriginal
  have hCompose : W.levelProductAnchor μ c=W.ambient∘actualPhaseProductLevelInclusion (G:=G) m c :=
    funext fun t=>(W.ambient_apply (t.1,t.2.val)).symm
  have hFa : ContMDiff IS IS ∞ W.ambient := contMDiff_subtype_val.comp
    (actual_cover_adapted_local_diffeomorph IP q hQ).contMDiff
  have hb : ContMDiff IT IS ∞ (W.levelProductAnchor μ c) :=
    hCompose ▸ (hFa.comp (actual_product_level_inclusion_smooth m c hi q hQ))
  have hProd := actual_phase_product_level_native_tensor_pullback hmul q hQ f m c hFact hi wUp hHam hPres
  have hPhys := actual_original_phase_product_level_signed_cover_pullback ψ w O W.slice q hQ W.projection_eq m c hi
  refine ⟨hb,hβ₀ ▸ β.isSymplectic,hPhys.trans (hProd.trans ?_)⟩
  exact congrArg (fun η : Form KS (W.Level μ c) 2=>
    Form.pullback (E:=D×KS) (Prod.snd : G×W.Level μ c→W.Level μ c) η) (hβ.symm.trans hβ₀)

end ActualNativeMomentWindow
#print axioms ActualNativeMomentWindow.ambient_localDiff
#print axioms ActualNativeMomentWindow.levelLift_smooth
#print axioms ActualNativeMomentWindow.canonical_level_symplectic_and_product
end CannasHarness.Smooth.Ch30ActualCrossWindow
