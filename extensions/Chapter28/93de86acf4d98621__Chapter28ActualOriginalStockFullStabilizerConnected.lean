import CannasHarness.Chapter28ActualFullNativeSliceFaithful
import CannasHarness.Chapter28ActualFullPhaseCharacterFrame
import CannasHarness.Chapter28ActualNativeFullLineMarkedPhase
import CannasHarness.Chapter28ActualFaithfulFullMarkConnected
import CannasHarness.Chapter28ActualMatchedComplexSliceReindex

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalStockFullStabilizerConnected
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualOriginalHamiltonianMarkingData
open CannasHarness.Chapter28ActualMarkedHamiltonianTubeSelection
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerCoordinateWindow
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28ActualFullNativeSymplecticSlice
open CannasHarness.Chapter28ActualFullNativeSliceFaithful
open CannasHarness.Chapter28ActualFullPhaseCharacterFrame
open CannasHarness.Chapter28ActualNativeFullLineMarkedPhase
open CannasHarness.Chapter28ActualFaithfulFullMarkConnected
open CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions
open CannasHarness.Chapter28ActualMarkedOriginalSliceAction
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockProperPeriodComplement
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex
open CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter29StandardCircleProductManifold

variable {E M : Type} {n : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "Gₛ" => (Fin n→Circle)
local notation "Dₛ" => CircleProductModel (Fin n)
local instance originalStockAtlas : ChartedSpace Dₛ Gₛ := standardCircleProductChartedSpace (Fin n)
local instance originalStockLie : LieGroup 𝓘(ℝ,Dₛ) ∞ Gₛ := standardCircleProductLieGroup (Fin n)
local notation "IM" => 𝓘(ℝ,E)

variable (ψ : SmoothAction (CircleProductModel (Fin n)) (Fin n→Circle) E M)
  (Ω : SymplecticForm E M) (p : M)
local notation "H" => (ψ.stabilizer p)
local notation "P" => fullRealLineSpace (actualTorusClosedLift (H))
local notation "O" => (actualMarkedOrbitJet ψ p)
local notation "β" => (actualOriginalMomentBilinear Ω.form p)

section AlongMarked
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq (I⊕J)]
variable (b : Basis (I⊕J) ℤ (Fin n→ℤ))
  (hLeft : range (actualOriginalStockLeftMark b)⊆(ψ.stabilizer p:Set (Fin n→Circle)))
  (S : ActualFullNativeSymplecticSliceData ψ Ω p)
local notation "L" => (I→Circle)
local notation "Dₗ" => CircleProductModel I
local instance leftStockAtlas : ChartedSpace Dₗ L := standardCircleProductChartedSpace I
local instance leftStockLie : LieGroup 𝓘(ℝ,Dₗ) ∞ L := standardCircleProductLieGroup I
local notation "ℓ" => actualNativeFullLinePhaseInclusion H b hLeft

omit [CompleteSpace E] [T2Space M] [PreconnectedSpace M] in
/-- Restriction along the actual stock phase block is native smooth
as an operator because the full stabilizer derivatives are the
unchanged original derivatives. This never declares a smooth
structure on the possible disconnected full H. -/
theorem actualFullNativeSliceRep_along_stockPhase_smooth :
    ContMDiff 𝓘(ℝ,Dₗ) 𝓘(ℝ,S.W→L[ℝ]S.W) ∞
      (fun a:L↦(actualFullNativeSliceRep ψ Ω p S (ℓ a)).toContinuousLinearMap) := by
  let φ := actualOriginalStockMarkedLeftAction b ψ
  have hFix (a:L) : φ.action a p=p := hLeft (mem_range_self a)
  have hOp (a:L) : (fixedTangentRepresentation φ p hFix a).toContinuousLinearMap=
      (stabilizerRepresentation ψ p (ℓ a)).toContinuousLinearMap :=
    (fixedTangentRepresentation_actual φ p hFix a).trans
      (stabilizerRepresentation_actual ψ p (ℓ a)).symm
  have hW (a:L)(w:S.W) : fixedTangentRepresentation φ p hFix a w.val∈S.W := by
    change (fixedTangentRepresentation φ p hFix a).toContinuousLinearMap w.val∈S.W
    rw [hOp]
    exact S.slice_invariant (ℓ a) w
  have he : (fun a:L↦(actualFullNativeSliceRep ψ Ω p S (ℓ a)).toContinuousLinearMap)=
      fun a:L↦(actualMarkedOriginalSliceRepresentation φ p hFix S.W hW a).toContinuousLinearMap := by
    funext a
    apply ContinuousLinearMap.ext
    intro w
    apply Subtype.ext
    exact (congrArg (fun T : E→L[ℝ]E↦T w.val) (hOp a)).symm
  rw [he]
  exact actualMarkedOriginalSliceOperator_contMDiff φ p hFix S.W hW

end AlongMarked

/-- In a true compact connected effective symplectic toric original
stock action, the FULL original stabilizer is connected. The proof
uses its actual native compact operator representation and its
actual symplectic slice; first a smaller stock phase block is
built from the true lattice and then proved to exhaust H. No
pointwise freeness, real period basis, Lie atlas on H, native
rank, or full stabilizer connectedness is assumed. -/
theorem exists_actualOriginalStockFullPhaseFrame
    (μ : M→(CircleProductModel (Fin n))→L[ℝ]ℝ) (hμ : IsMomentMap ψ Ω μ)
    (hs : ψ.IsSymplectic Ω) (hdim : finrank ℝ E=2*n)
    (hEff : ∀ g : Gₛ,(∀ x : M,ψ.action g x=x)→g=1) :
    ∃ (k d : ℕ) (J : Type) (_j : Fintype J) (_dq : DecidableEq (Fin k⊕J))
      (b : Basis (Fin k⊕J) ℤ (Fin n→ℤ))
      (hLeft : range (actualOriginalStockLeftMark b)⊆(H:Set Gₛ))
      (S : ActualFullNativeSymplecticSliceData ψ Ω p)
      (frame : S.W≃L[ℝ](Fin d→ℂ)) (χ : H→*(Fin d→Circle)),
      stockLeftColumnSpan b=P ∧ d=k ∧
      range (actualOriginalStockLeftMark b)=(H:Set Gₛ) ∧ Injective χ ∧
      (∀ w z : S.W,actualStandardSlicePair (frame w) (frame z)=β w.val z.val) ∧
      (∀ (h:H)(w:S.W)(i:Fin d),
        frame (actualFullNativeSliceRep ψ Ω p S h w) i=(χ h i:ℂ)*frame w i) ∧
      (letI := standardCircleProductChartedSpace (Fin k)
       ∀ i:Fin d,ContMDiff 𝓘(ℝ,CircleProductModel (Fin k)) 𝓘(ℝ,ℂ) ∞
         (fun a:Fin k→Circle↦(χ (actualNativeFullLinePhaseInclusion H b hLeft a) i:ℂ))) ∧
      IsConnected (H:Set Gₛ) := by
  classical
  letI := actualStabilizer_compact ψ p
  have hClosed : IsClosed (H:Set Gₛ) :=
    isClosed_eq (ψ.smooth.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
  obtain ⟨k,J,b,jF,jD,hP,hRank,hLeft⟩ := exists_actualFullLineMarkedPhase H hClosed
  letI := jF
  letI := jD
  letI := standardCircleProductChartedSpace (Fin k)
  let ℓ := actualNativeFullLinePhaseInclusion H b hLeft
  obtain ⟨S⟩ := exists_actualFullNativeSymplecticSlice ψ Ω p μ hμ hs
  let ρ := actualFullNativeSliceRep ψ Ω p S
  have hρ := actualFullNativeSliceRep_continuous ψ Ω p S
  let B := (β).restrict S.W
  have ha : B.IsAlt := fun w↦actualOriginalMomentBilinear_alt Ω.form p w.val
  have hn : B.Nondegenerate := S.nondegenerate
  have hB := actualFullNativeSliceRep_preserves ψ Ω p S hs
  let V := NativeHermitianModel (actualMarkedHaarHermitianData ρ hρ B ha hn)
  let F := actualFullPhaseCharacterProduct ρ hρ B ha hn hB
  have hI := actualFullPhaseCharacterProduct_injective ρ hρ B ha hn hB
    (actualFullNativeSliceRep_faithful ψ Ω p S hEff)
  let L₀ : (Fin n→ℝ)≃ₗ[ℝ]Dₛ := LinearEquiv.ofBijective
    (actualStockPeriodExponentialJet (K:=Fin n)).toLinearMap actualStockPeriodExponentialJet_bijective
  have hD : finrank ℝ E=2*finrank ℝ Dₛ := by
    rw [hdim,←L₀.finrank_eq]
    simp
  have hK : k=finrank ℝ (O).toLinearMap.ker :=
    hRank.trans (actualOriginalStockStabilizerKernelEquiv ψ p).finrank_eq
  have hW : finrank ℝ S.W=2*k :=
    (actualFullNativeSlice_toric_dimension ψ Ω p S hD).trans (congrArg (fun d : ℕ↦2*d) hK.symm)
  have hV : finrank ℂ V=k := actualMarkedUnitarySlice_complex_dimension ρ hρ B ha hn k hW
  have hSC (i:Fin (finrank ℂ V)) : ContMDiff 𝓘(ℝ,CircleProductModel (Fin k))
      𝓘(ℝ,ℂ) ∞ (fun a:Fin k→Circle↦(F (ℓ a) i:ℂ)) :=
    actualFullPhaseCharacter_smooth_along ρ hρ B ha hn hB ℓ
      (actualFullNativeSliceRep_along_stockPhase_smooth ψ Ω p b hLeft S) i
  have hCard : Fintype.card (Fin k)=Fintype.card (Fin (finrank ℂ V)) := by simpa using hV.symm
  have hFull := actualFaithfulFullMark_surjective F ℓ hI
    (actualNativeFullLinePhaseInclusion_injective H b hLeft) hCard hSC
  have hRange : range (actualOriginalStockLeftMark b)=(H:Set Gₛ) := by
    refine subset_antisymm hLeft ?_
    intro z hz
    obtain ⟨a,ha⟩ := hFull (⟨z,hz⟩:↥H)
    exact ⟨a,congrArg Subtype.val ha⟩
  have hc := isConnected_range (actualOriginalStockLeftMark_smooth b).continuous
  refine ⟨k,finrank ℂ V,J,jF,jD,b,hLeft,S,
    actualFullPhaseOriginalFrame ρ hρ B ha hn hB,F,hP,hV,hRange,hI,?_,?_,hSC,hRange ▸ hc⟩
  · exact actualFullPhaseOriginalFrame_form ρ hρ B ha hn hB
  · exact actualFullPhaseOriginalFrame_action ρ hρ B ha hn hB

/-- Actual connectedness of the FULL stabilizer in the original
effective compact toric action, including the a priori possibly
disconnected finite components. -/
theorem actualOriginalStockFullStabilizer_connected
    (μ : M→(CircleProductModel (Fin n))→L[ℝ]ℝ) (hμ : IsMomentMap ψ Ω μ)
    (hs : ψ.IsSymplectic Ω) (hdim : finrank ℝ E=2*n)
    (hEff : ∀ g : Gₛ,(∀ x : M,ψ.action g x=x)→g=1) :
    IsConnected (H:Set Gₛ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc⟩ :=
    exists_actualOriginalStockFullPhaseFrame ψ Ω p μ hμ hs hdim hEff
  exact hc

end CannasHarness.Chapter28ActualOriginalStockFullStabilizerConnected
