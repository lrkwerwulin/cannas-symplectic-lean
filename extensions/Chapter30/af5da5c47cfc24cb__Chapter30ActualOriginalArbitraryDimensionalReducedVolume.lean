import CannasHarness.Chapter30ActualNormalizedPencilOrientation
import CannasHarness.Chapter30ActualOriginalClockOrientation
import CannasHarness.Chapter30ActualOriginalUniformReducedPencil
import CannasHarness.Chapter30ActualBufferedNativeMoserTransport
import CannasHarness.Chapter30ActualFreeOriginalReducedLiouville

/-! Cannas §30.3 p203:b004 in every ambient dimension at an
actual proper free circle reference. The new internal Moser
map compares the actual affine-curvature form to e_t* omega_t,
where e_t remains the original transverse-flow identification. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30ActualJointPencil Ch30NativeVolume Ch30ActualTopWedge Ch30ActualCompactMoser Ch30FiniteCoverVolume
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K] {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension K n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IF" => 𝓘(ℝ,EF)
local instance actualNativeOriginalGeneralReducedVolumeCharts : ChartedSpace D G := standardCircleProductChartedSpace K

variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c rOK hω hFree
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation "Curv" => BookNativeStockWeightedReferenceCurvature Atlas
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "Band(" C ")" => L×Clock(C)
local notation:max "BaseBand(" C ")" => Q×Clock(C)
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

variable [SecondCountableTopology M]

/-- Literal fixed-level volume equality on a true small clock
in arbitrary dimension, using the same actual normalized period-one
curvature β and the original Q. The inner Moser diffeomorphism is
constructed, not identified with the already fixed e_t. -/
theorem exists_actual_original_rank_one_reduced_affine_power_volume (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
    let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
    ∃ (C : CFlow) (K0 : Curv) (ε : ℝ), 0<ε ∧ ε<C.bump.rIn ∧
      ∀ (t : Clock(C)), |t.val|<ε →
        let a := level(t.val)
        letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
        letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
        letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := borel _
        letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := ⟨rfl⟩
        let Wt := actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)
        let ηt := actualFreeOriginalReducedLiouville hμ a hω rankAt(C,t) freeAt(C,t)
        let e := actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c rOK hFree C t
        ∃ hA : (W0.form-t.val • K0.beta).IsSymplectic,
          let A : SymplecticForm EF Q := ⟨W0.form-t.val • K0.beta,hA⟩
          ∃ Ψ : Q ≃ₘ⟮IF,IF⟯ Q, IsSymplectomorphism A Wt (Ψ.trans e) ∧
            (ηt.measure univ).toReal =
              actualOrientedTopIntegral W0 η0 (actualOriginalSmoothSymplecticVolume A) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : T2Space Q := actual_free_original_quotient_t2 hμ c
  letI : CompactSpace Q := actual_rank_one_original_reference_base_compact hμ c
    (hP.isCompact_preimage (isCompact_singleton (x:=c)))
  let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
  let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
  obtain ⟨C,K0,Γ,ε,hε,hr,hΓs,_hΓc,hΓ,hBuf⟩ :=
    exists_actual_rank_one_original_uniform_buffered_reduced_pencil hμ c hω hFree hP
  refine ⟨C,K0,ε,hε,hr,?_⟩
  intro t ht
  let a := level(t.val)
  let N := ActualOriginalLiteralMomentOrbitSpace μ hμ a
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
  letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  letI : CompactSpace N := actual_rank_one_original_reference_base_compact hμ a
    (hP.isCompact_preimage (isCompact_singleton (x:=a)))
  let Wt := actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)
  let ηt := actualFreeOriginalReducedLiouville hμ a hω rankAt(C,t) freeAt(C,t)
  let e := actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c rOK hFree C t
  let θ := actualNativeClosedClockPrimitive t Γ
  let P := fun s : ℝ => actualNativeClockRelativePencil W0.form K0.beta Γ s t
  obtain ⟨hθ,hPs,hTime⟩ := hBuf t ht
  have hPz : P 0=W0.form-t.val • K0.beta :=
    actual_native_clock_pencil_zero W0.form K0.beta Γ t
  have hΓt := actual_rank_one_original_fixed_clock_reduced_form hμ c rOK hω hFree C t K0 Γ hΓ
  have hPo : P 1=Form.pullback e Wt.form := by
    rw [show P 1=Form.pullback (E:=EF) (actualNativeClockSection t) Γ-t.val • K0.beta from
        actual_native_clock_pencil_one W0.form K0.beta Γ t,hΓt]
    abel
  have hA : (W0.form-t.val • K0.beta).IsSymplectic :=
    hPz ▸ hPs 0 ⟨by norm_num,by norm_num⟩
  let A : SymplecticForm EF Q := ⟨W0.form-t.val • K0.beta,hA⟩
  have hJoint (p : Q) := actual_native_clock_relative_pencil_internal_smooth W0.form K0.beta
    W0.isSymplectic.1 K0.beta_smooth Γ hΓs p t
  have hND (s : ℝ) (hs : s∈Icc (-1:ℝ) 2) (q : Q) :
      CannasHarness.Chapter28ActualNativeComparisonPencilWindow.actualNativeComparisonPointRadicalZero (P s) q :=
    (hPs s hs).2.2 q
  obtain ⟨Ψ,hΨ⟩ := exists_actual_buffered_native_moser_diffeomorphism P θ hθ hJoint hND
    (fun s _ q=>hTime s q)
  have hG : IsSymplectomorphism A Wt (Ψ.trans e) := by
    change Form.pullback ((e : Q→N) ∘ (Ψ : Q→Q)) Wt.form=A.form
    rw [actual_native_cover_form_pullback_comp Ψ e Ψ.contMDiff e.contMDiff Wt.form,←hPo,hΨ]
    exact hPz
  let J := Icc (0:ℝ) 1
  let F (s : J) : SymplecticForm EF Q := ⟨P s.val,hPs s.val ⟨by linarith [s.2.1],by linarith [s.2.2]⟩⟩
  let s₀ : J := ⟨0,⟨le_rfl,by norm_num⟩⟩
  let s₁ : J := ⟨1,⟨by norm_num,le_rfl⟩⟩
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hA₀ : F s₀=A := by
    have H (w v : SymplecticForm EF Q) (h : w.form=v.form) : w=v := by
      cases w
      cases v
      congr
    exact H _ _ hPz
  have hNormal₁ :
      Form.pullback e (actualOriginalSmoothSymplecticVolume Wt)=actualOriginalSmoothSymplecticVolume (F s₁) :=
    actual_native_normalized_symplectic_volume_pullback_of_two_form (F s₁) Wt e hPo.symm
  have hAt (q : Q) (v : Fin 2→EF) : Continuous (fun s : J => (F s).form q v) := by
    change Continuous (fun s : J => (W0.form-t.val • K0.beta) q v +
      s.val * (Form.pullback (E:=EF) (actualNativeClockSection t) Γ-W0.form) q v)
    exact continuous_const.add (continuous_subtype_val.mul continuous_const)
  have hApos (q : Q) : 0≤actualOrientedTopRatio W0 (actualOriginalSmoothSymplecticVolume A) q := by
    rw [←hA₀]
    have h := actual_rank_one_original_clock_transported_orientation hμ c hω hFree C K0 Γ hΓs hΓ t q
    change 0<actualOrientedTopRatio W0 (Form.pullback e (actualOriginalSmoothSymplecticVolume Wt)) q at h
    rw [hNormal₁] at h
    exact (actual_native_positive_orientation_of_connected_eval_family W0 F q (hAt q) s₁ h s₀).le
  let ηA := actualNativeReweightedLiouville W0 A η0
  have hμmap := actual_original_symplectomorphism_liouville_map_eq A Wt ηA ηt (Ψ.trans e) hG
  have hMass : ηt.measure univ=ηA.measure univ := by
    rw [←hμmap,Measure.map_apply (Ψ.trans e).continuous.measurable MeasurableSet.univ,preimage_univ]
  refine ⟨hA,Ψ,hG,?_⟩
  rw [hMass]
  exact actual_reweighted_liouville_total_mass_signed W0 A η0 hApos

#print axioms exists_actual_original_rank_one_reduced_affine_power_volume
end CannasHarness.Smooth.Ch30ActualBasicBand
