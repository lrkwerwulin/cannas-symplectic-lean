import CannasHarness.Chapter30ActualChernConnectionChoiceExact
import CannasHarness.Chapter30ActualReferenceAffineCurvatureChoiceMoser
import CannasHarness.Chapter30ActualOriginalArbitraryDimensionalReducedVolume

/-! Cannas §30.3 p203:b004 for the curvature of ANY prescribed
genuine smooth invariant period-one connection on the original
proper free reference principal circle bundle. No assertion that
distinct curvature forms equal each other. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 90000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeVolume Ch30ActualTopWedge Ch30FiniteCoverVolume
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open CannasHarness.Chapter29StandardCircleProductManifold

section Sign
variable {m : ℕ} {Q₁ : Type*}
  [TopologicalSpace Q₁] [ChartedSpace (RealCoordinates (2*m)) Q₁]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ Q₁]
local notation "E₁" => RealCoordinates (2*m)

/-- Compare the exact original orientation itself to the literal
affine family at zero, using its whole connected small interval. -/
theorem actual_native_affine_curvature_orientation_on_small_clock
    (w : SymplecticForm E₁ Q₁) (β : Form E₁ Q₁ 2) {ε : ℝ} (hε : 0<ε)
    (hS : ∀ t : ℝ, |t|<ε → (w.form-t • β).IsSymplectic)
    (t : ℝ) (ht : |t|<ε) (q : Q₁) :
    0<actualOrientedTopRatio w
      (actualOriginalSmoothSymplecticVolume (⟨w.form-t • β,hS t ht⟩ : SymplecticForm E₁ Q₁)) q := by
  let J := Ioo (-ε) ε
  let a : J := ⟨0,⟨neg_lt_zero.mpr hε,hε⟩⟩
  let b : J := ⟨t,abs_lt.mp ht⟩
  let F (s : J) : SymplecticForm E₁ Q₁ :=
    ⟨w.form-s.val • β,hS s.val (abs_lt.mpr s.property)⟩
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have h₀ : F a=w := by
    have he (A B : SymplecticForm E₁ Q₁) (h : A.form=B.form) : A=B := by
      cases A
      cases B
      congr
    apply he
    change w.form-(0:ℝ) • β=w.form
    simp
  have hAt (v : Fin 2→E₁) : Continuous (fun s : J => (F s).form q v) := by
    change Continuous (fun s : J => w.form q v-s.val * β q v)
    exact continuous_const.sub (continuous_subtype_val.mul continuous_const)
  have hz : 0<actualOrientedTopRatio w (actualOriginalSmoothSymplecticVolume (F a)) q := by
    rw [h₀,actual_oriented_top_ratio_reference]
    exact zero_lt_one
  exact actual_native_positive_orientation_of_connected_eval_family w F q hAt a hz b

#print axioms actual_native_affine_curvature_orientation_on_small_clock
end Sign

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
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,EF)
local instance actualNativeOriginalPrescribedConnectionCharts : ChartedSpace D G := standardCircleProductChartedSpace K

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
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

variable [SecondCountableTopology M]

/-- The supplied connection is on the true original level and
normalized by exactly the period-one generator. The literal descended
curvature is constructed for that connection. No supplied reference
regularity, curvature, exact primitive or change-of-level Moser map. -/
theorem exists_actual_original_rank_one_prescribed_connection_reduced_volume (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    letI : T2Space Q := actual_free_original_quotient_t2 hμ c
    letI : CompactSpace Q := actual_rank_one_original_reference_base_compact hμ c
      (hP.isCompact_preimage (isCompact_singleton (x:=c)))
    let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
    let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      (∀ p : L,Form.eval₁ α p
        ((show ℝ→L[ℝ]EL from mfderiv IR IL (fun t : ℝ=>(Act).action (actualBookCircleExp t) p) 0) 1)=1) →
      ∃ (β : Form EF Q 2) (hβs : β.IsSmooth) (hβc : β.IsClosed),
        Form.exteriorDerivative α=Form.pullback π β ∧
        bookNativeIntegralCechComparison (E:=EF) (Atlas).chern=bookNativeNegativeCurvatureClass β hβs hβc ∧
        ∃ (C : CFlow) (ε : ℝ), 0<ε ∧ ε<C.bump.rIn ∧
          ∀ (t : Clock(C)), |t.val|<ε →
            let a := level(t.val)
            letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
            letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
            letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := borel _
            letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := ⟨rfl⟩
            let Wt := actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)
            let ηt := actualFreeOriginalReducedLiouville hμ a hω rankAt(C,t) freeAt(C,t)
            let e := actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c rOK hFree C t
            ∃ hB : (W0.form-t.val • β).IsSymplectic,
              let B : SymplecticForm EF Q := ⟨W0.form-t.val • β,hB⟩
              ∃ Ξ : Q ≃ₘ⟮IF,IF⟯ Q, IsSymplectomorphism B Wt (Ξ.trans e) ∧
                (ηt.measure univ).toReal =
                  actualOrientedTopIntegral W0 η0 (actualOriginalSmoothSymplecticVolume B) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : T2Space Q := actual_free_original_quotient_t2 hμ c
  letI : CompactSpace Q := actual_rank_one_original_reference_base_compact hμ c
    (hP.isCompact_preimage (isCompact_singleton (x:=c)))
  let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
  let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
  dsimp only
  intro α hα hI hN
  obtain ⟨C,K0,ε₀,hε₀,hr,hV⟩ :=
    exists_actual_original_rank_one_reduced_affine_power_volume hμ c hω hFree hP
  obtain ⟨β,hβs,hβc,hPB,hCB,θ,hθ,hC⟩ :=
    actual_native_stock_connection_choice_exact_curvature Atlas
      K0.beta K0.beta_smooth K0.beta_closed K0.canonical_chern_eq_negative α hα hI hN
  obtain ⟨ε₁,hε₁,_hr₁,hAff⟩ := exists_actual_native_curvature_choice_affine_moser W0 K0.beta β
    hβs hβc θ hθ hC
  have hStable (t : ℝ) (ht : |t|<ε₁) : (W0.form-t • β).IsSymplectic := by
    obtain ⟨_,h,_,_⟩ := hAff t ht
    exact h
  let ε := min ε₀ ε₁
  refine ⟨β,hβs,hβc,hPB,hCB,C,ε,lt_min hε₀ hε₁,(min_le_left _ _).trans_lt hr,?_⟩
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
  obtain ⟨hA,Ψ,hΨ,_⟩ := hV t (ht.trans_le (min_le_left _ _))
  have ht₁ : |t.val|<ε₁ := ht.trans_le (min_le_right _ _)
  obtain ⟨_,hB,f,hf⟩ := hAff t.val ht₁
  let B : SymplecticForm EF Q := ⟨W0.form-t.val • β,hB⟩
  let A : SymplecticForm EF Q := ⟨W0.form-t.val • K0.beta,hA⟩
  let Ξ := f.trans Ψ
  have hT : IsSymplectomorphism B Wt (Ξ.trans e) := by
    let U := Ψ.trans e
    change Form.pullback ((U:Q→N) ∘ (f:Q→Q)) Wt.form=B.form
    rw [actual_native_cover_form_pullback_comp f U f.contMDiff U.contMDiff Wt.form,
      show Form.pullback U Wt.form=A.form from hΨ]
    exact hf
  have hBpos (q : Q) : 0≤actualOrientedTopRatio W0 (actualOriginalSmoothSymplecticVolume B) q :=
    (actual_native_affine_curvature_orientation_on_small_clock W0 β hε₁ hStable t.val ht₁ q).le
  let ηB := actualNativeReweightedLiouville W0 B η0
  have hMap := actual_original_symplectomorphism_liouville_map_eq B Wt ηB ηt (Ξ.trans e) hT
  have hMass : ηt.measure univ=ηB.measure univ := by
    rw [←hMap,Measure.map_apply (Ξ.trans e).continuous.measurable MeasurableSet.univ,preimage_univ]
  refine ⟨hB,Ξ,hT,?_⟩
  rw [hMass]
  exact actual_reweighted_liouville_total_mass_signed W0 B η0 hBpos

#print axioms exists_actual_original_rank_one_prescribed_connection_reduced_volume
end CannasHarness.Smooth.Ch30ActualBasicBand
