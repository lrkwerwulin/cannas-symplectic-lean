import CannasHarness.Chapter30ActualAffineVolumePolynomialAt
import CannasHarness.Chapter30ActualIntegrateFiniteDegreePolynomial
import CannasHarness.Chapter30ActualOriginalPrescribedConnectionVolume

/-! Cannas §30.3 p203:b005, genuine moving reductions. The
bound is at most n−1, not exact degree without a nonzero top
coefficient. Coefficients integrate the same actual native
normalized affine tensor from the prescribed curvature. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 90000
noncomputable section
open Set Function Topology Manifold MeasureTheory Polynomial
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeVolume Ch30ActualTopWedge Ch30FiniteCoverVolume
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open CannasHarness.Chapter29StandardCircleProductManifold

section Integral
variable {m : ℕ} {B : Type*} [TopologicalSpace B]
  [ChartedSpace (RealCoordinates (2*m)) B] [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ B]
  [MeasurableSpace B] [BorelSpace B] [CompactSpace B]
local notation "EB" => RealCoordinates (2*m)
local notation "Ppt" => actualNativeAffineNormalizedVolumePolynomialAt

/-- Genuine compact reference integral, with each coefficient equal
to the integral of the literal normalized top tensor coefficient.
At flat curvature this is the actual reference mass as a constant. -/
theorem exists_actual_native_signed_normalized_affine_volume_polynomial
    (w : SymplecticForm EB B) (η : LiouvilleMeasure w) (β : Form EB B 2)
    {r : ℝ} (hr : 0<r) (hA : ∀ t : ℝ,|t|<r → (w.form-t • β).IsSymplectic) :
    ∃ p : Polynomial ℝ, p.natDegree≤m ∧
      (∀ k : ℕ,Integrable (fun q=>(Ppt w β q).coeff k) η.measure ∧
        p.coeff k=∫ q,(Ppt w β q).coeff k ∂η.measure) ∧
      (β=0 → p=Polynomial.C ((η.measure univ).toReal)) ∧
      ∀ (t : ℝ) (ht : |t|<r),
        p.eval t=actualOrientedTopIntegral w η (actualOriginalSmoothSymplecticVolume
          (⟨w.form-t • β,hA t ht⟩ : SymplecticForm EB B)) := by
  obtain ⟨τ,hi,ht⟩ := exists_actual_native_distinct_samples_in_small_clock (m:=m) r hr
  let f := Ppt w β
  have hInt (i : Fin (m+1)) : Integrable (fun q=>(f q).eval (τ i)) η.measure := by
    let A : SymplecticForm EB B := ⟨w.form-τ i • β,hA (τ i) (ht i)⟩
    have hEq : (fun q=>(f q).eval (τ i)) =
        actualOrientedTopRatio w (actualOriginalSmoothSymplecticVolume A) :=
      funext fun q=>actual_native_affine_top_point_polynomial_eval w β q (τ i) (hA (τ i) (ht i))
    rw [hEq]
    exact actual_oriented_top_integrable w η _ (actual_original_symplectic_volume_smooth A)
  have hP := actual_native_integrate_degree_limited_sampled η.measure τ hi f
    (actual_native_affine_top_point_polynomial_degree w β) hInt
  let p := actualNativeIntegratedClockPolynomial η.measure τ f
  change p.natDegree≤m ∧ _ ∧ _ at hP
  refine ⟨p,hP.1,hP.2.2,?_,?_⟩
  · intro hβ
    apply Polynomial.funext
    intro t
    rw [(hP.2.1 t).2,Polynomial.eval_C]
    change (∫ q,(Ppt w β q).eval t ∂η.measure) = _
    rw [hβ]
    simp [actual_native_zero_curvature_top_point_polynomial,measureReal_def]
  · intro t ht'
    rw [(hP.2.1 t).2]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q=>actual_native_affine_top_point_polynomial_eval
      w β q t (hA t ht')

#print axioms exists_actual_native_signed_normalized_affine_volume_polynomial
end Integral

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
local instance actualNativeOriginalVolumePolynomialCharts : ChartedSpace D G := standardCircleProductChartedSpace K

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

private theorem rank_one_reduced_half_dimension_calibration :
    actualFreeReducedHalfDimension K n=n-1 := by
  simp [actualFreeReducedHalfDimension,CircleProductModel,Module.finrank_pi_fintype,
    Fintype.card_unique]

/-- The polynomial agrees with the actual original reduced Liouville
mass on all nearby levels, not just an artificial common base.
No exact top degree is postulated. If the actual prescribed curvature
is zero, the resulting polynomial is literally constant. -/
theorem exists_actual_original_rank_one_prescribed_reduced_volume_polynomial (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
    let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      (∀ p : L,Form.eval₁ α p
        ((show ℝ→L[ℝ]EL from mfderiv IR IL (fun t : ℝ=>(Act).action (actualBookCircleExp t) p) 0) 1)=1) →
      ∃ β : Form EF Q 2,Form.exteriorDerivative α=Form.pullback π β ∧
        ∃ (C0 : CFlow) (ε : ℝ) (p : Polynomial ℝ), 0<ε ∧ ε<C0.bump.rIn ∧ p.natDegree≤n-1 ∧
          (β=0 → p=Polynomial.C ((η0.measure univ).toReal)) ∧
          (∀ k : ℕ, Integrable (fun q=>(actualNativeAffineNormalizedVolumePolynomialAt W0 β q).coeff k)
              η0.measure ∧
            p.coeff k=∫ q,(actualNativeAffineNormalizedVolumePolynomialAt W0 β q).coeff k ∂η0.measure) ∧
          ∀ (t : Clock(C0)), |t.val|<ε →
            let a := level(t.val)
            letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C0,t) freeAt(C0,t)
            letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C0,t) freeAt(C0,t)
            letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := borel _
            letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := ⟨rfl⟩
            let ηt := actualFreeOriginalReducedLiouville hμ a hω rankAt(C0,t) freeAt(C0,t)
            p.eval t.val=(ηt.measure univ).toReal := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : CompactSpace Q := actual_rank_one_original_reference_base_compact hμ c
    (hP.isCompact_preimage (isCompact_singleton (x:=c)))
  let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
  let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
  dsimp only
  intro α hα hI hN
  obtain ⟨β,_hβs,_hβc,hβ,_hChern,C0,ε,hε,hεC,hvol⟩ :=
    exists_actual_original_rank_one_prescribed_connection_reduced_volume hμ c hω hFree hP α hα hI hN
  have hA (t : ℝ) (ht : |t|<ε) : (W0.form-t • β).IsSymplectic := by
    let s : Clock(C0) := ⟨t,abs_lt.mp (ht.trans hεC)⟩
    obtain ⟨hB,_F,_hF,_hIntegral⟩ := hvol s ht
    exact hB
  obtain ⟨p,hD,hCoeff,hFlat,hPVol⟩ :=
    exists_actual_native_signed_normalized_affine_volume_polynomial W0 η0 β hε hA
  refine ⟨β,hβ,C0,ε,p,hε,hεC,?_ ,hFlat,hCoeff,?_⟩
  · exact hD.trans_eq (rank_one_reduced_half_dimension_calibration (K:=K) (n:=n))
  · intro t ht
    obtain ⟨hB,_F,_hF,he⟩ := hvol t ht
    exact (hPVol t.val ht).trans he.symm

#print axioms exists_actual_original_rank_one_prescribed_reduced_volume_polynomial
end CannasHarness.Smooth.Ch30ActualBasicBand
