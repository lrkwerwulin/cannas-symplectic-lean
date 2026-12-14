import CannasHarness.Chapter30ActualSignedClockPencilUniform
import CannasHarness.Chapter30ActualOriginalRankOneFullSignedPrimitive

/-! For the original proper/free stock-circle Hamiltonian action,
the same signed model and transverse pullback have a genuine
uniformly nondegenerate exact pencil at the total-space level.
No positively-dimensional or nonempty reference level is added. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open Ch30ActualBasicBand Ch30ActualReferenceTopFrame Ch30LiteralLiouville Ch30FiniteCoverVolume Ch30ActualJointPencil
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
local notation "IL" => 𝓘(ℝ,EL)
local instance actualFullSignedPencilRankOneCharts : ChartedSpace D G := standardCircleProductChartedSpace K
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
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "Band(" C ")" => L×Clock(C)
local notation:max "Base(" C ")" => Q×Clock(C)

/-- Uniform true native ambient pencil, with the original Γ, true
curvature and signed exact generator, and both literal endpoints.
No clock or equivariant symplectic flow is a premise or conclusion. -/
theorem exists_actual_original_rank_one_full_signed_clock_pencil (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      BookNativePeriodOneAlphaNormalized Act α →
      ∃ (C : CFlow) (β : Form EF Q 2) (Γ : Form (EF×ℝ) (Base(C)) 2) (ε : ℝ),
        letI : ChartedSpace (EL×ℝ) (Band(C)) := prodChartedSpace EL L ℝ (Clock(C))
        let U := actualRankOneOriginalRawFlowTube hμ c rOK C
        let W := (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form
        let σ := actualNativeSignedClockModel C.bump.rIn π W α
        let lam := actualNativeFullSignedClockPrimitive (F:=EL) π Γ
        let P := actualNativeSignedClockPencil π W α Γ
        0<ε ∧ ε<C.bump.rIn ∧ β.IsSmooth ∧ β.IsClosed ∧ Form.exteriorDerivative α=Form.pullback (E:=EL) π β ∧
          lam.IsSmooth ∧
          (∀ z : L,lam (z,bookNativeBandZero C.bump.rIn C.bump.rIn_pos)=0) ∧
          (∀ x : Band(C),Form.eval₁ lam x
            (actualNativeStockBandOrbitJet (F:=EL×ℝ) (actualNativeStockClockAction Act C.bump.rIn) x)=0) ∧
          (∀ g : Circle, Form.pullback ((actualNativeStockClockAction Act C.bump.rIn).action g) lam=lam) ∧
          (∀ s, P s=σ+s • Form.exteriorDerivative lam) ∧
          P 0=σ ∧ P 1=Form.pullback (E:=EL×ℝ) U.map w.form ∧
          ∀ s∈Icc (-1:ℝ) 2,∀ x : Band(C),|x.2.val|<ε → actualNativeTwoAtNondegenerate (P s) x := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI : CompactSpace Q := actual_rank_one_original_reference_base_compact hμ c
    (hP.isCompact_preimage (isCompact_singleton (x:=c)))
  intro α hα hI hN
  obtain ⟨C,β,Γ,hβS,hβC,hβ,hΓS,_hΓC,hΓ,hΓ0,hLamS,hLamE,hLam0,hLamX,hLamI⟩ :=
    exists_actual_original_rank_one_full_signed_primitive hμ c hω hFree hP α hα hI hN
  let r := C.bump.rIn
  let U := actualRankOneOriginalRawFlowTube hμ c rOK C
  let W := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
  let σ := actualNativeSignedClockModel r π W.form α
  let A := Atlas
  have hp := A.projectionSmooth
  have hπInv : ∀ g z,π ((Act).action g z)=π z := fun g z=>
    actual_original_free_level_action_class hμ c ((fun _ : K=>g),z)
  let b := (EuclideanSpace.basisFun (Fin (2*actualFreeReducedHalfDimension K n)) ℝ).toBasis
  obtain ⟨ε,hε,hr,hND⟩ := exists_actual_signed_clock_pencil_uniform_nd C.bump.rIn_pos A hπInv
    (actual_rank_one_reference_level_finrank hμ c rOK hω hFree) b W β hβS α hα hβ hN Γ hΓS hΓ0
  let P := actualNativeSignedClockPencil π W.form α Γ
  have hStart : P 0=σ := actual_native_signed_clock_pencil_zero π W.form α Γ
  have hEnd : P 1=Form.pullback (E:=EL×ℝ) U.map w.form :=
    actual_native_signed_clock_pencil_symplectic_endpoint_formula π hp W.form α Γ U.map w.form hΓ
  have hPencil (s : ℝ) : P s=σ+s • Form.exteriorDerivative (actualNativeFullSignedClockPrimitive (F:=EL) π Γ) := by
    change _=σ+s • _
    rw [hLamE]
    change σ+s • Form.pullback (E:=EL×ℝ) (actualNativeStockClockProjection π r)
      (Γ-Form.pullback (E:=EF×ℝ) (Prod.fst:Base(C)→Q) W.form)=_
    rw [actual_native_signed_model_pullback_sub,hΓ,actualNativeBandBasicCoupling,
      ←actual_native_cover_form_pullback_comp (actualNativeStockClockProjection π r)
        (Prod.fst : Base(C)→Q) (actual_native_stock_clock_projection_smooth hp r)
        (actual_native_stock_clock_first_smooth r),
      show (Prod.fst : Base(C)→Q) ∘ actualNativeStockClockProjection π r=
        (fun x : Band(C)=>π x.1) from rfl]
    unfold σ actualNativeSignedClockModel
    congr 1
    congr 1
    abel
  exact ⟨C,β,Γ,ε,hε,hr,hβS,hβC,hβ,hLamS,hLam0,hLamX,hLamI,hPencil,hStart,hEnd,hND⟩

#print axioms exists_actual_original_rank_one_full_signed_clock_pencil
end CannasHarness.Smooth.Ch30ActualFullSignedBand
