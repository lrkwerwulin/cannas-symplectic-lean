import CannasHarness.Chapter30ActualNativeSignedBandModel
import CannasHarness.Chapter30ActualOriginalRankOneFreeRegular

/-! The actual rank-one stock moment band has the exact signed original
comparison with a global basic primitive for ANY prescribed normalized
invariant connection on the same original compact reference level.
This is a genuine precursor to Moser on the total space, not a
reduced-space Moser map or an existence assertion for the final tube. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube Ch30ActualBasicBand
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
local notation "IR" => 𝓘(ℝ,ℝ)
local instance actualFullSignedRankOneCharts : ChartedSpace D G := standardCircleProductChartedSpace K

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

/-- Actual original closed/basic correction and its prescribed sign,
proved on a single sufficient original flow window with no supplied
curvature, joint primitive, scalar nondegeneracy or Moser conjugacy. -/
theorem exists_actual_original_rank_one_full_signed_primitive (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      (∀ p : L,Form.eval₁ α p (actualNativeStockBandOrbitJet (F:=EL) Act p)=1) →
      ∃ (C : CFlow) (β : Form EF Q 2) (Γ : Form (EF×ℝ) (Base(C)) 2),
        letI : ChartedSpace (EL×ℝ) (Band(C)) := prodChartedSpace EL L ℝ (Clock(C))
        let U := actualRankOneOriginalRawFlowTube hμ c rOK C
        let W := (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form
        let σ := actualNativeSignedClockModel C.bump.rIn π W α
        let lam := actualNativeFullSignedClockPrimitive (F:=EL) π Γ
        β.IsSmooth ∧ β.IsClosed ∧ Form.exteriorDerivative α=Form.pullback (E:=EL) π β ∧
          Γ.IsSmooth ∧ Γ.IsClosed ∧
          Form.pullback (E:=EL×ℝ) (actualNativeStockClockProjection π C.bump.rIn) Γ=
            actualNativeBandBasicCoupling C.bump.rIn U.map w.form α ∧
          Form.pullback (E:=EF) (actualNativeClockSection (bookNativeBandZero C.bump.rIn C.bump.rIn_pos)) Γ=W ∧
          lam.IsSmooth ∧ Form.exteriorDerivative lam=Form.pullback (E:=EL×ℝ) U.map w.form-σ ∧
          (∀ z : L,lam (z,bookNativeBandZero C.bump.rIn C.bump.rIn_pos)=0) ∧
          (∀ x : Band(C),Form.eval₁ lam x
            (actualNativeStockBandOrbitJet (F:=EL×ℝ) (actualNativeStockClockAction Act C.bump.rIn) x)=0) ∧
          (∀ g : Circle, Form.pullback ((actualNativeStockClockAction Act C.bump.rIn).action g) lam=lam) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI : T2Space Q := actual_free_original_quotient_t2 hμ c
  letI : CompactSpace Q := actual_rank_one_original_reference_base_compact hμ c
    (hP.isCompact_preimage (isCompact_singleton (x:=c)))
  intro α hα hI hNorm
  obtain ⟨B⟩ := exists_actual_rank_one_original_proper_free_flow_tube hμ c rOK hP hFree
  let C := B.complete
  let r := C.bump.rIn
  let U := actualRankOneOriginalRawFlowTube hμ c rOK C
  let φ := U.map
  let W := (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form
  let t := bookNativeBandZero r C.bump.rIn_pos
  let A := Atlas
  let amb := actualOriginalBasicStockAmbientAction ψ
  let act := actualNativeStockClockAction Act r
  let PAtlas := actualNativeStockClockAtlas A r
  let Ω := actualNativeBandBasicCoupling r φ w.form α
  have hπInv : ∀ g z,π ((Act).action g z)=π z := fun g z=>
    actual_original_free_level_action_class hμ c ((fun _ : K=>g),z)
  obtain ⟨β,hβS,hβC,hβ,_hCh⟩ := book_native_stock_connection_constructs_basic_curvature A α hα hI hNorm
  have hφ := U.map_smooth
  have hEq := actual_rank_one_original_basic_tube_equivariant hμ c rOK C
  have hHam (x : M) (v : ES) : Form.eval₂ w.form x
      (actualNativeStockBandOrbitJet (F:=ES) amb x) v=actualTubeScalarDerivative (E:=ES) ν x v := by
    rw [actual_original_basic_ambient_orbit_jet ψ x]
    exact (actual_rank_one_original_tube_clock_left_hamiltonian hμ c x v).symm
  have hJ := actual_native_stock_equivariant_orbit_jet act amb φ hφ hEq
  have hWA : ∀ g,Form.pullback (amb.action g) w.form=w.form := fun g=>hω (fun _ : K=>g)
  have hPI (g : Circle) : Form.pullback ((Act).action g) α=α := by
    funext z
    apply book_native_cech_oneForm_ext_of_eval _ _ z
    intro v
    rw [book_native_eval_one_pullback]
    exact hI g z v
  have hAS := actual_native_band_basic_coupling_smooth_closed r φ hφ w.form w.isSymplectic.1
    w.isSymplectic.2.1 α hα
  have hAI := actual_native_band_basic_coupling_invariant r φ hφ Act amb hEq
    w.form hWA α hα hPI
  have hV (x : Band(C)) (v : EL×ℝ) : Form.eval₂ Ω x
      (actualNativeStockBandOrbitJet (F:=EL×ℝ) act x) v=0 := by
    have hωX := actual_native_band_hamiltonian_as_clock r φ hφ ν
      (actual_rank_one_original_tube_clock_smooth hμ c) U.clock
      (actualNativeStockBandOrbitJet (F:=ES) amb) w.form hHam Act hJ x v
    exact actual_native_band_basic_coupling_horizontal r φ w.form π A.projectionSmooth Act
      hπInv α hα hNorm β hβ x v hωX
  obtain ⟨Γ,hΓS,hΓC,hΓ⟩ := actual_native_stock_basic_two_form_descends PAtlas Ω hAS.1 hAS.2 hAI hV
  have hΓ0 : Form.pullback (E:=EF) (actualNativeClockSection t) Γ=W := by
    apply actual_native_stock_basic_pullback_injective A 2
    have hf0 : (fun z : L=>φ (z,t))=(Subtype.val : L→M) := funext U.zero
    have ht : t.val=0 := rfl
    have h := actual_native_fixed_clock_basic_form t φ hφ w.form α hα β π A.projectionSmooth hβ Γ hΓ
    rw [hf0,ht,zero_smul,add_zero] at h
    exact h.trans (actual_original_free_principal_level_reduced_pullback hμ c hω rOK hFree).symm
  obtain ⟨hlamS,hlamE⟩ := actual_native_full_signed_primitive_exact C.bump.rIn_pos π A.projectionSmooth
    φ w.form W α Γ hΓS hΓC hΓ hΓ0
  exact ⟨C,β,Γ,hβS,hβC,hβ,hΓS,hΓC,hΓ,hΓ0,hlamS,hlamE,
    actual_native_full_signed_primitive_at_zero C.bump.rIn_pos π Γ,
    actual_native_full_signed_primitive_horizontal π A.projectionSmooth Act hπInv Γ,
    actual_native_full_signed_primitive_invariant π A.projectionSmooth Act hπInv Γ⟩

#print axioms exists_actual_original_rank_one_full_signed_primitive
end CannasHarness.Smooth.Ch30ActualFullSignedBand
