import CannasHarness.Chapter30ActualOriginalSignedAmbientNormalForm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000
set_option synthInstance.maxHeartbeats 190000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand.Raw
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open Ch30ActualBasicBand Ch30ActualReferenceTopFrame
open CannasHarness.Chapter29StandardCircleProductManifold

section GenericRaw
variable {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P]
  {r : ℝ} {act : SmoothAction StockCircleModel Circle F P}
local notation "Core" => (P×BookNativeMomentClock (r/4))
local notation "VM" => (F×ℝ)
local notation "IJ" => 𝓘(ℝ,VM)

/-- Literal data from the actual flow: a spatial clock-preserving
inverse and simultaneous two-form transport throughout all unit
times, without supplied evolution or diffeomorphism. -/
theorem raw_actual_core_signed_transference (B : ActualNativeClockMoserData r act)
    (Φ : ActualNativePhysicalMoserFlow B) :
    ∃ e : Diffeomorph IJ IJ Core Core ∞,
      let C := actualNativePhysicalMoserCoreData B
      let P := actualNativeAffineClockMoserPair C.endpoint C.primitive
      (∀ x : Core,e.symm (e x)=x ∧ (e x).2=x.2) ∧
      Form.pullback (E:=VM) e C.endpoint=P 0 ∧
      ∀ t∈Icc (0:ℝ) 1,
        Form.pullback (E:=VM) (fun x=>actualNativePhysicalMoserCoreTrajectory B Φ (t,x))
          (P t)=P 0 := by
  let e := actualNativePhysicalMoserCoreEndpoint B Φ
  exact ⟨e,(fun x=>⟨e.symm_apply_apply x,rfl⟩),
    actual_native_physical_moser_core_endpoint_pullback B Φ,
    actual_native_physical_moser_core_pullback B Φ⟩
end GenericRaw

variable {K : Type} [Fintype K] [Unique K] {M : Type}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*4)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*4)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "ES" => RealCoordinates (2*4)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "IL" => 𝓘(ℝ,EL)
local notation "IS" => 𝓘(ℝ,ES)
local notation "VM" => (EL×ℝ)
local notation "IJ" => 𝓘(ℝ,VM)
local instance rawSignedAmbientCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*4)) M}
  {w : SymplecticForm (RealCoordinates (2*4)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "L" => ActualNativeFixedLevel μ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "hν" => actual_rank_one_original_tube_clock_smooth hμ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation:max "Clock(" a ")" => BookNativeMomentClock a
local notation:max "Band(" a ")" => L×Clock(a)
local notation:max "Ambient(" a ")" => bookNativeActualMomentBand ν (ContMDiff.continuous hν) a

/-- Eight-dimensional audit with the literal signed right-hand
side, whole original moment-level image and all original phases.
No rank, flow, smaller-window, or inverse existence supplied. -/
theorem raw_actual_eight_dimensional_signed_model (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      BookNativePeriodOneAlphaNormalized Act α →
      ∃ (δ : ℝ) (hδ : 0<δ) (e : Diffeomorph IJ IS (Band(δ)) (Ambient(δ)) ∞),
        let φ : Band(δ)→M := fun x=>(e x : M)
        let β₀ := (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form
        Form.pullback (E:=VM) φ w.form=
          Form.pullback (E:=VM) (fun z : Band(δ)=>π z.1) β₀-
            Form.exteriorDerivative (actualNativeBandClockWeightedConnection δ α) ∧
          (∀ t : Clock(δ),range (fun x : L=>φ (x,t))=μ ⁻¹' {(actualRankOneOriginalCenteredDual c).symm t.val}) ∧
          (∀ (g : G) (z : L) (t : Clock(δ)),φ (actualOriginalFreeLevelAction hμ c (g,z),t)=
            ψ.action g (φ (z,t))) ∧
          ∀ z : L,φ (z,bookNativeBandZero δ hδ)=z.val := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  intro α hα hI hN
  obtain ⟨δ,hδ,e,_hS,hForm,hClock,hMoment,hEquiv,hZero⟩ :=
    exists_actual_original_signed_ambient_normal_form hμ c hω hFree hP α hα hI hN
  refine ⟨δ,hδ,e,hForm,?_,hEquiv,hZero⟩
  intro t
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact hMoment (z,t)
  · intro hy
    have ht : ν y=t.val := (actual_rank_one_original_tube_clock_level c y t.val).mpr hy
    let y' : Ambient(δ) := ⟨y,by change ν y ∈ Ioo (-δ) δ; rw [ht]; exact t.property⟩
    let x := e.symm y'
    have hxy : (e x : M)=y := congrArg Subtype.val (e.apply_symm_apply y')
    have hxt : x.2=t := by
      apply Subtype.ext
      calc
        x.2.val = ν (e x : M) := (hClock x).symm
        _ = t.val := by rw [hxy,ht]
    refine ⟨x.1,?_⟩
    rw [←hxt]
    exact hxy

#print axioms raw_actual_core_signed_transference
#print axioms raw_actual_eight_dimensional_signed_model
end CannasHarness.Smooth.Ch30ActualFullSignedBand.Raw
