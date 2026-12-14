import CannasHarness.Chapter30ActualNativeAffineMoserBandData
import CannasHarness.Chapter30ActualOriginalRankOneSignedClockPencil

/-! Build all signed Moser field inputs on one actual smaller open
product of the original compact reference level, from the true
original proper/free action and an arbitrary prescribed normalized
connection. The checked total-space pencil, primitive and same
actual transverse tube are not replaced on that product. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open Ch30ActualBasicBand Ch30ActualReferenceTopFrame Ch30LiteralLiouville Ch30FiniteCoverVolume
open Ch30ActualJointPencil Ch27NativePullback Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow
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
local notation "VM" => (EL×ℝ)
local notation "IJ" => 𝓘(ℝ,VM)
local instance actualOriginalMoserDataCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation:max "Clock(" a ")" => BookNativeMomentClock a
local notation:max "Band(" a ")" => L×Clock(a)

/-- One actual narrowed physical band, with exact same endpoints,
and the genuine restricted horizontal invariant primitive. No
real-time flow, endpoint comparison diffeomorphism, or supplied
regularity of the original moment is present. -/
theorem exists_actual_original_narrow_clock_moser_data (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      BookNativePeriodOneAlphaNormalized Act α →
      ∃ (C : CFlow) (a : ℝ) (ha : a≤C.bump.rIn) (B : ActualNativeClockMoserData a Act),
        let J : Band(a)→Band(C.bump.rIn) := actualNativeNarrowBandIncl ha
        let U := actualRankOneOriginalRawFlowTube hμ c rOK C
        let W := (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form
        let σ := actualNativeSignedClockModel C.bump.rIn π W α
        B.endpoint=Form.pullback (E:=VM) (U.map ∘ J) w.form ∧
          actualNativeAffineClockMoserPair B.endpoint B.primitive 0=Form.pullback (E:=VM) J σ := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  intro α hα hI hN
  obtain ⟨C,β,Γ,ε,hε,hεr,_hβS,_hβC,hβ,hLamS,hLam0,hLamX,hLamI,hPencil,hStart,hEnd,hND⟩ :=
    exists_actual_original_rank_one_full_signed_clock_pencil hμ c hω hFree hP α hα hI hN
  let r := C.bump.rIn
  let a := ε/2
  have hap : 0<a := by dsimp [a]; linarith
  have har : a≤r := by dsimp [a,r]; linarith
  let J : Band(a)→Band(r) := actualNativeNarrowBandIncl har
  have hJ : ContMDiff IJ IJ ∞ J := actual_native_narrow_band_incl_smooth (F:=EL) har
  let U := actualRankOneOriginalRawFlowTube hμ c rOK C
  let φ := U.map ∘ J
  have hφ : ContMDiff IJ IS ∞ φ := U.map_smooth.comp hJ
  let Adj := actualOriginalBasicStockAmbientAction ψ
  let KAct := actualNativeStockClockAction Act a
  let W := (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form
  let P := actualNativeSignedClockPencil π W α Γ
  let lam := actualNativeFullSignedClockPrimitive (F:=EL) π Γ
  let aLam := Form.pullback (E:=VM) J lam
  let A := Form.pullback (E:=VM) φ w.form
  have hS : aLam.IsSmooth := native_pullback_smooth J hJ lam hLamS
  have hEnd' : P 1=Form.pullback (E:=VM) U.map w.form := hEnd
  have hComp : Form.pullback (E:=VM) J (P 1)=A := by
    rw [hEnd']
    exact (actual_native_cover_form_pullback_comp J U.map hJ U.map_smooth w.form).symm
  have hΔ : Form.exteriorDerivative aLam=Form.pullback (E:=VM) J (Form.exteriorDerivative lam) := by
    funext x
    exact exteriorDerivative_pullback_onOpen J isOpen_univ hJ.contMDiffOn lam hLamS x (mem_univ x)
  let σ := actualNativeSignedClockModel r π W α
  have hP' (s : ℝ) : P s=σ+s • Form.exteriorDerivative lam := hPencil s
  have hR (s : ℝ) : Form.pullback (E:=VM) J (P s)=actualNativeAffineClockMoserPair A aLam s := by
    have hF : P s=P 1+(s-1) • Form.exteriorDerivative lam := by
      rw [hP' s,hP' 1,one_smul]
      funext y
      apply ContinuousAlternatingMap.ext
      intro v
      change σ y v+s*Form.exteriorDerivative lam y v=
        σ y v+Form.exteriorDerivative lam y v+(s-1)*Form.exteriorDerivative lam y v
      ring
    rw [hF,actual_native_basic_pullback_add,actual_native_fixed_clock_pullback_const_smul,hComp,←hΔ]
    rfl
  have hπ := (actualRankOneOriginalReferenceStockAtlas hμ c rOK hω hFree).projectionSmooth
  have hInvπ : ∀ g z,π ((Act).action g z)=π z := fun g z=>
    actual_original_free_level_action_class hμ c ((fun _ : K=>g),z)
  have hEq (g : Circle) (z : Band(a)) : φ (KAct.action g z)=Adj.action g (φ z) := by
    change U.map (J (KAct.action g z))=Adj.action g (U.map (J z))
    rw [show J (KAct.action g z)=(actualNativeStockClockAction Act r).action g (J z) from
      congrFun (actual_native_narrow_band_stock_action_commutes har Act g) z]
    exact actual_rank_one_original_basic_tube_equivariant hμ c rOK C g (J z)
  have hAInv (g : Circle) : Form.pullback (E:=VM) (KAct.action g) A=A :=
    actual_native_equivariant_pullback_invariant KAct Adj φ hφ hEq w.form
      (fun t=>hω (fun _ : K=>t)) g
  have hLamInv (g : Circle) : Form.pullback (E:=VM) (KAct.action g) aLam=aLam :=
    actual_native_equivariant_pullback_invariant KAct (actualNativeStockClockAction Act r) J hJ
      (fun t z=>congrFun (actual_native_narrow_band_stock_action_commutes har Act t) z) lam hLamI g
  have hAbs (x : Band(a)) : |(J x).2.val|<ε := by
    change |x.2.val|<ε
    exact (abs_lt.mpr x.2.property).trans (by dsimp [a]; linarith)
  have hNarrow (s : ℝ) (hs : s∈Icc (-1:ℝ) 2) (x : Band(a)) :
      actualNativeComparisonPointRadicalZero (actualNativeAffineClockMoserPair A aLam s) x := by
    rw [←hR]
    change ∀ u : VM, (∀ v : VM,Form.pullback (E:=VM) J (P s) x ![u,v]=0) → u=0
    rw [actual_native_narrow_band_pullback_at har]
    exact hND s hs (J x) (hAbs x)
  have hC (s : ℝ) (_hs : s∈Icc (-1:ℝ) 2) (x : Band(a)) (v : VM) :
      Form.eval₂ (actualNativeAffineClockMoserPair A aLam s) x
        (actualNativeStockBandOrbitJet (F:=VM) KAct x) v=v.2 := by
    rw [←hR]
    change Form.pullback (E:=VM) J (P s) x ![actualNativeStockBandOrbitJet (F:=VM) KAct x,v]=v.2
    rw [actual_native_narrow_band_pullback_at har,actual_native_narrow_band_stock_action_tangent_commutes har]
    exact actual_native_signed_pencil_positive_clock_contraction π hπ Act hInvπ W β α
      hα hβ hN Γ s (J x) v
  have hHor (x : Band(a)) : Form.eval₁ aLam x
      (actualNativeStockBandOrbitJet (F:=VM) KAct x)=0 := by
    change Form.pullback (E:=VM) J lam x ![actualNativeStockBandOrbitJet (F:=VM) KAct x]=0
    rw [actual_native_narrow_band_pullback_at har,actual_native_narrow_band_stock_action_tangent_commutes har]
    exact hLamX (J x)
  have hz (z : L) : aLam (z,bookNativeBandZero a hap)=0 := by
    change Form.pullback (E:=VM) J lam (z,bookNativeBandZero a hap)=0
    rw [actual_native_narrow_band_pullback_at har]
    change (show VM [⋀^Fin 1]→L[ℝ]ℝ from lam (J (z,bookNativeBandZero a hap)))=0
    rw [show J (z,bookNativeBandZero a hap)=(z,bookNativeBandZero r C.bump.rIn_pos) from
      Prod.ext rfl (Subtype.ext rfl)]
    exact hLam0 z
  let B : ActualNativeClockMoserData a Act :=
    ⟨hap,A,native_pullback_smooth φ hφ w.form w.isSymplectic.1,
      native_pullback_closed φ hφ w.form w.isSymplectic.1 w.isSymplectic.2.1,
      aLam,hS,hNarrow,hC,hHor,hz,hLamInv,hAInv⟩
  refine ⟨C,a,har,B,rfl,?_⟩
  change actualNativeAffineClockMoserPair A aLam 0=_
  have hStart' : P 0=σ := hStart
  rw [←hR,hStart']

#print axioms exists_actual_original_narrow_clock_moser_data
end CannasHarness.Smooth.Ch30ActualFullSignedBand
