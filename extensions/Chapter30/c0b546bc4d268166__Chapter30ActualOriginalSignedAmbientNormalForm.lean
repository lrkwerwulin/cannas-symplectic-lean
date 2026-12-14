import CannasHarness.Chapter30ActualRestrictedSignedRawBand

/-! Arbitrary-dimensional original proper/free stock circle
ambient signed normal form. It composes the actual narrower
transverse tube with the time-one Moser diffeomorphism on its very
same physical core. The resulting genuine open-band
diffeomorphism intertwines the original moment and phase, fixes
the same reference, and has exact pullback π*ω₀−d(tα). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9400000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualFullSignedBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open Ch30ActualBasicBand Ch30FiniteCoverVolume Ch27NativePullback
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K] {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "VM" => (EL×ℝ)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IJ" => 𝓘(ℝ,VM)
local instance actualOriginalSignedAmbientCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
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

/-- Actual full signed symplectic normal form for any prescribed
smooth invariant normalized connection on the same compact original
reference. The open ambient target is the literal whole smaller
band, and every original dual moment coordinate is retained. -/
theorem exists_actual_original_signed_ambient_normal_form (hP : IsProperMap μ) :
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
        let W := (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form
        let σ := actualNativeSignedClockModel δ π W α
        σ.IsSymplectic ∧ Form.pullback (E:=VM) φ w.form=σ ∧
          (∀ x : Band(δ),ν (φ x)=x.2.val) ∧
          (∀ x : Band(δ),μ (φ x)=(actualRankOneOriginalCenteredDual c).symm x.2.val) ∧
          (∀ (g : G) (z : L) (t : Clock(δ)),
            φ (actualOriginalFreeLevelAction hμ c (g,z),t)=ψ.action g (φ (z,t))) ∧
          ∀ z : L,φ (z,bookNativeBandZero δ hδ)=z.val := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  intro α hα hI hN
  obtain ⟨C,a,ha,B,⟨Φ⟩,hA,hσ⟩ :=
    exists_actual_original_signed_physical_moser_flow hμ c hω hFree hP α hα hI hN
  let r := C.bump.rIn
  let δ := a/4
  have hd : 0<δ := by dsimp [δ]; linarith [B.positive]
  have hda : δ≤a := by dsimp [δ]; linarith [B.positive]
  have hdr : δ≤r := hda.trans ha
  let W := (actualFreeOriginalReducedSymplectic hμ c hω rOK hFree).form
  let σ := actualNativeSignedClockModel δ π W α
  let σr := actualNativeSignedClockModel r π W α
  let J : Band(a)→Band(r) := actualNativeNarrowBandIncl ha
  let Jd : Band(δ)→Band(a) := actualNativeNarrowBandIncl hda
  let Jr : Band(δ)→Band(r) := actualNativeNarrowBandIncl hdr
  have hJ : ContMDiff IJ IJ ∞ J := actual_native_narrow_band_incl_smooth (F:=EL) ha
  have hJd : ContMDiff IJ IJ ∞ Jd := actual_native_narrow_band_incl_smooth (F:=EL) hda
  have hJn : J ∘ Jd=Jr := funext (fun _=>Prod.ext rfl (Subtype.ext rfl))
  let U := actualRankOneOriginalRawFlowTube hμ c rOK C
  let V := actualNativeRestrictRawMomentBand U hd hdr
  let D0 := actualNativePhysicalMoserCoreData B
  let e0 := actualNativePhysicalMoserCoreEndpoint B Φ
  let e := e0.trans V.tube
  let φ : Band(δ)→M := fun x=>(e x : M)
  have he : φ=V.map ∘ e0 := rfl
  have hU : V.map=U.map ∘ Jr := actual_native_restricted_raw_band_map U hd hdr
  have hR : (fun x : Band(δ)=>(U.map ∘ J) (Jd x))=V.map := by
    rw [hU,←hJn]
    rfl
  have hE : D0.endpoint=Form.pullback (E:=VM) V.map w.form := by
    change Form.pullback (E:=VM) Jd B.endpoint=_
    rw [hA,← actual_native_cover_form_pullback_comp Jd (U.map ∘ J) hJd
      (U.map_smooth.comp hJ) w.form]
    exact congrArg (fun f : Band(δ)→M=>Form.pullback (E:=VM) f w.form) hR
  have hPi := (actualRankOneOriginalReferenceStockAtlas hμ c rOK hω hFree).projectionSmooth
  have h0 : actualNativeAffineClockMoserPair D0.endpoint D0.primitive 0=σ := by
    calc
      _ = Form.pullback (E:=VM) Jd (actualNativeAffineClockMoserPair B.endpoint B.primitive 0) :=
        actual_native_restricted_moser_family_eq B hd hda 0
      _ = Form.pullback (E:=VM) Jd (Form.pullback (E:=VM) J σr) :=
        congrArg (Form.pullback (E:=VM) Jd) hσ
      _ = Form.pullback (E:=VM) (J ∘ Jd) σr :=
        (actual_native_cover_form_pullback_comp Jd J hJd hJ σr).symm
      _ = σ := by
        rw [hJn]
        exact actual_native_signed_model_narrow_pullback hdr π hPi W α hα
  have hφ : ContMDiff IJ IS ∞ φ := V.map_smooth.comp e0.contMDiff
  have hp : Form.pullback (E:=VM) φ w.form=σ := by
    rw [he,actual_native_cover_form_pullback_comp e0 V.map e0.contMDiff V.map_smooth w.form,←hE]
    exact (actual_native_physical_moser_core_endpoint_pullback B Φ).trans h0
  have hS : σ.IsSymplectic := by
    refine ⟨hp ▸ native_pullback_smooth φ hφ w.form w.isSymplectic.1,
      hp ▸ native_pullback_closed φ hφ w.form w.isSymplectic.1 w.isSymplectic.2.1,?_⟩
    rw [←h0]
    exact D0.nondegenerate 0 (by norm_num [mem_Icc])
  have hClock (x : Band(δ)) : ν (φ x)=x.2.val := V.clock (e0 x)
  refine ⟨δ,hd,e,hS,hp,hClock,(fun x=> (actual_rank_one_original_tube_clock_level c _ _).mp (hClock x)),?_,?_⟩
  · intro g z t
    have hg : (fun _ : K=>g default)=g :=
      funext (fun k=>show g default=g k from congrArg g (Subsingleton.elim default k))
    have hz : (Act).action (g default) z=actualOriginalFreeLevelAction hμ c (g,z) := by
      rw [actual_rank_one_original_reference_stock_action,hg]
    have hG : e0 (actualOriginalFreeLevelAction hμ c (g,z),t)=
        (actualOriginalFreeLevelAction hμ c (g,(e0 (z,t)).1),(e0 (z,t)).2) := by
      have eq := actual_native_moser_core_trajectory_phase B Φ (g default) 1 (z,t)
      change e0 ((Act).action (g default) z,t)=
        ((Act).action (g default) (e0 (z,t)).1,(e0 (z,t)).2) at eq
      rw [hz,actual_rank_one_original_reference_stock_action,hg] at eq
      exact eq
    change V.map (e0 (actualOriginalFreeLevelAction hμ c (g,z),t))=
      ψ.action g (V.map (e0 (z,t)))
    rw [hG]
    simp only [hU,Function.comp_apply]
    exact actual_rank_one_proper_flow_raw_equivariant hμ c rOK C g
      (e0 (z,t)).1 ((Jr (e0 (z,t))).2)
  · intro z
    have hz : e0 (z,bookNativeBandZero δ hd)=(z,bookNativeBandZero δ hd) :=
      actual_native_moser_core_trajectory_reference B Φ z 1 (by norm_num [mem_Icc]) hd
    change V.map (e0 (z,bookNativeBandZero δ hd))=z.val
    rw [hz]
    exact V.zero z

#print axioms exists_actual_original_signed_ambient_normal_form
end CannasHarness.Smooth.Ch30ActualFullSignedBand
