import CannasHarness.Chapter11HoferNativeSamePositiveDepthInwardHorizontalWindow
import CannasHarness.Chapter11HoferNativeBishopSameOriginalCayleyUnitDensityTendsto
import CannasHarness.Chapter11HoferNativeBishopFixedLeftMassDominated
import CannasHarness.Chapter11HoferNativeBishopSameOriginalStrictLeftActualEnergy

/-! The true existing original strict-left Bishop limit receives at
least the complete checked local seam-arc action as horizontal area.
Each smaller threshold uses its own fixed compact strict-left window,
on the identical selected sequence, by genuine change of variables
and dominated convergence, not by a new limit or Fatou in reverse. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 34000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}

namespace NativeBishopActualRegularOriginWindow

theorem actual_same_positive_depth_original_strict_left_limit_horizontal_area_ge_seam_action
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hK : IsCompact K) (hKO : K⊆O) (hd : 0<L.d) :
    ∃ R>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g : P→W),
      ∃ ε>0,ε<R/128 ∧ ∃ η>0,
      let C := nativeFixedCharacteristicContactArea α ι K
      let m := fun n=>σ (L.τ (ψ n+n₀))
      let G := F.reindex (fun n=>m n+S.tail)
      let b := fun n=>S.center (m n)
      let ρ := fun n=>S.scale (m n)
      let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n))
      let a := fun z=>(B.originChart (g z)).1
      let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      let H := nativeHalfHorizontalDensity α X (fun y v=>J y v) L.v
      let Tot := ∫⁻ z in nativeHoferCROpenLeft,ENNReal.ofReal (H z) ∂volume
      StrictMono (fun n=>m n+S.tail) ∧ Tendsto ρ atTop (𝓝 0) ∧
      EqOn (fun z=>B.originChart (g z)) L.trueOriginCayleyLimit
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      Tendsto (fun n=>nativeHoferOriginalArcContactAction α (G.projection n) (e n) ε)
        atTop (𝓝 c₀) ∧ 0<c₀ ∧ 2*ε*η≤c₀ ∧ ENNReal.ofReal c₀≤Tot ∧ Tot≤ENNReal.ofReal C ∧
      ∀ q<c₀,∃ w>0,∃ δ>0,
        let S₀ := nativeHoferCayleyInwardFixedWindow w δ
        IsCompact S₀ ∧ S₀⊆nativeHoferCROpenLeft ∧
        Tendsto (fun n=>∫⁻ z in S₀,ENNReal.ofReal (nativeHoferBishopSameCayleyUnitDensity G b ρ A n z)
          ∂volume) atTop (𝓝 (∫⁻ z in S₀,ENNReal.ofReal (H z) ∂volume)) ∧
        ENNReal.ofReal q≤∫⁻ z in S₀,ENNReal.ofReal (H z) ∂volume := by
  obtain ⟨R,hR,n₀,ψ,g,ε,hε,hεR,η,hη,hMono,hCenters,hScale,hSame,hAct,hc₀,hLo,
    Bcap,hB,hCap,hInward⟩ :=
    B.actual_same_positive_depth_original_inward_selected_scale_preserves_arc_threshold
      hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hO hι hK hKO hd
  let k := fun n=>ψ n+n₀
  let m := fun n=>σ (L.τ (k n))
  let G := F.reindex (fun n=>m n+S.tail)
  let b := fun n=>S.center (m n)
  let ρ := fun n=>S.scale (m n)
  let a := fun z=>(B.originChart (g z)).1
  let a₀ := fun z=>(L.g z).1
  let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
  let H := nativeHalfHorizontalDensity α X (fun y v=>J y v) L.v
  let U₀ := nativeHoferCROpenLeft
  let hU₀ := native_hofer_CR_open_left_isOpen
  let Tot := ∫⁻ z in U₀,ENNReal.ofReal (H z) ∂volume
  let C := nativeFixedCharacteristicContactArea α ι K
  have hPos := native_bishop_strict_actual_contact_positivity_nonnegative α J hStrict
  have hKinj : Injective k := fun x y hxy=>
    hMono.injective (congrArg (fun i=>σ (L.τ i)+S.tail) hxy)
  have hKseq : Tendsto k atTop atTop := hKinj.nat_tendsto_atTop
  have hρ (n : ℕ) : 0<ρ n := (hCenters n).1
  have hCap' (n : ℕ) (z : P) (hz : z∈nativeHoferRoundDisk r) :
      |nativeHoferBishopOriginalHorizontal G n z|≤Bcap/(ρ n)^2 :=
    hCap n z (native_hofer_round_disk_subset_closed r hz)
  obtain ⟨hGs,hGt,hCR⟩ := L.actual_bounded_Cayley_same_original_strict_left_native_smooth_signed
    hr hj hEmb hInj hα hX hJ hJJ hJs
  have hLimitU : ContMDiffOn IP IE ∞ L.v U₀ := contMDiff_snd.comp_contMDiffOn hGt
  have hLimitA : ContDiffOn ℝ ∞ a₀ U₀ := contDiff_fst.comp_contDiffOn hGs
  have hLiteral (z : P) (hz : z∈U₀) : actualHoferDensity α L.v a₀ unitHoferCutoff.toFun z=H z := by
    have hDa := ((hLimitA z hz).contDiffAt (hU₀.mem_nhds hz)).differentiableAt (by simp)
    have h := actual_hofer_density_identity α hα X hX (J (L.v z)) L.v hU₀ hLimitU
      a₀ (fun _=>1) z hz hDa (differentiableAt_const (c:=(1:ℝ))) (hCR z hz)
    simpa [unitHoferCutoff,H,nativeHalfHorizontalDensity] using h
  have hPoint (z : P) (hz : z∈U₀) :
      Tendsto (fun n=>nativeHoferBishopSameCayleyUnitDensity G b ρ A n z) atTop (𝓝 (H z)) := by
    rw [←hLiteral z hz]
    exact (L.actual_bounded_Cayley_same_original_unit_density_tendsto
      hr hj hEmb hInj hα hX hJ hJJ hJs z hz).comp hKseq
  have hTotalC : Tot≤ENNReal.ofReal C := by
    have he : (∫⁻ z in U₀,ENNReal.ofReal (actualHoferDensity α L.v a₀ unitHoferCutoff.toFun z)
        ∂volume)=Tot := setLIntegral_congr_fun hU₀.measurableSet
      (fun z hz=>congrArg ENNReal.ofReal (hLiteral z hz))
    obtain ⟨hEA,hAC,_⟩ := L.actual_bounded_Cayley_same_true_original_strict_left_energy
      hr hj hEmb hInj hα hX hJ hJJ hJs hPos hO hι hK hKO
    rw [←he]
    exact (le_iSup (fun c : AdmissibleHoferCutoff=>∫⁻ z in U₀,
      ENNReal.ofReal (actualHoferDensity α L.v a₀ c.toFun z) ∂volume) unitHoferCutoff).trans
      (hEA.trans hAC)
  have hEach (q : ℝ) (hq : q<c₀) : ∃ w>0,∃ δ>0,
      let S₀ := nativeHoferCayleyInwardFixedWindow w δ
      IsCompact S₀ ∧ S₀⊆U₀ ∧
      Tendsto (fun n=>∫⁻ z in S₀,ENNReal.ofReal (nativeHoferBishopSameCayleyUnitDensity G b ρ A n z)
        ∂volume) atTop (𝓝 (∫⁻ z in S₀,ENNReal.ofReal (H z) ∂volume)) ∧
      ENNReal.ofReal q≤∫⁻ z in S₀,ENNReal.ofReal (H z) ∂volume := by
    let mid := (q+c₀)/2
    let d := 1+32*ε*c₀/(c₀-mid)
    let ℓ := max 2 (24*(C+1)/(c₀-mid))
    let w := ℓ*d
    let δ := min 1 ((c₀-q)/(64*w*(Bcap+1)))
    obtain ⟨hw,hδ,_hSmall,hM⟩ := hInward q hq
    obtain ⟨hS₀,hLeft⟩ := native_hofer_cayley_inward_fixed_window_compact_left (w:=w) hδ
    obtain ⟨hConv,hTransfer⟩ :=
      actual_native_bishop_original_inward_mass_transfers_to_fixed_left_limit G hr hα hX hPos
        b ρ hρ hScale A hB hCap' hw.le hδ H hPoint hM
    exact ⟨w,hw,δ,hδ,hS₀,hLeft,hConv,hTransfer⟩
  have hTotal : ENNReal.ofReal c₀≤Tot := by
    apply le_of_forall_lt
    intro p hp
    obtain ⟨p',hP,hP'⟩ := exists_between hp
    have hFin := ne_of_lt (hP'.trans ENNReal.ofReal_lt_top)
    have hq := (ENNReal.toReal_lt_toReal hFin ENNReal.ofReal_ne_top).mpr hP'
    rw [ENNReal.toReal_ofReal hc₀.le] at hq
    obtain ⟨_w,_hw,_δ,_hδ,_hS,hL,_hT,hMass⟩ := hEach _ hq
    rw [ENNReal.ofReal_toReal hFin] at hMass
    exact hP.trans_le (hMass.trans (lintegral_mono_set hL))
  exact ⟨R,hR,n₀,ψ,g,ε,hε,hεR,η,hη,hMono,hScale,hSame,hAct,hc₀,hLo,hTotal,hTotalC,hEach⟩

end NativeBishopActualRegularOriginWindow
#print axioms NativeBishopActualRegularOriginWindow.actual_same_positive_depth_original_strict_left_limit_horizontal_area_ge_seam_action
end CannasHarness.Smooth.Ch11HoferNativeBubble

