import CannasHarness.Chapter11HoferNativeOriginalCayleyBoundaryLoss
import CannasHarness.Chapter11HoferNativeSameHalfPlaneOriginalAtomDefect

/-! The actual previously verified positive-depth Bishop half-plane
and the same original source Stieltjes atom furnish the literal
data for the moving contact-action windows. Nothing is assumed
about global seam smoothness, a periodic asymptotic curve, or
vanishing of the original loss. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 36000000
set_option synthInstance.maxHeartbeats 1650000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "χ" => nativeHoferPhysicalAtomTest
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

theorem actual_same_positive_depth_halfplane_has_same_original_boundary_action_loss
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O) (hK : IsCompact K) (hKO : K⊆O)
    (hd : 0<L.d) :
    ∃ R₀>0,∃ (n₀ : ℕ) (ψ : ℕ→ℕ) (g₀ : P→W),
      ∃ ε>0,ε<R₀/128 ∧ ∃ η>0,
      let C := nativeFixedCharacteristicContactArea α ι K
      let a := fun z=>(B.originChart (g₀ z)).1
      let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      let H := nativeHalfHorizontalDensity α X (fun p w=>J p w) L.v
      let E₀ := ∫⁻ z in nativeHoferCROpenLeft,ENNReal.ofReal (H z) ∂volume
      EqOn (fun z=>B.originChart (g₀ z)) L.trueOriginCayleyLimit
        (closedBall (0:P) (R₀/128)∩nativeBishopClosedCayleyLeft) ∧
      0<c₀ ∧ 2*ε*η≤c₀ ∧ ENNReal.ofReal c₀≤E₀ ∧ E₀≤ENNReal.ofReal C ∧
      ∃ (v : ℕ→ℕ) (D : StieltjesFunction ℝ) (p : P),
        let ν := Measure.map (nativeHoferCircle r) D.measure
        let k := fun n=>σ (L.τ (ψ (v n)+n₀))
        let ρ := fun n=>S.scale (k n)
        let u := fun n=>F.projection (k n+S.tail)
        let q := fun n=>nativeCayleyRadialDir (S.center (k n))
        let T := fun n=>nativeCayleyDiskChart r (ρ n) (q n)
        let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (u n) (fun t=>T n ((0,t):P))
        let f := fun R n=>nativeHoferOriginalCayleyHarmonicWindow r (ρ n) (q n) R
        let m := fun R=>∫ z in nativeHoferCROpenLeft,nativeHoferCayleyHarmonicWindow R z*H z
        let M := ν.real {p}
        StrictMono v ∧ StrictMono (fun n=>k n+S.tail) ∧ Tendsto ρ atTop (𝓝 0) ∧
        IsFiniteMeasure ν ∧ ν (nativeRoundBoundary r)ᶜ=0 ∧ ν univ≤ENNReal.ofReal C ∧
        nativeHoferCircleActionWeakLimit μ ν ∧
        p∈nativeRoundBoundary r ∧ Tendsto (fun n=>T n 0) atTop (𝓝 p) ∧
        c₀≤M ∧ E₀≤ENNReal.ofReal M ∧ 0≤M-E₀.toReal ∧
        (∀ R>0,Tendsto (fun n=>∫ x,f R n x ∂(μ n)) atTop (𝓝 (m R))) ∧
        Tendsto m atTop (𝓝 E₀.toReal) ∧
        (∀ R>0,∀ δ>0,
          Tendsto (fun n=>∫ x,χ p δ x*(1-f R n x) ∂(μ n)) atTop (𝓝 ((∫ x,χ p δ x ∂ν)-m R))) ∧
        (∀ R : ℝ,Tendsto (fun δ=>(∫ x,χ p δ x ∂ν)-m R) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (M-m R))) ∧
        Tendsto (fun R=>M-m R) atTop (𝓝 (M-E₀.toReal)) := by
  obtain ⟨R₀,hR₀,n₀,ψ,g₀,ε,hε,hεR,η,hη,hSame,hc,hLo,hEA,hEC,
    v,D,p,hv,hMono,hScale,hFin,hSupp,hνC,hWeak,hp,hCenter,hAtom,hEI,hNon,_hDefect⟩ :=
    B.actual_same_positive_depth_halfplane_has_same_source_local_horizontal_defect_formula
      hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hO hι hK hKO hd
  let ν := Measure.map (nativeHoferCircle r) D.measure
  letI : IsFiniteMeasure ν := hFin
  let l := fun n=>ψ (v n)+n₀
  let k := fun n=>σ (L.τ (l n))
  let ρ := fun n=>S.scale (k n)
  let b := fun n=>S.center (k n)
  let F' := F.reindex (fun n=>k n+S.tail)
  let a₀ := fun z=>(L.g z).1
  let H := nativeHalfHorizontalDensity α X (fun p w=>J p w) L.v
  let U₀ := nativeHoferCROpenLeft
  let hU₀ := native_hofer_CR_open_left_isOpen
  let C := nativeFixedCharacteristicContactArea α ι K
  let e := (∫⁻ z in U₀,ENNReal.ofReal (H z) ∂volume).toReal
  let m := fun R=>∫ z in U₀,nativeHoferCayleyHarmonicWindow R z*H z
  have hPos := native_bishop_strict_actual_contact_positivity_nonnegative α J hStrict
  have hρ (n : ℕ) : 0<ρ n := S.scale_pos (k n)
  have hInjL : Injective l := fun _ _ he=>hMono.injective (congrArg (fun i=>σ (L.τ i)+S.tail) he)
  have hL : Tendsto l atTop atTop := hInjL.nat_tendsto_atTop
  obtain ⟨Bcap,_hB,hCap⟩ := actual_native_bishop_same_selected_original_horizontal_density_scale_cap
    F hα hX hJ hJs hj hInj S
  have hCap' (n : ℕ) (y : P) (hy : y∈nativeHoferRoundDisk r) :
      |nativeHoferBishopOriginalHorizontal F' n y|≤Bcap/(ρ n)^2 :=
    hCap (k n) y (native_hofer_round_disk_subset_closed r hy)
  obtain ⟨hg,hu,hCR⟩ := L.actual_bounded_Cayley_same_original_strict_left_native_smooth_signed
    hr hj hEmb hInj hα hX hJ hJJ hJs
  have hv₀ : ContMDiffOn IP IE ∞ L.v U₀ := contMDiff_snd.comp_contMDiffOn hu
  have ha₀ : ContDiffOn ℝ ∞ a₀ U₀ := contDiff_fst.comp_contDiffOn hg
  have hLiteral (z : P) (hz : z∈U₀) : actualHoferDensity α L.v a₀ unitHoferCutoff.toFun z=H z := by
    have ha := ((ha₀ z hz).contDiffAt (hU₀.mem_nhds hz)).differentiableAt (by simp)
    have h := actual_hofer_density_identity α hα X hX (J (L.v z)) L.v hU₀ hv₀ a₀ (fun _=>1) z hz ha
      (differentiableAt_const (c:=(1:ℝ))) (hCR z hz)
    simpa [unitHoferCutoff,H,nativeHalfHorizontalDensity] using h
  have hPoint (z : P) (hz : z∈U₀) :
      Tendsto (fun n=>nativeHoferBishopSameCayleyUnitDensity F' b ρ A n z) atTop (𝓝 (H z)) := by
    rw [←hLiteral z hz]
    exact (L.actual_bounded_Cayley_same_original_unit_density_tendsto
      hr hj hEmb hInj hα hX hJ hJJ hJs z hz).comp hL
  have hH : ContinuousOn H U₀ := by
    have hA : ContinuousOn (actualHoferDensity α L.v a₀ unitHoferCutoff.toFun) U₀ := by
      intro z hz
      exact (actual_hofer_density_continuousAt α hα L.v hU₀ hv₀ a₀ unitHoferCutoff.toFun z hz
        ((ha₀ z hz).contDiffAt (hU₀.mem_nhds hz)) unitHoferCutoff.smooth.contDiffAt).continuousWithinAt
    exact hA.congr (fun z hz=>(hLiteral z hz).symm)
  have hHN (z : P) (hz : z∈U₀) : 0≤H z :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=(0:ℝ))) (hPoint z hz)
      (Eventually.of_forall fun n=>
        (actual_native_bishop_Cayley_whole_horizontal_row_data F' hr hα hX hPos b ρ hρ A n).2.1 z hz)
  obtain ⟨hCapture,hOuter⟩ := actual_native_bishop_moving_Cayley_boundary_action_limits
    F' hr hα hX hJJ hPos hO hι hK hKO b ρ hρ hScale A hCap' H hH hHN
      (show (∫⁻ z in U₀,ENNReal.ofReal (H z) ∂volume)≤ENNReal.ofReal C from hEC) hPoint
  obtain ⟨hLoss,hAtomLoss,hOuterLoss⟩ := actual_native_bishop_moving_Cayley_original_boundary_loss_limits
    F' hr hα hX hJJ hPos hO hι hK hKO b ρ hρ hScale p hCenter ν hWeak m e hCapture hOuter
  exact ⟨R₀,hR₀,n₀,ψ,g₀,ε,hε,hεR,η,hη,hSame,hc,hLo,hEA,hEC,
    v,D,p,hv,hMono,hScale,hFin,hSupp,hνC,hWeak,hp,hCenter,hAtom,hEI,hNon,
    hCapture,hOuter,hLoss,hAtomLoss,hOuterLoss⟩

end NativeBishopActualRegularOriginWindow

#print axioms NativeBishopActualRegularOriginWindow.actual_same_positive_depth_halfplane_has_same_original_boundary_action_loss
end CannasHarness.Smooth.Ch11HoferNativeBubble
