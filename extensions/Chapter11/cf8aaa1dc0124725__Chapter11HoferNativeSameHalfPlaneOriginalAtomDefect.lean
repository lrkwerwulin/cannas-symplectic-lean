import CannasHarness.Chapter11HoferNativeActualOriginalHorizontalDefect

/-! The true fixed original Bishop family and same verified positive-depth
native limit, actual selected disks, actual common source Stieltjes law,
and actual physical seam point. Only the local residual near that point,
in the stated order of row extrema, physical radius and exhaustion,
is identified. No new curve or measure limit is assumed. -/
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

theorem actual_same_positive_depth_halfplane_has_same_source_local_horizontal_defect_formula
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
      let H := fun u=>nativeHalfHorizontalDensity α X (fun p w=>J p w) u
      let W₀ := nativeHoferCayleyStrictLeftExhaustion
      let I := fun R=>∫⁻ z in W₀ R,ENNReal.ofReal (H L.v z) ∂volume
      let E₀ := ∫⁻ z in nativeHoferCROpenLeft,ENNReal.ofReal (H L.v z) ∂volume
      EqOn (fun z=>B.originChart (g₀ z)) L.trueOriginCayleyLimit
        (closedBall (0:P) (R₀/128)∩nativeBishopClosedCayleyLeft) ∧
      0<c₀ ∧ 2*ε*η≤c₀ ∧ ENNReal.ofReal c₀≤E₀ ∧ E₀≤ENNReal.ofReal C ∧
      ∃ (v : ℕ→ℕ) (D : StieltjesFunction ℝ) (p : P),
        let ν := Measure.map (nativeHoferCircle r) D.measure
        let k := fun n=>σ (L.τ (ψ (v n)+n₀))
        let ρ := fun n=>S.scale (k n)
        let u := fun n=>F.projection (k n+S.tail)
        let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (S.center (k n)))
        let M := ν.real {p}
        StrictMono v ∧ StrictMono (fun n=>k n+S.tail) ∧ Tendsto ρ atTop (𝓝 0) ∧
        IsFiniteMeasure ν ∧ ν (nativeRoundBoundary r)ᶜ=0 ∧ ν univ≤ENNReal.ofReal C ∧
        nativeHoferCircleActionWeakLimit
          (fun n=>nativeHoferOriginalCircleContactMeasure α (u n) (fun t=>T n ((0,t):P))) ν ∧
        p∈nativeRoundBoundary r ∧ Tendsto (fun n=>T n 0) atTop (𝓝 p) ∧
        c₀≤M ∧ E₀≤ENNReal.ofReal M ∧ 0≤M-E₀.toReal ∧
        ∀ (f : P→ℝ),Continuous f→
          let q := fun R δ n=>∫ x in (ball p δ∩nativeHoferRoundDisk r) \ (T n '' W₀ R),
            f x*H (u n) x
          (∀ R,
            Tendsto (fun δ=>liminf (q R δ) atTop) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (f p*(M-(I R).toReal))) ∧
            Tendsto (fun δ=>limsup (q R δ) atTop) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (f p*(M-(I R).toReal)))) ∧
          Tendsto (fun R=>f p*(M-(I R).toReal)) atTop (𝓝 (f p*(M-E₀.toReal))) := by
  obtain ⟨R₀,hR₀,n₀,ψ,g₀,ε,hε,hεR,η,hη,hSame,hc,hLo,hEA,hEC,
    v,D,p,hv,hMono,hScale,hFin,hSupp,hνC,hWeak,hp,hCenter,_hArc,hAtom,_hCon,_hEq,_hSum,_hCount⟩ :=
    B.actual_same_positive_depth_limit_has_exact_finite_original_concentration_budget
      hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hO hι hK hKO hd
  let ν := Measure.map (nativeHoferCircle r) D.measure
  letI : IsFiniteMeasure ν := hFin
  let l := fun n=>ψ (v n)+n₀
  let k := fun n=>σ (L.τ (l n))
  let ρ := fun n=>S.scale (k n)
  let b := fun n=>S.center (k n)
  let F' := F.reindex (fun n=>k n+S.tail)
  let a₀ := fun z=>(L.g z).1
  let H₀ := nativeHalfHorizontalDensity α X (fun p w=>J p w) L.v
  let U₀ := nativeHoferCROpenLeft
  let hU₀ := native_hofer_CR_open_left_isOpen
  have hPos := native_bishop_strict_actual_contact_positivity_nonnegative α J hStrict
  have hρ (n : ℕ) : 0<ρ n := S.scale_pos (k n)
  have hInjL : Injective l := fun _ _ he=>hMono.injective (congrArg (fun i=>σ (L.τ i)+S.tail) he)
  have hL : Tendsto l atTop atTop := hInjL.nat_tendsto_atTop
  obtain ⟨Bcap,hB,hCap⟩ := actual_native_bishop_same_selected_original_horizontal_density_scale_cap
    F hα hX hJ hJs hj hInj S
  have hCap' (n : ℕ) (y : P) (hy : y∈nativeHoferRoundDisk r) :
      |nativeHoferBishopOriginalHorizontal F' n y|≤Bcap/(ρ n)^2 :=
    hCap (k n) y (native_hofer_round_disk_subset_closed r hy)
  obtain ⟨hg,hu,hCR⟩ := L.actual_bounded_Cayley_same_original_strict_left_native_smooth_signed
    hr hj hEmb hInj hα hX hJ hJJ hJs
  have hv₀ : ContMDiffOn IP IE ∞ L.v U₀ := contMDiff_snd.comp_contMDiffOn hu
  have ha₀ : ContDiffOn ℝ ∞ a₀ U₀ := contDiff_fst.comp_contDiffOn hg
  have hLiteral (z : P) (hz : z∈U₀) : actualHoferDensity α L.v a₀ unitHoferCutoff.toFun z=H₀ z := by
    have ha := ((ha₀ z hz).contDiffAt (hU₀.mem_nhds hz)).differentiableAt (by simp)
    have h := actual_hofer_density_identity α hα X hX (J (L.v z)) L.v hU₀ hv₀ a₀ (fun _=>1) z hz ha
      (differentiableAt_const (c:=(1:ℝ))) (hCR z hz)
    simpa [unitHoferCutoff,H₀,nativeHalfHorizontalDensity] using h
  have hPoint (z : P) (hz : z∈U₀) :
      Tendsto (fun n=>nativeHoferBishopSameCayleyUnitDensity F' b ρ A n z) atTop (𝓝 (H₀ z)) := by
    rw [←hLiteral z hz]
    exact (L.actual_bounded_Cayley_same_original_unit_density_tendsto
      hr hj hEmb hInj hα hX hJ hJJ hJs z hz).comp hL
  obtain ⟨hEI,hNon,hFormula⟩ := actual_native_bishop_same_circle_atom_local_horizontal_defect_iterated_weighted_limits
    F' hr hα hX hJJ hPos hO hι hK hKO b ρ hρ hScale A ν hSupp hWeak p hp hCenter hB hCap' H₀ hPoint
  exact ⟨R₀,hR₀,n₀,ψ,g₀,ε,hε,hεR,η,hη,hSame,hc,hLo,hEA,hEC,
    v,D,p,hv,hMono,hScale,hFin,hSupp,hνC,hWeak,hp,hCenter,hAtom,hEI,hNon,hFormula⟩

end NativeBishopActualRegularOriginWindow

#print axioms NativeBishopActualRegularOriginWindow.actual_same_positive_depth_halfplane_has_same_source_local_horizontal_defect_formula
end CannasHarness.Smooth.Ch11HoferNativeBubble

