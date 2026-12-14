import CannasHarness.Chapter11HoferNativeGivenOriginalArcActionAtom

/-! The actual reflected window, native strict-left limit and selected
original disks are fixed first. The true common-angle Stieltjes law is
then constructed on a refinement of precisely those same original
disks. Their source circle horizontal concentration sites and atom
weights are identified without a horizontal weak-limit assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 31000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal BigOperators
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

theorem actual_same_positive_depth_limit_has_exact_finite_original_concentration_budget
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
      let ρ := fun n=>S.scale (m n)
      let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (S.center (m n)))
      let a := fun z=>(B.originChart (g z)).1
      let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
      let H₀ := nativeHalfHorizontalDensity α X (fun y w=>J y w) L.v
      let M₀ := ∫⁻ z in nativeHoferCROpenLeft,ENNReal.ofReal (H₀ z) ∂volume
      EqOn (fun z=>B.originChart (g z)) L.trueOriginCayleyLimit
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      0<c₀ ∧ 2*ε*η≤c₀ ∧ ENNReal.ofReal c₀≤M₀ ∧ M₀≤ENNReal.ofReal C ∧
      ∃ (v : ℕ→ℕ) (D : StieltjesFunction ℝ) (p : P),
        let ν := Measure.map (nativeHoferCircle r) D.measure
        let u := fun n=>F.projection (m (v n)+S.tail)
        let H := fun n=>nativeHalfHorizontalDensity α X (fun y w=>J y w) (u n)
        StrictMono v ∧ StrictMono (fun n=>m (v n)+S.tail) ∧ Tendsto (ρ∘v) atTop (𝓝 0) ∧
        IsFiniteMeasure ν ∧ ν (nativeRoundBoundary r)ᶜ=0 ∧ ν univ≤ENNReal.ofReal C ∧
        nativeHoferCircleActionWeakLimit (fun n=>nativeHoferOriginalCircleContactMeasure α (u n) (e (v n))) ν ∧
        p∈nativeRoundBoundary r ∧ Tendsto (fun n=>e (v n) 0) atTop (𝓝 p) ∧
        Tendsto (fun n=>nativeHoferOriginalArcContactAction α (u n) (e (v n)) ε) atTop (𝓝 c₀) ∧
        c₀≤ν.real {p} ∧ nativeHoferOriginalHorizontalConcentratesAtLeast r H p c₀ ∧
        (∀ x∈nativeRoundBoundary r,∀ s : ℝ,
           nativeHoferOriginalHorizontalConcentratesAtLeast r H x s↔s≤ν.real {x}) ∧
        (∀ T : Finset P,(T:Set P)⊆nativeRoundBoundary r→∀ s : P→ℝ,
          (∀ x∈T,nativeHoferOriginalHorizontalConcentratesAtLeast r H x (s x))→(∑ x∈T,s x)≤C) ∧
        (∀ s>0,∃ T : Finset P,
          (T:Set P)={x∈nativeRoundBoundary r | nativeHoferOriginalHorizontalConcentratesAtLeast r H x s} ∧
          T.card≤⌊C/s⌋₊) := by
  obtain ⟨R,hR,n₀,ψ,g,ε,hε,hεR,η,hη,hMono,hScale,hSame,hAct,hc₀,hLo,hLimit,hLimitCap,_⟩ :=
    B.actual_same_positive_depth_original_strict_left_limit_horizontal_area_ge_seam_action
      hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hO hι hK hKO hd
  let m := fun n=>σ (L.τ (ψ n+n₀))
  let m₀ := fun n=>m n+S.tail
  let b := fun n=>S.center (m n)
  let ρ := fun n=>S.scale (m n)
  let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n))
  let a := fun z=>(B.originChart (g z)).1
  let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
  let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection (m₀ n)) (e n)
  have hPos := native_bishop_strict_actual_contact_positivity_nonnegative α J hStrict
  have hρ (n : ℕ) : 0<ρ n := S.scale_pos (m n)
  obtain ⟨t,D,ht,hOrig,hN,hSupp,hCap,hW⟩ :=
    actual_native_bishop_source_circle_contact_measures_have_weak_subsequence
      F hr hα hX hJJ hPos hO hι hK hKO m₀ hMono b ρ hρ
  let ν := Measure.map (nativeHoferCircle r) D.measure
  letI : IsFiniteMeasure ν := hN
  have hRound (n : ℕ) : e n 0∈nativeRoundBoundary r :=
    (actual_native_bishop_original_Cayley_seam_arc_positive_orientation hr (hρ n)
      (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit _)).2.1 (mem_univ 0)
  obtain ⟨p,_hp,t',ht',hCenter⟩ := (native_original_round_boundary_isClosed_isCompact hr).2.tendsto_subseq
    (fun n=>hRound (t n))
  let v := t∘t'
  have hv : StrictMono v := ht.comp ht'
  have hW' : nativeHoferCircleActionWeakLimit (fun n=>μ (v n)) ν :=
    fun f hf h₀ h₁=>(hW f hf h₀ h₁).comp ht'.tendsto_atTop
  have hScale' : Tendsto (ρ∘v) atTop (𝓝 0) := hScale.comp hv.tendsto_atTop
  have hAct' : Tendsto (fun n=>nativeHoferOriginalArcContactAction α
      (F.projection (m₀ (v n))) (e (v n)) ε) atTop (𝓝 c₀) := hAct.comp hv.tendsto_atTop
  obtain ⟨hp,hAt⟩ := actual_native_bishop_limit_of_given_shrinking_arc_action_le_true_atom F
    hr hα hX hJJ hPos (m₀∘v) (b∘v) (ρ∘v) (fun n=>hρ (v n))
    hScale' ν hW' p hCenter hε.le hc₀.le hAct'
  let H := fun n=>nativeHoferBishopOriginalHorizontal F (m₀ (v n))
  have hEq (x : P) (hx : x∈nativeRoundBoundary r) (s : ℝ) :
      nativeHoferOriginalHorizontalConcentratesAtLeast r H x s↔s≤ν.real {x} :=
    actual_native_bishop_original_horizontal_concentration_threshold_iff_true_circle_atom F
      hr hα hX hJJ hPos hO hι hK hKO (m₀∘v) (b∘v) (ρ∘v) (fun n=>hρ (v n)) ν hSupp hW' x hx s
  obtain ⟨hsum,hCount⟩ :=
    actual_native_bishop_original_horizontal_circle_concentration_finite_budget F hr hα hX hJJ
      hPos hO hι hK hKO (m₀∘v) (b∘v) (ρ∘v) (fun n=>hρ (v n)) ν hSupp hW' hCap
  exact ⟨R,hR,n₀,ψ,g,ε,hε,hεR,η,hη,hSame,hc₀,hLo,hLimit,hLimitCap,
    v,D,p,hv,hOrig.comp ht',hScale',hN,hSupp,hCap,hW',hp,hCenter,hAct',hAt,
    (hEq p hp c₀).mpr hAt,hEq,hsum,hCount⟩

end NativeBishopActualRegularOriginWindow

#print axioms NativeBishopActualRegularOriginWindow.actual_same_positive_depth_limit_has_exact_finite_original_concentration_budget
end CannasHarness.Smooth.Ch11HoferNativeBubble

