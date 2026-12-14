import CannasHarness.Chapter11HoferNativeBishopFarC1HoferEnergyCap
import CannasHarness.Chapter11HoferNativeIntrinsicTargetEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19700000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Metric Manifold Function Topology MeasureTheory
open scoped ContDiff Topology Manifold ENNReal CannasHarness.Smooth.Ch11HoferNativeBubble
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeBubble Ch11HoferNativeBoundary
  Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
local notation "P" => ℝ×ℝ

theorem actual_audit_far_affine_intrinsic_full_hofer_cutoff_suprema
    {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
    {r : ℝ} {ι : P→M} {K : Set P}
    (Bishop : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ j) (hInj : Injective j)
    (S : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (Bishop.projection n) (Bishop.height n)))
    (κ : ℕ→ℕ) (g : P→ℝ×V) (v : P→M)
    (hW : ∀ x : P,Nonempty (NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g x))
    (hWhole : NativeBishopActualWholePlaneC1 (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g v α X J)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀) :
    let u := fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let a := fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let U := fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r
    let b := fun z=>(g z).1
    let cap := ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)
    let d := fun (c : AdmissibleHoferCutoff) (z : P)=>Form.eval₂ (Form.pullback (E:=P) (fun y=>(b y,v y))
      (Form.exteriorDerivative (fun p : ℝ×M=>c.toFun p.1 • Form.pullback (E:=ℝ×E) Prod.snd α p)))
        z (1,0) (0,1)
    let e₀ := ⨆ c : AdmissibleHoferCutoff,∫⁻ z,ENNReal.ofReal (d c z) ∂volume
    let e₁ := ⨆ c : {c : AdmissibleHoferCutoff //
        ∃ R : ℝ,0≤R ∧ (∀ x≤-R,c.toFun x=0) ∧ (∀ x : ℝ,R≤x→c.toFun x=1)},
      ∫⁻ z,ENNReal.ofReal (d c.1 z) ∂volume
    let L := liminf (fun n=>actualOpenDomainHoferEnergy α (u n) (a n) (U n)) atTop
    e₀=e₁ ∧ e₀≤L ∧ L≤cap ∧ cap<(∞:ℝ≥0∞) ∧
    ((ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,E) ∞ v ∧ ContDiff ℝ ∞ b)→actualOpenDomainHoferEnergy α v b univ=e₀) := by
  intro u a U b cap d e₀ e₁ L
  obtain ⟨hEq,hLe,hCap,hFin,hSm⟩ := actual_native_bishop_same_far_C1_whole_plane_hofer_suprema_bounded
    Bishop hr j hj hInj S κ g v hW hWhole hα hX hPos hV hι hK hKV
  have hv : ContMDiff 𝓘(ℝ,P) 𝓘(ℝ,E) 1 v := contMDiff_snd.comp hWhole.native_C1
  have hb : ContDiff ℝ 1 b := contDiff_fst.comp hWhole.observed_C1
  have h0 : e₀=nativeFirstOrderHoferEnergy α v b univ := by
    rw [←native_symplectization_hofer_energy_eq_first_order_of_C1 α hα v b univ hv hb]
    unfold nativeSymplectizationHoferEnergy e₀ d nativeSymplectizationHoferDensity nativeSymplectizationHoferCutoffForm
    simp only [Measure.restrict_univ,domainS,domainT]
  have h1 : e₁=nativeEndNormalizedFirstOrderHoferEnergy α v b univ := by
    unfold nativeEndNormalizedFirstOrderHoferEnergy e₁
    simp only [Measure.restrict_univ]
    apply iSup_congr
    intro c
    apply lintegral_congr
    intro z
    exact congrArg ENNReal.ofReal (native_symplectization_hofer_density_is_actual_first_jet α hα v b c.1 z
      ((hv z).mdifferentiableAt (by simp)) (hb.differentiable (by simp) z))
  exact ⟨h0.trans (hEq.trans h1.symm),h0.trans_le hLe,hCap,hFin,fun hs=>(hSm hs).trans h0.symm⟩

#print axioms actual_audit_far_affine_intrinsic_full_hofer_cutoff_suprema
