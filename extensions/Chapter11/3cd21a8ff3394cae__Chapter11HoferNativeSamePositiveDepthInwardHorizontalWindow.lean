import CannasHarness.Chapter11HoferNativeSelectedOriginalDensityCap
import CannasHarness.Chapter11HoferNativeOriginalShallowHorizontalExcision

/-! Same genuine positive-depth window and same underlying selected
original disks: every strict threshold below the actual positive arc
action limit is attained in a moving O(ρ) neighborhood after deleting
the boundary slice of width δρ for one fixed δ>0. This is not a
no-concentration, boundary exclusion or closed-orbit statement. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory Topology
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

theorem actual_same_positive_depth_original_inward_selected_scale_preserves_arc_threshold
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
      let H := fun n=>nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection (m n+S.tail))
      StrictMono (fun n=>m n+S.tail) ∧ (∀ n,0<ρ n ∧ e n 0∈nativeRoundBoundary r) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      EqOn (fun z=>B.originChart (g z)) L.trueOriginCayleyLimit
        (closedBall (0:P) (R/128)∩nativeBishopClosedCayleyLeft) ∧
      Tendsto (fun n=>nativeHoferOriginalArcContactAction α (F.projection (m n+S.tail)) (e n) ε)
        atTop (𝓝 c₀) ∧ 0<c₀ ∧ 2*ε*η≤c₀ ∧
      ∃ Bcap≥0,(∀ n,∀ x∈nativeHoferRoundClosedDisk r,|H n x|≤Bcap/(ρ n)^2) ∧
      ∀ q<c₀,
        let mid := (q+c₀)/2
        let d := 1+32*ε*c₀/(c₀-mid)
        let ℓ := max 2 (24*(C+1)/(c₀-mid))
        let w := ℓ*d
        let δ := min 1 ((c₀-q)/(64*w*(Bcap+1)))
        0<w ∧ 0<δ ∧ Tendsto (fun n=>w*ρ n) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,q<∫ x in (ball (e n 0) (w*ρ n)∩nativeHoferRoundDisk r)∩
            {y | δ*ρ n≤nativeHoferOriginalInwardDepth r y},H n x := by
  obtain ⟨R,hR,n₀,ψ,g,ε,hε,hεR,η,hη,hMono,hCenter,hScale,hSame,hAction,hc₀,hLo,hOrig⟩ :=
    B.actual_same_positive_depth_original_selected_scale_preserves_full_arc_threshold
      hr hj hEmb hInj hα hX hJ hJJ hJs hStrict hO hι hK hKO hd
  obtain ⟨Bcap,hB,hCap⟩ :=
    actual_native_bishop_same_selected_original_horizontal_density_scale_cap F hα hX hJ hJs hj hInj S
  let C := nativeFixedCharacteristicContactArea α ι K
  let m := fun n=>σ (L.τ (ψ n+n₀))
  let ρ := fun n=>S.scale (m n)
  let e := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (S.center (m n)))
  let a := fun z=>(B.originChart (g z)).1
  let c₀ := ∫ t in -ε..ε,fderiv ℝ a ((0,t):P) domainS
  let H := fun n=>nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection (m n+S.tail))
  have hPos := native_bishop_strict_actual_contact_positivity_nonnegative α J hStrict
  refine ⟨R,hR,n₀,ψ,g,ε,hε,hεR,η,hη,hMono,hCenter,hScale,hSame,hAction,hc₀,hLo,
    Bcap,hB,fun n=>hCap (m n),?_⟩
  intro q hq
  let mid := (q+c₀)/2
  let d := 1+32*ε*c₀/(c₀-mid)
  let ℓ := max 2 (24*(C+1)/(c₀-mid))
  let w := ℓ*d
  let δ := min 1 ((c₀-q)/(64*w*(Bcap+1)))
  have hMid : mid<c₀ := by dsimp only [mid]; linarith
  obtain ⟨hD,hℓ,hW,hFull⟩ := hOrig mid hMid
  have hℓ₀ : 0<ℓ := (show (0:ℝ)<2 by norm_num).trans_le hℓ
  have hW₀ : 0<w := mul_pos hℓ₀ hD
  have hGap : 0<c₀-q := sub_pos.mpr hq
  have hPlus : 0<Bcap+1 := by linarith
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hGap (by positivity))
  have hLoss : 16*w*δ*Bcap≤(c₀-q)/4 := by
    have hCut : δ≤(c₀-q)/(64*w*(Bcap+1)) := min_le_right _ _
    calc
      _≤(16*w*((c₀-q)/(64*w*(Bcap+1))))*Bcap :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCut (by positivity)) hB
      _=((c₀-q)/4)*(Bcap/(Bcap+1)) := by field_simp [hW₀.ne',hPlus.ne']; ring
      _≤(c₀-q)/4 := by
        have hh := (div_le_iff₀ hPlus).mpr (show Bcap≤1*(Bcap+1) by linarith)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (by positivity : 0≤(c₀-q)/4)
  have hSmall : Tendsto (fun n=>w*ρ n) atTop (𝓝 0) := by
    change Tendsto (fun n=>(ℓ*d)*ρ n) atTop (𝓝 0)
    simp only [mul_assoc]
    exact hW
  change 0<w ∧ 0<δ ∧ Tendsto (fun n=>w*ρ n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop,q<∫ x in (ball (e n 0) (w*ρ n)∩nativeHoferRoundDisk r)∩
      {y | δ*ρ n≤nativeHoferOriginalInwardDepth r y},H n x
  refine ⟨hW₀,hδ,hSmall,?_⟩
  filter_upwards [hFull,hSmall.eventually (Iio_mem_nhds (show 0<r/4 by positivity))] with n hn hSmallN
  let T := ball (e n 0) (w*ρ n)∩nativeHoferRoundDisk r
  have hI : mid<∫ x in T,H n x := by
    change mid < ∫ x in ball (e n 0) ((ℓ*d)*ρ n)∩nativeHoferRoundDisk r,H n x
    rw [mul_assoc ℓ d (ρ n)]
    exact hn
  have hUpper : w*ρ n≤r/4 := (show w*ρ n<r/4 from hSmallN).le
  have hDisc : (∫ x in T,H n x)-16*w*δ*Bcap≤
      ∫ x in T∩{y | δ*ρ n≤nativeHoferOriginalInwardDepth r y},H n x :=
    (actual_native_bishop_original_shallow_horizontal_mass_and_inward_complement
      F hr hα hX hPos (m n+S.tail) (hCenter n).2 (hCenter n).1 hW₀.le hUpper hδ.le hB
      (fun x hx=>hCap (m n) x (native_hofer_round_disk_subset_closed r hx))).2
  have hMidEq : mid=(q+c₀)/2 := rfl
  change q<∫ x in T∩{y | δ*ρ n≤nativeHoferOriginalInwardDepth r y},H n x
  linarith only [hDisc,hLoss,hI,hGap,hMidEq]

end NativeBishopActualRegularOriginWindow
#print axioms NativeBishopActualRegularOriginWindow.actual_same_positive_depth_original_inward_selected_scale_preserves_arc_threshold
end CannasHarness.Smooth.Ch11HoferNativeBubble

