import CannasHarness.Chapter11HoferNativeBishopFarNativeSmoothFiniteEnergy
import CannasHarness.Chapter11HoferNativeBishopHorizontalizedTangentContinuity
import CannasHarness.Chapter11HoferNativeEntirePlaneZeroHorizontalConstancy

/-! The original actual far-affine limit is now a smooth nonconstant
finite-energy plane, so its own Log-Polar end has a genuine
positive action limit and gives a nonconstant positive-period
Reeb integral curve. No existence of the input Bishop family or
other blow-up branch is assumed proved. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20500000
set_option synthInstance.maxHeartbeats 1240000
noncomputable section
open Set Filter Metric Function Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferHalfStrip
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "Y" => ℝ×V
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,P)
local notation "TB" => TangentBundle IE M
variable [T2Space M] [CompactSpace M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_same_fixed_far_limit_positive_action_closed_Reeb_orbit
    (Bishop : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hInj : Injective j)
    (S : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (Bishop.projection n) (Bishop.height n)))
    (κ : ℕ→ℕ) (g : P→Y) (hg : Continuous g) (v : P→M)
    (hW : ∀ x : P,Nonempty (NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g x))
    (hWhole : NativeBishopActualWholePlaneC1 (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g v α X J)
    (hLower : (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p : M,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hPos : ∀ p w,Form.eval₁ α p w=0→w≠0→0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀) :
    let u := fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let a := fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let U := fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r
    let b := fun z=>(g z).1
    NativeBishopActualWholePlaneSmooth j u a U g v α X J ∧
      (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖ ∧ actualOpenDomainHoferEnergy α v b univ<(∞:ℝ≥0∞) ∧
      ∃ (L : ℝ) (γ : ℝ→M),0<L ∧
        Tendsto (nativeHalfSliceAction α (v∘nativeHoferLogPolar)) atTop (𝓝 L) ∧
        IsMIntegralCurve (I:=IE) γ X.atPoint ∧ Function.Periodic γ L ∧ (∃ t,γ t≠γ 0) := by
  intro _ _ _ b
  have hNonneg := native_horizontal_strict_J_nonnegative α J hPos
  obtain ⟨hs,hD,⟨z,hz⟩,_,_,hEL,hLC,hCap⟩ :=
    actual_native_bishop_same_fixed_far_C1_lift_smooth_finite_energy Bishop hr j hj hInj S κ
      g hg v hW hWhole hLower hα hX hJ hJJ hJs hNonneg hV hι hK hKV
  have hFin : actualOpenDomainHoferEnergy α v b univ<(∞:ℝ≥0∞) :=
    hEL.trans_lt (hLC.trans_lt hCap)
  let JH := nativeBishopHorizontalizedJ α X J
  have hJC : Continuous (fun w : TB=>(⟨w.proj,JH w.proj w.2⟩ : TB)) :=
    native_bishop_actual_horizontalized_total_J_continuous α X J hJs
  have hJJ' (p : M) (w : E) (hw : Form.eval₁ α p w=0) : JH p (JH p w)=-w := by
    change nativeBishopHorizontalizedJ α X J p (nativeBishopHorizontalizedJ α X J p w)=-w
    rw [native_bishop_horizontalized_J_same_on_contact α X J p w hw,
      native_bishop_horizontalized_J_same_on_contact α X J p (J p w) (hJ p w hw)]
    exact hJJ p w hw
  have hPos' (p : M) (w : E) (hw : Form.eval₁ α p w=0) (hn : w≠0) :
      0<Form.eval₂ (Form.exteriorDerivative α) p w (JH p w) := by
    change 0<Form.eval₂ (Form.exteriorDerivative α) p w (nativeBishopHorizontalizedJ α X J p w)
    rw [native_bishop_horizontalized_J_same_on_contact α X J p w hw]
    exact hPos p w hw hn
  let F₀ : NativeWholePlaneCRMap α X (fun p w=>JH p w) :=
    ⟨v,b,contMDiff_snd.comp hs.native_smooth,contDiff_fst.comp hs.observed_smooth,
      fun x=>native_bishop_horizontalized_preserves_actual_CR α X hX J v b x (hs.original_C1.signed_native_CR x)⟩
  exact ⟨hs,hD,hFin,
    actual_finite_hofer_native_given_nonconstant_entire_plane_reeb_orbit
      α hα X hX JH hJC hJJ' hPos' F₀ hFin ⟨z,0,hz⟩⟩

theorem actual_native_bishop_given_far_C0_diagonal_positive_action_closed_Reeb_orbit
    (Bishop : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (hInj : Injective j)
    (S : NativeHoferUnweightedDiskSelection r (fun n=>
      nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (Bishop.projection n) (Bishop.height n)))
    (κ : ℕ→ℕ) (g : P→Y) (hg : Continuous g)
    (hC0 : TendstoLocallyUniformly (fun n=>nativeBishopAffineObserved j
      (Bishop.projection (κ n+S.tail)) (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))) g atTop)
    (hW : ∀ x : P,Nonempty (NativeBishopActualProjectedC0Window (E:=E) j
      (fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n)))
      (fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r) g x))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p : M,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hPos : ∀ p w,Form.eval₁ α p w=0→w≠0→0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {V₀ : Set P} (hV : IsOpen V₀) (hι : ContMDiffOn IP IE ∞ ι V₀)
    (hK : IsCompact K) (hKV : K⊆V₀) :
    let u := fun n=>nativeBubbleProjection (Bishop.projection (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let a := fun n=>nativeBubbleCenteredHeight (Bishop.height (κ n+S.tail)) (S.center (κ n)) (S.scale (κ n))
    let U := fun n=>nativeBubbleAffine (S.center (κ n)) (S.scale (κ n)) ⁻¹' nativeHoferRoundDisk r
    let b := fun z=>(g z).1
    ∃ v : P→M,
      NativeBishopActualWholePlaneSmooth j u a U g v α X J ∧
      (1:ℝ)/2≤‖fderiv ℝ g (0:P)‖ ∧ actualOpenDomainHoferEnergy α v b univ<(∞:ℝ≥0∞) ∧
      ∃ (L : ℝ) (γ : ℝ→M),0<L ∧
        Tendsto (nativeHalfSliceAction α (v∘nativeHoferLogPolar)) atTop (𝓝 L) ∧
        IsMIntegralCurve (I:=IE) γ X.atPoint ∧ Function.Periodic γ L ∧ (∃ t,γ t≠γ 0) := by
  intro _ _ _ b
  obtain ⟨v,hWhole,hLower⟩ := actual_native_bishop_upgrade_given_far_C0_diagonal_whole_plane_C1
    Bishop hr j hj hInj S κ g hg hC0 hW hα hX hJ hJJ hJs
    (native_horizontal_strict_J_nonnegative α J hPos) hV hι hK hKV
  exact ⟨v,actual_native_bishop_same_fixed_far_limit_positive_action_closed_Reeb_orbit
    Bishop hr j hj hInj S κ g hg v hW hWhole hLower hα hX hJ hJJ hJs hPos hV hι hK hKV⟩

#print axioms actual_native_bishop_same_fixed_far_limit_positive_action_closed_Reeb_orbit
#print axioms actual_native_bishop_given_far_C0_diagonal_positive_action_closed_Reeb_orbit
end CannasHarness.Smooth.Ch11HoferNativeBubble
