import CannasHarness.Chapter11HoferNativeMovingArcGreenDefect

/-! The pole height is a fixed multiple of the selected scale. Increasing
that fixed multiple recovers every strict threshold below the full limiting
arc action, rather than just a universal fraction of that action. No
boundary measure limit, energy quantization or depth hypothesis is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_selected_scale_horizontal_area_exceeds_arc_threshold
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hK : IsCompact K) (hKU : K⊆U)
    (m : ℕ→ℕ) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    {ε c₀ : ℝ} (hε : 0≤ε) (hc₀ : 0<c₀)
    (hAct : Tendsto (fun n=>nativeHoferOriginalArcContactAction α (F.projection (m n))
      (nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n))) ε) atTop (𝓝 c₀))
    (q : ℝ) (hq : q<c₀) :
    let C := nativeFixedCharacteristicContactArea α ι K
    let a := 1+32*ε*c₀/(c₀-q)
    let ℓ := max 2 (24*(C+1)/(c₀-q))
    let p := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n)) 0
    0<a ∧ 2≤ℓ ∧
      ∀ᶠ n in atTop,q<∫ x in ball (p n) (ℓ*(a*ρ n))∩nativeHoferRoundDisk r,
        nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection (m n)) x := by
  let C := nativeFixedCharacteristicContactArea α ι K
  let s := c₀-q
  let a := 1+32*ε*c₀/s
  let ℓ := max 2 (24*(C+1)/s)
  let c := (a/(a+4*ε))^2
  let t := (4*ε)/(a+4*ε)
  let p := fun n=>nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n)) 0
  let act := fun n=>nativeHoferOriginalArcContactAction α (F.projection (m n))
    (nativeHoferOriginalCayleySeamArc r (ρ n) (nativeCayleyRadialDir (b n))) ε
  let I := fun n=>∫ x in ball (p n) (ℓ*(a*ρ n))∩nativeHoferRoundDisk r,
    nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection (m n)) x
  have hs : 0<s := sub_pos.mpr hq
  have ha : 0<a := by dsimp only [a]; positivity
  have hDen : 0<a+4*ε := by positivity
  have hℓ : 2≤ℓ := le_max_left _ _
  have hℓ₀ : 0<ℓ := by linarith
  have hC : 0≤C :=
    (actual_native_bishop_original_disk_horizontal_area_measure_whole_cap
      F hr hα hX hPos hU hι hK hKU (m 0)).1
  have hChoice : 32*ε*c₀≤s*a := by
    have he : s*a=s+32*ε*c₀ := by dsimp only [a]; field_simp [hs.ne']
    rw [he]
    linarith
  have hLoss : t*c₀≤s/8 := by
    change (4*ε)/(a+4*ε)*c₀≤s/8
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hDen).mpr
    calc
      _=(32*ε*c₀)/8 := by ring
      _≤(s*a)/8 := div_le_div_of_nonneg_right hChoice (by norm_num)
      _≤(s/8)*(a+4*ε) := by nlinarith only [mul_nonneg hs.le hε]
  have hEq : a/(a+4*ε)=1-t := by
    dsimp only [t]
    field_simp [hDen.ne']
    ring
  have hc : 0<c := sq_pos_of_pos (div_pos ha hDen)
  have hc₁ : c≤1 := by
    have h := (div_le_iff₀ hDen).mpr (show a≤1*(a+4*ε) by linarith)
    simpa only [one_pow] using (sq_le_sq₀ (div_pos ha hDen).le (by norm_num : (0:ℝ)≤1)).mpr h
  have hWeight : c₀-s/4≤c*c₀ := by
    have h : 1-2*t≤c := by dsimp only [c]; rw [hEq]; nlinarith only [sq_nonneg t]
    nlinarith only [mul_le_mul_of_nonneg_right h hc₀.le,hLoss]
  have hTail : (6/ℓ)*C≤s/4 := by
    have hLarge : 24*(C+1)≤ℓ*s := (div_le_iff₀ hs).mp (le_max_right _ _)
    rw [div_mul_eq_mul_div]
    refine (div_le_iff₀ hℓ₀).mpr ?_
    nlinarith only [hLarge]
  change 0<a ∧ 2≤ℓ ∧ ∀ᶠ n in atTop,q<I n
  refine ⟨ha,hℓ,?_⟩
  have hNear : c₀-s/4<c₀ := by linarith
  filter_upwards [hAct.eventually (Ioi_mem_nhds hNear)] with n hn
  have hn' : c₀-s/4<act n := hn
  have hBound : c*act n≤I n+(6/ℓ)*C :=
    actual_native_bishop_original_arc_controls_same_scale_horizontal_area
      F hr hα hX hJJ hPos hU hι hK hKU (m n) (b n) (hρ n) hε ha hℓ
  have hA : c*(c₀-s/4)<c*act n := mul_lt_mul_of_pos_left hn' hc
  have hB : c*(s/4)≤s/4 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc₁ (by positivity : 0≤s/4)
  nlinarith only [hA,hB,hWeight,hBound,hTail,show s=c₀-q from rfl,hs]

#print axioms actual_native_bishop_selected_scale_horizontal_area_exceeds_arc_threshold
end CannasHarness.Smooth.Ch11HoferNativeBubble

