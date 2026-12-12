import CannasHarness.Chapter11HoferNativeBishopCayleyPrechartNormalHeightJet

/-! The regularity diagnostic can be tested on the actual uncharted
normal height derivative. A singular cluster forces that derivative
to tend to zero under an explicit bounded true filling tangent.
No lower bound or speed bound is assumed to follow from the family. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Metric Filter Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_Cayley_regular_seed_from_prechart_normal_height_gap
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (z : P) (hz : z.1=0) (height : ℝ) (σ : ℕ→ℕ) (c : P)
    {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V) (hKV : K⊆V) (hc : c∈K)
    (hLim : Tendsto (fun n=>nativeHoferBishopCayleyFillingSeed F b ρ z (σ n)) atTop (𝓝[K] c))
    (η L : ℝ) (hη : 0<η) (hL : 0<L)
    (hHeight : ∀ᶠ n in atTop,
      let a := nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)
      let k := fun x=>nativeHoferBishopCayleyFillingSeed F b ρ x (σ n)
      ‖fderiv ℝ k z domainT‖≤L ∧ η≤|fderiv ℝ a z domainS|) :
    η/(2*L)≤nativeCharacteristicColumnMax α ι c ∧
      c∈nativeCharacteristicRegularPatch α ι V := by
  apply actual_native_bishop_Cayley_detect_regular_seed_from_true_tangential_jet F hα
    b ρ z σ c hV hι hKV hc hLim η L hη hL
  filter_upwards [hHeight] with n hn
  have h := (actual_native_bishop_Cayley_prechart_seam_normal_height_eq_tangent_contact
    F hr hα hX hJ₂ b ρ hρ height (σ n) z hz hV hι hKV).2
  exact ⟨hn.1,h ▸ hn.2⟩

theorem actual_native_bishop_Cayley_singular_seed_has_prechart_normal_height_zero
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ) (n : ℕ)
    (z : P) (hz : z.1=0) {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V) (hKV : K⊆V)
    (hSing : let k := nativeHoferBishopCayleyFillingSeed F b ρ z n
      ∀ w : P,Form.eval₁ α (ι k) (mfderiv IP IE ι k w)=0) :
    fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height n) z domainS=0 :=
  (actual_native_bishop_Cayley_prechart_seam_normal_height_eq_tangent_contact F hr hα hX hJ₂
    b ρ hρ height n z hz hV hι hKV).2.trans (hSing _)

theorem actual_native_bishop_Cayley_singular_seed_limit_prechart_normal_height_decay
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (z : P) (hz : z.1=0) (height : ℝ) (σ : ℕ→ℕ) (c : P)
    {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V) (hKV : K⊆V) (hc : c∈K)
    (hLim : Tendsto (fun n=>nativeHoferBishopCayleyFillingSeed F b ρ z (σ n)) atTop (𝓝[K] c))
    (hSing : ∀ w : P,Form.eval₁ α (ι c) (mfderiv IP IE ι c w)=0)
    (L : ℝ) (hL : ∀ᶠ n in atTop,
      ‖fderiv ℝ (fun x=>nativeHoferBishopCayleyFillingSeed F b ρ x (σ n)) z domainT‖≤L) :
    Tendsto (fun n=>fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)) z domainS)
      atTop (𝓝 0) := by
  let g n := fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n)) z domainS
  let k n := nativeHoferBishopCayleyFillingSeed F b ρ z (σ n)
  let C := nativeCharacteristicColumnMax α ι
  have hCol : Tendsto (fun n=>C (k n)) atTop (𝓝 0) :=
    actual_native_bishop_Cayley_singular_seed_limit_columns_decay F hα b ρ z σ c hV hι hKV hc hLim hSing
  have hHigh : Tendsto (fun n=>2*L*C (k n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=2*L)).mul hCol
  have hBound : ∀ᶠ n in atTop,‖g n‖≤2*L*C (k n) := by
    filter_upwards [hL] with n hn
    let w := fderiv ℝ (fun x=>nativeHoferBishopCayleyFillingSeed F b ρ x (σ n)) z domainT
    have hEq : g n=Form.eval₁ α (ι (k n)) (mfderiv IP IE ι (k n) w) :=
      (actual_native_bishop_Cayley_prechart_seam_normal_height_eq_tangent_contact
        F hr hα hX hJ₂ b ρ hρ height (σ n) z hz hV hι hKV).2
    have hC : 0≤C (k n) := (abs_nonneg _).trans (le_max_left _ _)
    rw [hEq,Real.norm_eq_abs]
    exact (actual_native_hofer_characteristic_evaluation_le_two_column_max α ι (k n) w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤2)) hC)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hHigh
    (Eventually.of_forall (fun n=>norm_nonneg (g n))) hBound

#print axioms actual_native_bishop_Cayley_regular_seed_from_prechart_normal_height_gap
#print axioms actual_native_bishop_Cayley_singular_seed_has_prechart_normal_height_zero
#print axioms actual_native_bishop_Cayley_singular_seed_limit_prechart_normal_height_decay
end CannasHarness.Smooth.Ch11HoferNativeBoundary
