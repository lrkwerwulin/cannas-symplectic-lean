import CannasHarness.Chapter11HoferNativeBishopCayleyRegularSeedEntersTrueChart

/-! Compactness by itself supplies no lower bound for the contact
columns. Here a quantitative, honest test on the true tangential
filling jets supplies a lower bound and hence regularity of the
actual cluster point; a singular cluster makes the columns vanish.
Neither quantitative jet premise is inferred from the Bishop family. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22500000
set_option synthInstance.maxHeartbeats 1300000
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

omit [IsManifold IE ∞ M] in
theorem actual_native_hofer_characteristic_evaluation_le_two_column_max
    (α : Form E M 1) (ι : P→M) (k w : P) :
    |Form.eval₁ α (ι k) (mfderiv IP IE ι k w)|≤2*‖w‖*nativeCharacteristicColumnMax α ι k := by
  let A : P→L[ℝ]ℝ := (nativeHoferContactCovector α (ι k)).comp (nativeCharacteristicDiskDerivative (E:=E) ι k)
  let C := nativeCharacteristicColumnMax α ι k
  have hA (v : P) : A v=Form.eval₁ α (ι k) (mfderiv IP IE ι k v) :=
    native_hofer_contact_covector_apply _ _ _
  have hS : |A domainS|≤C := by
    rw [hA]
    exact le_max_left |nativeCharacteristicColumn α ι domainS k| |nativeCharacteristicColumn α ι domainT k|
  have hT : |A domainT|≤C := by
    rw [hA]
    exact le_max_right |nativeCharacteristicColumn α ι domainS k| |nativeCharacteristicColumn α ι domainT k|
  have hW : w.1 • domainS+w.2 • domainT=w := by ext <;> simp [domainS,domainT]
  have hw₁ : |w.1|≤‖w‖ := Real.norm_eq_abs w.1 ▸ norm_fst_le w
  have hw₂ : |w.2|≤‖w‖ := Real.norm_eq_abs w.2 ▸ norm_snd_le w
  have hExpand : A w=w.1*A domainS+w.2*A domainT := by
    calc
      A w=A (w.1 • domainS+w.2 • domainT) := congrArg A hW.symm
      _=w.1*A domainS+w.2*A domainT := by
        simp only [map_add,map_smul,smul_eq_mul]
  calc
    |Form.eval₁ α (ι k) (mfderiv IP IE ι k w)|=|w.1*A domainS+w.2*A domainT| := by rw [←hA w,hExpand]
    _≤|w.1*A domainS|+|w.2*A domainT| := abs_add_le _ _
    _≤‖w‖*C+‖w‖*C := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul hw₁ hS (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hw₂ hT (abs_nonneg _) (norm_nonneg _))
    _=2*‖w‖*C := by ring

theorem actual_native_bishop_Cayley_filling_jet_differentiable_at_true_seam
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (hr : 0<r) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (n : ℕ) (z : P) (hz : z.1=0) :
    DifferentiableAt ℝ (fun x=>nativeHoferBishopCayleyFillingSeed F b ρ x n) z := by
  let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  have hT : DifferentiableAt ℝ T z :=
    (native_cayley_left_hasFDerivAt hr (hρ n) (nativeCayleyRadialDir (b n)) z hz.le).differentiableAt
  have hIn : T z∈F.neighborhood n := F.roundClosed_subset n
    (actual_native_bishop_Cayley_closed_left_maps_true_disk hr (ρ n) (hρ n) (b n) hz.le)
  have hFill := ((F.filling_smooth n (T z) hIn).contDiffAt
    ((F.isOpen_neighborhood n).mem_nhds hIn)).differentiableAt (by simp)
  exact hFill.comp z hT

theorem actual_native_bishop_Cayley_detect_regular_seed_from_true_tangential_jet
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hα : α.IsSmooth)
    (b : ℕ→P) (ρ : ℕ→ℝ) (z : P) (σ : ℕ→ℕ) (c : P)
    {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U) (hKU : K⊆U) (hc : c∈K)
    (hLim : Tendsto (fun n=>nativeHoferBishopCayleyFillingSeed F b ρ z (σ n)) atTop (𝓝[K] c))
    (η L : ℝ) (hη : 0<η) (hL : 0<L)
    (hJet : ∀ᶠ n in atTop,
      let k := nativeHoferBishopCayleyFillingSeed F b ρ z (σ n)
      let w := fderiv ℝ (fun x=>nativeHoferBishopCayleyFillingSeed F b ρ x (σ n)) z domainT
      ‖w‖≤L ∧ η≤|Form.eval₁ α (ι k) (mfderiv IP IE ι k w)|) :
    η/(2*L)≤nativeCharacteristicColumnMax α ι c ∧
      c∈nativeCharacteristicRegularPatch α ι U := by
  let k n := nativeHoferBishopCayleyFillingSeed F b ρ z (σ n)
  let C := nativeCharacteristicColumnMax α ι
  have hC : Tendsto (fun n=>C (k n)) atTop (𝓝 (C c)) :=
    (((native_characteristic_column_max_continuousOn α hα ι hU hι).mono hKU) c hc).tendsto.comp hLim
  have hMargin : ∀ᶠ n in atTop,η/(2*L)≤C (k n) := by
    filter_upwards [hJet] with n hn
    let w := fderiv ℝ (fun x=>nativeHoferBishopCayleyFillingSeed F b ρ x (σ n)) z domainT
    have hC₀ : 0≤C (k n) := (abs_nonneg _).trans (le_max_left _ _)
    have hJ := actual_native_hofer_characteristic_evaluation_le_two_column_max α ι (k n) w
    have hh := hn.2.trans (hJ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn.1 (by norm_num : (0:ℝ)≤2)) hC₀))
    exact (div_le_iff₀ (by positivity : 0<2*L)).mpr (hh.trans_eq (mul_comm _ _))
  have hAt := le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=η/(2*L))) hC hMargin
  exact ⟨hAt,hKU hc,(native_characteristic_column_max_pos_iff α ι c).mp
    ((div_pos hη (by positivity)).trans_le hAt)⟩

theorem actual_native_bishop_Cayley_singular_seed_limit_columns_decay
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hα : α.IsSmooth)
    (b : ℕ→P) (ρ : ℕ→ℝ) (z : P) (σ : ℕ→ℕ) (c : P)
    {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U) (hKU : K⊆U) (hc : c∈K)
    (hLim : Tendsto (fun n=>nativeHoferBishopCayleyFillingSeed F b ρ z (σ n)) atTop (𝓝[K] c))
    (hSing : ∀ w : P,Form.eval₁ α (ι c) (mfderiv IP IE ι c w)=0) :
    Tendsto (fun n=>nativeCharacteristicColumnMax α ι (nativeHoferBishopCayleyFillingSeed F b ρ z (σ n)))
      atTop (𝓝 0) := by
  have hC : nativeCharacteristicColumnMax α ι c=0 := by
    unfold nativeCharacteristicColumnMax nativeCharacteristicColumn
    rw [hSing,hSing,abs_zero,max_self]
  rw [←hC]
  exact (((native_characteristic_column_max_continuousOn α hα ι hU hι).mono hKU) c hc).tendsto.comp hLim

#print axioms actual_native_hofer_characteristic_evaluation_le_two_column_max
#print axioms actual_native_bishop_Cayley_filling_jet_differentiable_at_true_seam
#print axioms actual_native_bishop_Cayley_detect_regular_seed_from_true_tangential_jet
#print axioms actual_native_bishop_Cayley_singular_seed_limit_columns_decay
end CannasHarness.Smooth.Ch11HoferNativeBoundary
