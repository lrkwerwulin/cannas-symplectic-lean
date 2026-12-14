import CannasHarness.Chapter11HoferNativeBishopSameRadialDepthDivergenceAffinePlane
import CannasHarness.Chapter11HoferNativeStrictPositiveEndPeriodicOrbit

/-! A true no-seam affine derivative estimate, using a single
smooth compact-target observation to measure the original maxima.
In particular the estimate does not assume a chart containing every
sample of the original disks, or any locally convergent derivatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 550000
noncomputable section
open Set Filter Metric Function Manifold Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "TB" => TangentBundle IE M

def nativeBishopAffineObservedSpeed (j : M→V) (d : TB) : ℝ :=
  ‖(show V from mfderiv IE IV j d.proj d.2)‖

theorem native_bishop_affine_observed_speed_continuous
    (j : M→V) (hj : ContMDiff IE IV ∞ j) :
    Continuous (nativeBishopAffineObservedSpeed (E:=E) j) := by
  exact ((tangentBundleModelSpaceHomeomorph IV).continuous.comp
    (hj.continuous_tangentMap (by simp))).snd.norm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_bishop_affine_observed_speed_smul
    (j : M→V) (p : M) (c : ℝ) (v : E) (hc : 0≤c) :
    nativeBishopAffineObservedSpeed (E:=E) j (⟨p,c • v⟩ : TB)=
      c*nativeBishopAffineObservedSpeed (E:=E) j (⟨p,v⟩ : TB) := by
  change ‖(show V from mfderiv IE IV j p (c • v))‖=c*‖(show V from mfderiv IE IV j p v)‖
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]

def nativeBishopAffineObserved
    (j : M→V) (u : P→M) (a : P→ℝ) (b : P) (ρ : ℝ) (z : P) : ℝ×V :=
  (nativeBubbleCenteredHeight a b ρ z,j (nativeBubbleProjection u b ρ z))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_bishop_affine_observed_hasFDerivAt
    (j : M→V) (u : P→M) (a : P→ℝ) (z : P)
    (hj : MDifferentiableAt IE IV j (u z)) (hu : MDifferentiableAt IP IE u z)
    (ha : DifferentiableAt ℝ a z) :
    HasFDerivAt (fun q=>(a q,j (u q)))
      ((fderiv ℝ a z).prod ((mfderiv IE IV j (u z)).comp (mfderiv IP IE u z))) z := by
  have hD : DifferentiableAt ℝ (j∘u) z := (hj.comp z hu).differentiableAt
  have he : fderiv ℝ (j∘u) z = (mfderiv IE IV j (u z)).comp (mfderiv IP IE u z) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp z hj hu
  exact ha.hasFDerivAt.prodMk (he ▸ hD.hasFDerivAt)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem native_bishop_observed_opNorm_cap_and_normalized_lower
    (j : M→V) (u : P→M) (a : P→ℝ) (z : P)
    (hj : MDifferentiableAt IE IV j (u z)) (hu : MDifferentiableAt IP IE u z)
    (ha : DifferentiableAt ℝ a z) :
    let D := fderiv ℝ (fun q=>(a q,j (u q))) z
    let G := nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) u a z
    ‖D‖≤2*G ∧ G≤2*‖D‖ := by
  let D := fderiv ℝ (fun q=>(a q,j (u q))) z
  let G := nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) u a z
  let C := nativeBubbleColumnSize (nativeBishopAffineObservedSpeed (E:=E) j) u a z
  have hD := (native_bishop_affine_observed_hasFDerivAt j u a z hj hu ha).fderiv
  have hcol (v : P) : D v=(fderiv ℝ a z v,(show V from mfderiv IE IV j (u z) (mfderiv IP IE u z v))) := by
    dsimp only [D]
    rw [hD]
    rfl
  have hUpper (v : P) : ‖D v‖≤C v := by
    rw [hcol,Prod.norm_mk]
    apply max_le
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have hLower (v : P) : C v≤2*‖D v‖ := by
    have h₁ : ‖fderiv ℝ a z v‖≤‖D v‖ := by
      calc
        _=‖(D v).1‖ := by rw [hcol]
        _≤_ := norm_fst_le _
    have h₂ : ‖(show V from mfderiv IE IV j (u z) (mfderiv IP IE u z v))‖≤‖D v‖ := by
      calc
        _=‖(D v).2‖ := by rw [hcol]
        _≤_ := norm_snd_le _
    change ‖fderiv ℝ a z v‖+‖(show V from mfderiv IE IV j (u z) (mfderiv IP IE u z v))‖≤2*‖D v‖
    simpa only [two_mul] using add_le_add h₁ h₂
  have hG : 0≤G := native_bubble_gradient_size_nonneg _ (fun _=>norm_nonneg _) _ _ _
  have hS : ‖domainS‖=1 := by norm_num [domainS,Prod.norm_def]
  have hT : ‖domainT‖=1 := by norm_num [domainT,Prod.norm_def]
  have hDs : ‖D domainS‖≤G := (hUpper _).trans (le_max_left _ _)
  have hDt : ‖D domainT‖≤G := (hUpper _).trans (le_max_right _ _)
  dsimp only
  constructor
  · apply D.opNorm_le_bound (by positivity)
    intro v
    have hv : v=v.1 • domainS+v.2 • domainT := by
      ext <;> simp [domainS,domainT]
    have h₁ : ‖v.1 • D domainS‖≤‖v‖*G := by
      rw [norm_smul]
      exact mul_le_mul (norm_fst_le v) hDs (norm_nonneg _) (norm_nonneg _)
    have h₂ : ‖v.2 • D domainT‖≤‖v‖*G := by
      rw [norm_smul]
      exact mul_le_mul (norm_snd_le v) hDt (norm_nonneg _) (norm_nonneg _)
    calc
      ‖D v‖=‖v.1 • D domainS+v.2 • D domainT‖ := by
        conv_lhs => rw [hv,D.map_add,D.map_smul,D.map_smul]
      _≤‖v.1 • D domainS‖+‖v.2 • D domainT‖ := norm_add_le _ _
      _≤‖v‖*G+‖v‖*G := add_le_add h₁ h₂
      _=(2*G)*‖v‖ := by ring
  · change max (C domainS) (C domainT)≤2*‖D‖
    apply max_le
    · exact (hLower _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [hS,mul_one] using D.le_opNorm domainS) (by norm_num))
    · exact (hLower _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [hT,mul_one] using D.le_opNorm domainT) (by norm_num))

variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_same_far_affine_observed_estimate
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (S : NativeHoferUnweightedDiskSelection r
      (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection n) (F.height n)))
    (n : ℕ) :
    let U := nativeBubbleAffine (S.center n) (S.scale n) ⁻¹' nativeHoferRoundDisk r
    let f := nativeBishopAffineObserved j (F.projection (n+S.tail)) (F.height (n+S.tail))
      (S.center n) (S.scale n)
    (f 0).1=0 ∧ (1:ℝ)/2≤‖fderiv ℝ f 0‖ ∧
      (∀ z∈U,DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖≤4) := by
  let b := S.center n
  let ρ := S.scale n
  let k := n+S.tail
  let D := nativeHoferRoundDisk r
  let U := nativeBubbleAffine b ρ ⁻¹' D
  let u := nativeBubbleProjection (F.projection k) b ρ
  let a := nativeBubbleCenteredHeight (F.height k) b ρ
  let G := nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j) u a
  let f := nativeBishopAffineObserved j (F.projection k) (F.height k) b ρ
  have hU : IsOpen U := native_bubble_open_preimage b ρ (native_hofer_round_disk_isOpen r)
  have hD : D⊆F.neighborhood k := (native_hofer_round_disk_subset_closed r).trans (F.roundClosed_subset k)
  have hC : ∀ z∈U,MDifferentiableAt IP IE u z ∧ DifferentiableAt ℝ a z := by
    intro z hz
    have hu := native_bubble_projection_smoothOn _ ((F.projection_smooth k).mono hD) b ρ
    have ha := native_bubble_height_smoothOn _ ((F.height_smooth k).mono hD) b ρ (F.height k b)
    exact ⟨((hu z hz).contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp),
      ((ha z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)⟩
  have hg (z : P) (hz : z∈U) : G z=ρ*nativeBubbleGradientSize
      (nativeBishopAffineObservedSpeed (E:=E) j) (F.projection k) (F.height k) (nativeBubbleAffine b ρ z) :=
    native_bubble_actual_gradient_size_scales _
      (native_bishop_affine_observed_speed_smul j) _ _ (F.isOpen_neighborhood k)
      (F.projection_smooth k) (F.height_smooth k) b (S.scale_pos n) (F.height k b) z (hD hz)
  have hb : nativeBubbleAffine b ρ (0:P)=b := by simp [nativeBubbleAffine]
  have h0 : (0:P)∈U := by
    change nativeBubbleAffine b ρ (0:P)∈D
    rw [hb]
    exact S.center_inside n
  have hDJ (z : P) : MDifferentiableAt IE IV j (u z) := hj.mdifferentiableAt (by simp)
  have hOrigin : G 0=1 := by
    rw [hg 0 h0,hb]
    exact S.center_normalized n
  have hLow := (native_bishop_observed_opNorm_cap_and_normalized_lower j u a 0
    (hDJ 0) (hC 0 h0).1 (hC 0 h0).2).2
  change G 0≤2*‖fderiv ℝ f 0‖ at hLow
  rw [hOrigin] at hLow
  change (f 0).1=0 ∧ (1:ℝ)/2≤‖fderiv ℝ f 0‖ ∧ _
  refine ⟨?_,by linarith,?_⟩
  · change (a 0)=0
    simp [a,nativeBubbleCenteredHeight,nativeBubbleHeight,hb]
  · intro z hz
    refine ⟨(native_bishop_affine_observed_hasFDerivAt j u a z
      (hDJ z) (hC z hz).1 (hC z hz).2).differentiableAt,?_⟩
    have hUpper := (native_bishop_observed_opNorm_cap_and_normalized_lower j u a z
      (hDJ z) (hC z hz).1 (hC z hz).2).1
    change ‖fderiv ℝ f z‖≤2*G z at hUpper
    have hG₂ : G z≤2 := by
      rw [hg z hz]
      exact S.full_closed_disk_cap n _ (native_hofer_round_disk_subset_closed r hz)
    exact hUpper.trans (by linarith)

#print axioms native_bishop_affine_observed_speed_continuous
#print axioms native_bishop_affine_observed_speed_smul
#print axioms native_bishop_affine_observed_hasFDerivAt
#print axioms native_bishop_observed_opNorm_cap_and_normalized_lower
#print axioms actual_native_bishop_same_far_affine_observed_estimate
end CannasHarness.Smooth.Ch11HoferNativeBubble
