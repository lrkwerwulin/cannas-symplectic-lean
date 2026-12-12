import CannasHarness.Chapter11HoferNativeBubbleMaxJetLimit
import CannasHarness.Chapter11HoferNativeBishopRescaledFamily

/-! Native interior bubbling continuation: selection, CR and exact
energy are unconditional relative to the stated given family and
weighted divergence. The smooth full-plane first jets along a given
strict subsequence are used only in a subsequent implication. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 570000
noncomputable section
open Set Filter Function Manifold Bundle Metric
open scoped ContDiff Manifold ENNReal Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M
variable {α : Form E M 1} {R : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_characteristic_bishop_given_subsequence_limit
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K) (hr : 0<r)
    {speed : TB→ℝ} (S : NativeBishopPointSelection (E:=E) r F.projection F.height speed)
    (hs : Continuous speed)
    (hsScale : ∀ (p : M) (c : ℝ) (w : E),0≤c→speed (⟨p,c • w⟩ : TB)=c*speed (⟨p,w⟩ : TB))
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V)
    (hK : IsCompact K) (hKV : K⊆V)
    (τ : ℕ→ℕ) (hτ : StrictMono τ) (u : P→M) (a : P→ℝ)
    (hu : ContMDiff IP IE ∞ u) (ha : ContDiff ℝ ∞ a)
    (hJets : NativeBubbleFirstJets (E:=E) (fun n=>S.projection (τ n)) (fun n=>S.height (τ n)) u a) :
    ∃ F' : NativeWholePlaneCRMap α R (fun p w=>J p w),
      F'.u=u ∧ F'.a=a ∧ F'.a 0=0 ∧ nativeBubbleGradientSize speed F'.u F'.a 0=1 ∧
      (∃ x y : P,(F'.a x,F'.u x)≠(F'.a y,F'.u y)) ∧
      actualOpenDomainHoferEnergy α F'.u F'.a (univ:Set P)≤
        ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K) ∧
      actualOpenDomainHoferEnergy α F'.u F'.a (univ:Set P)<(∞:ℝ≥0∞) := by
  let i (n : ℕ) := τ n+S.tailOffset
  let b (n : ℕ) := S.center (τ n)
  let ρ (n : ℕ) := S.scale (τ n)
  let shift (n : ℕ) := F.height (i n) (b n)
  let D := nativeHoferRoundDisk r
  have hD : IsOpen D := native_hofer_round_disk_isOpen r
  have hX (z : P) : ∀ᶠ n : ℕ in atTop,nativeBubbleAffine (b n) (ρ n) z∈D :=
    hτ.tendsto_atTop.eventually (S.eventual_domain z)
  have hW (n : ℕ) : D⊆F.neighborhood (i n) :=
    (native_hofer_round_disk_subset_closed r).trans (F.roundClosed_subset (i n))
  have hZero (p : M) : speed (⟨p,0⟩ : TB)=0 := by
    simpa only [zero_smul,zero_mul] using hsScale p 0 (0:E) le_rfl
  have hNorm : Tendsto (fun n=>nativeBubbleGradientSize speed (S.projection (τ n)) (S.height (τ n)) 0)
      atTop (𝓝 1) := by
    rw [show (fun n=>nativeBubbleGradientSize speed (S.projection (τ n)) (S.height (τ n)) 0)=
      fun _ : ℕ=>(1:ℝ) from funext (fun n=>S.origin_normalized (τ n))]
    exact tendsto_const_nhds
  have hA : a 0=0 := by
    have h := hJets.height 0
    rw [show (fun n=>S.height (τ n) 0)=fun _ : ℕ=>(0:ℝ) from funext (fun n=>
      native_bubble_centered_height_zero _ _ _)] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  obtain ⟨_,hFinite,hCap⟩ :=
    actual_native_characteristic_bishop_original_budget F hr hα hR hJ hV hι hK hKV
  obtain ⟨F',hU,hA',hNorm',hNon,hEnergy,hFin⟩ :=
    actual_native_max_normalized_affine_bubble_whole_plane α hα R J hJC (fun _=>D) (fun _=>hD)
      b ρ shift (fun n=>S.scale_pos (τ n)) hX
      (fun n=>(F.projection_smooth (i n)).mono (hW n)) (fun n=>(F.height_smooth (i n)).mono (hW n))
      (fun n z hz=>F.disk_CR (i n) z hz) hu ha hJets 0 speed hs hZero hNorm
      (ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)) hFinite
      (fun n=>(hCap (i n)).2.2.2)
  exact ⟨F',hU,hA',by rwa [hA'],hNorm',hNon,hEnergy,hFin⟩

/-- The selected sequence exists before any convergence choice. An
externally provided smooth first-jet limit of any strict subsequence
then yields the whole-plane conclusion, with no other limit input. -/
theorem actual_native_given_characteristic_bishop_interior_chain
    (F : NativeFixedCharacteristicBishopFamily α R J r ι K) (hr : 0<r)
    (speed : TB→ℝ) (hs : Continuous speed) (hs₀ : ∀ w,0≤speed w)
    (hsScale : ∀ (p : M) (c : ℝ) (w : E),0≤c→speed (⟨p,c • w⟩ : TB)=c*speed (⟨p,w⟩ : TB))
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V)
    (hK : IsCompact K) (hKV : K⊆V)
    (q : ℕ→P) (hq : ∀ n,q n∈nativeHoferRoundDisk r)
    (hWeighted : Tendsto (fun n=>nativeRoundBoundaryDist r (q n)*
      nativeBubbleGradientSize speed (F.projection n) (F.height n) (q n)) atTop atTop) :
    ∃ S : NativeBishopPointSelection (E:=E) r F.projection F.height speed,
      Tendsto (fun n=>infDist (0:P) (frontier (S.domain n))) atTop atTop ∧
      (∀ n,IsOpen (S.domain n) ∧ ContMDiffOn IP IE ∞ (S.projection n) (S.domain n) ∧
        ContDiffOn ℝ ∞ (S.height n) (S.domain n) ∧
        (∀ z∈S.domain n,CylindricalCRAt α R (J (S.projection n z)) (S.projection n) (S.height n) z) ∧
        (∀ z∈frontier (S.domain n),S.height n z=
          F.boundaryHeight (n+S.tailOffset)-F.height (n+S.tailOffset) (S.center n)) ∧
        actualOpenDomainHoferEnergy α (S.projection n) (S.height n) (S.domain n)=
          ENNReal.ofReal (nativeDiskSignedBoundaryAction α (F.projection (n+S.tailOffset)) r) ∧
        actualOpenDomainHoferEnergy α (S.projection n) (S.height n) (S.domain n)≤
          ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K)) ∧
      (∀ (τ : ℕ→ℕ),StrictMono τ→∀ (u : P→M) (a : P→ℝ),
        ContMDiff IP IE ∞ u→ContDiff ℝ ∞ a→
        NativeBubbleFirstJets (E:=E) (fun n=>S.projection (τ n)) (fun n=>S.height (τ n)) u a→
        ∃ F' : NativeWholePlaneCRMap α R (fun p w=>J p w),
          F'.u=u ∧ F'.a=a ∧ F'.a 0=0 ∧ nativeBubbleGradientSize speed F'.u F'.a 0=1 ∧
          (∃ x y : P,(F'.a x,F'.u x)≠(F'.a y,F'.u y)) ∧
          actualOpenDomainHoferEnergy α F'.u F'.a (univ:Set P)≤
            ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K) ∧
          actualOpenDomainHoferEnergy α F'.u F'.a (univ:Set P)<(∞:ℝ≥0∞)) := by
  obtain ⟨S⟩ := actual_native_characteristic_bishop_point_selection F hr speed hs hs₀ hsScale q hq hWeighted
  exact ⟨S,S.rescaled_frontiers_escape hr,
    actual_native_characteristic_bishop_rescaled_CR_energy F hr S hα hR hJ hV hι hK hKV,
    actual_native_characteristic_bishop_given_subsequence_limit F hr S hs hsScale hα hR hJ hJC hV hι hK hKV⟩

#print axioms actual_native_characteristic_bishop_given_subsequence_limit
#print axioms actual_native_given_characteristic_bishop_interior_chain
end CannasHarness.Smooth.Ch11HoferNativeBubble
