import CannasHarness.Chapter11HoferNativeBishopCayleySmoothAcrossOriginalSeam

/-! No use of a regular target boundary chart. First take the true
left limit of the original signed real-s equation, then differentiate
the equality to the actual filling along the real seam. The exact
positive sign is inherited from CylindricalCRAt.real_s. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1500000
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

theorem actual_native_bishop_Cayley_prechart_seam_normal_height_eq_tangent_contact
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ) (n : ℕ) (z : P) (hz : z.1=0)
    {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V) (hKV : K⊆V) :
    let a := nativeHoferBishopCayleyFixedHeight F b ρ height n
    let u := nativeHoferBishopCayleyProjection F b ρ n
    let k := fun x=>nativeHoferBishopCayleyFillingSeed F b ρ x n
    let w := fderiv ℝ k z domainT
    mfderiv IP IE u z domainT=mfderiv IP IE ι (k z) w ∧
      fderiv ℝ a z domainS=Form.eval₁ α (ι (k z)) (mfderiv IP IE ι (k z) w) := by
  let a := nativeHoferBishopCayleyFixedHeight F b ρ height n
  let u := nativeHoferBishopCayleyProjection F b ρ n
  let k := fun x=>nativeHoferBishopCayleyFillingSeed F b ρ x n
  let w := fderiv ℝ k z domainT
  obtain ⟨U,hU,hzU,hu,ha,hk⟩ :=
    actual_native_bishop_Cayley_smooth_across_true_seam_without_target_chart F hr b ρ hρ height n z hz
  have hLeft := actual_native_cayley_chart_interior_CR α X hX J hJ₂ (F.projection n) (F.height n)
    (F.isOpen_neighborhood n) (F.projection_smooth n) (F.height_smooth n)
    hr (hρ n) (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit (b n))
    (F.boundaryHeight n-height) (F.roundClosed_subset n) (F.disk_CR n)
  have hReal : fderiv ℝ a z domainS=Form.eval₁ α (u z) (mfderiv IP IE u z domainT) :=
    native_hofer_signed_real_s_limit_from_actual_open_left α hα u a hU hu ha z hzU hz
      (fun x _ hx=>(hLeft x hx).real_s)
  have hTrace (x : P) (hx : x.1=0) : k x∈K ∧ u x=ι (k x) :=
    ⟨(actual_native_bishop_Cayley_filling_seed_is_original_native_trace F hr b ρ hρ x hx height n).1,
      congrArg Prod.snd (actual_native_bishop_Cayley_filling_seed_is_original_native_trace F hr b ρ hρ x hx height n).2⟩
  have zk := hKV (hTrace z hz).1
  have hu' := ((hu z hzU).contMDiffAt (hU.mem_nhds hzU)).mdifferentiableAt (by simp)
  have hk' := ((hk z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hι' := ((hι (k z) zk).contMDiffAt (hV.mem_nhds zk)).mdifferentiableAt (by simp)
  have hJet₀ := native_hofer_same_real_seam_values_same_native_tangent_jet u (ι∘k) hU z hzU hz hu'
    (hι'.comp z hk'.mdifferentiableAt) (fun x _ hzero=>(hTrace x hzero).2)
  have hComp := (hι'.hasMFDerivAt.comp z hk'.hasFDerivAt.hasMFDerivAt).mfderiv
  have hJet : mfderiv IP IE u z domainT=mfderiv IP IE ι (k z) w :=
    hJet₀.trans (congrArg (fun A : P→L[ℝ]E=>A domainT) hComp)
  refine ⟨hJet,?_⟩
  change fderiv ℝ a z domainS=Form.eval₁ α (ι (k z)) (mfderiv IP IE ι (k z) w)
  rw [hReal,hJet,(hTrace z hz).2]

#print axioms actual_native_bishop_Cayley_prechart_seam_normal_height_eq_tangent_contact
end CannasHarness.Smooth.Ch11HoferNativeBoundary
