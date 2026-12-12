import CannasHarness.Chapter11HoferNativeRoundFrontierConvergence
import Mathlib.Topology.Sequences

/-! The finite-scaled-distance boundary regime for genuine round
disks. Only centers and scalar offsets are compactly extracted;
no CR map or tangent lift is subject to these compactness claims. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7400000
noncomputable section
open Set Filter Metric Function
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel

theorem native_round_boundary_geometric_parameter_subsequence
    {r : ℝ} (hr : 0<r) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ₀ : ∀ n,0<ρ n)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hDisk : ∀ n,b n∈nativeHoferRoundDisk r) (L : ℝ)
    (hNear : ∃ᶠ n : ℕ in atTop,nativeRoundBoundaryDist r (b n)/ρ n≤L) :
    ∃ τ : ℕ→ℕ, ∃ p : P, ∃ d : ℝ,
      StrictMono τ ∧ (∀ n,nativeRoundBoundaryDist r (b (τ n))/ρ (τ n)≤L) ∧
      p∈nativeRoundBoundary r ∧ d∈Icc (0:ℝ) (2*r*L) ∧
      Tendsto (b∘τ) atTop (𝓝 p) ∧ Tendsto (ρ∘τ) atTop (𝓝 0) ∧
      Tendsto (fun n=>nativeRoundBoundaryOffset r (ρ (τ n)) (b (τ n))) atTop (𝓝 d) := by
  let K := nativeHoferRoundClosedDisk r
  let J := Icc (0:ℝ) (2*r*L)
  let D := fun n=>nativeRoundBoundaryOffset r (ρ n) (b n)
  obtain ⟨s,hs,hNearS⟩ := extraction_of_frequently_atTop hNear
  have hK : IsCompact K := native_hofer_round_closed_disk_isCompact hr.le
  have hEach (n : ℕ) : (b (s n),D (s n))∈K×ˢJ := by
    have hb : b (s n)∈K := native_hofer_round_disk_subset_closed r (hDisk (s n))
    obtain ⟨h₁,h₂⟩ := native_round_boundary_offset_bounds hr (hρ₀ (s n)) hb
    exact ⟨hb,h₁,h₂.trans (mul_le_mul_of_nonneg_left (hNearS n) (by positivity))⟩
  obtain ⟨⟨p,d⟩,hpd,t,ht,hT⟩ := (hK.prod (isCompact_Icc : IsCompact J)).tendsto_subseq hEach
  let τ : ℕ→ℕ := s∘t
  have hτ : StrictMono τ := hs.comp ht
  have hb : Tendsto (b∘τ) atTop (𝓝 p) := continuous_fst.continuousAt.tendsto.comp hT
  have hρ' : Tendsto (ρ∘τ) atTop (𝓝 0) := hρ.comp hτ.tendsto_atTop
  have hOff : Tendsto (D∘τ) atTop (𝓝 d) := continuous_snd.continuousAt.tendsto.comp hT
  have hS : Tendsto (fun n=>r^2-nativeHoferRadiusSq (b (τ n))) atTop (𝓝 (r^2-nativeHoferRadiusSq p)) :=
    tendsto_const_nhds.sub (native_hofer_radius_sq_continuous.continuousAt.tendsto.comp hb)
  have hE (n : ℕ) : r^2-nativeHoferRadiusSq (b (τ n))= (2*ρ (τ n))*D (τ n) := by
    change _=(2*ρ (τ n))*((r^2-nativeHoferRadiusSq (b (τ n)))/(2*ρ (τ n)))
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (hρ₀ (τ n)).ne')]
  have h0 : Tendsto (fun n=>r^2-nativeHoferRadiusSq (b (τ n))) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x:=(2:ℝ))).mul hρ').mul hOff
    change Tendsto (fun n=>(2*ρ (τ n))*D (τ n)) atTop (𝓝 ((2:ℝ)*0*d)) at h
    simpa only [← hE, mul_zero, zero_mul] using h
  have hp : p∈nativeRoundBoundary r := (sub_eq_zero.mp (tendsto_nhds_unique hS h0)).symm
  exact ⟨τ,p,d,hτ,fun n=>hNearS (t n),hp,hpd.2,hb,hρ',hOff⟩

/-- An actual geometric half-plane subsequence, extracted from the
given centers and scale only. Near-boundary originally merely means
bounded true circle distance after division by scale infinitely
often. The compact-local statements refer to genuine affine preimages. -/
theorem actual_native_near_boundary_round_disks_have_half_plane_subsequence
    {r : ℝ} (hr : 0<r) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ₀ : ∀ n,0<ρ n)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hDisk : ∀ n,b n∈nativeHoferRoundDisk r) (L : ℝ)
    (hNear : ∃ᶠ n : ℕ in atTop,nativeRoundBoundaryDist r (b n)/ρ n≤L) :
    ∃ τ : ℕ→ℕ, ∃ p : P, ∃ d : ℝ,
      let U := fun n=>nativeBubbleAffine (b (τ n)) (ρ (τ n)) ⁻¹' nativeHoferRoundDisk r
      let K := fun n=>nativeBubbleAffine (b (τ n)) (ρ (τ n)) ⁻¹' nativeHoferRoundClosedDisk r
      StrictMono τ ∧ (∀ n,nativeRoundBoundaryDist r (b (τ n))/ρ (τ n)≤L) ∧
      p∈nativeRoundBoundary r ∧ d∈Icc (0:ℝ) (2*r*L) ∧
      Tendsto (b∘τ) atTop (𝓝 p) ∧
      Tendsto (fun n=>nativeRoundBoundaryOffset r (ρ (τ n)) (b (τ n))) atTop (𝓝 d) ∧
      frontier (nativeRoundLimitHalfPlane p d)=nativeRoundLimitLine p d ∧
      (∀ W : Set P,IsCompact W→W⊆nativeRoundLimitHalfPlane p d→∀ᶠ n : ℕ in atTop,W⊆U n) ∧
      (∀ W : Set P,IsCompact W→W⊆nativeRoundLimitExterior p d→∀ᶠ n : ℕ in atTop,W⊆(K n)ᶜ) ∧
      (∀ W : Set P,IsCompact W→W⊆nativeRoundLimitLine p d→∀ ε>0,
        ∀ᶠ n : ℕ in atTop,∀ z∈W,∃ w∈frontier (U n),dist z w<ε) ∧
      (∀ W : Set P,IsCompact W→∀ ε>0,∀ᶠ n : ℕ in atTop,∀ z∈W,z∈frontier (U n)→
        ∃ w∈nativeRoundLimitLine p d,dist z w<ε) := by
  obtain ⟨τ,p,d,hτ,hNearτ,hP,hd,hb,hρ',hOff⟩ :=
    native_round_boundary_geometric_parameter_subsequence hr b ρ hρ₀ hρ hDisk L hNear
  have hp : 0<nativeHoferRadiusSq p := by
    have heq : nativeHoferRadiusSq p=r^2 := hP
    rw [heq]
    exact pow_pos hr _
  have hh (n : ℕ) : 0<(ρ∘τ) n := hρ₀ (τ n)
  exact ⟨τ,p,d,hτ,hNearτ,hP,hd,hb,hOff,native_round_normal_eval_frontier hp d,
    fun _ hC hIn=>native_round_rescaled_compact_strict_interior hh hb hρ' hOff hC hIn,
    fun _ hC hOut=>native_round_rescaled_compact_strict_exterior hh hb hρ' hOff hC hOut,
    fun _ hC hLine=>native_round_rescaled_frontier_approximates_limit_line hr hp hh hb hρ' hOff hC hLine,
    fun _ hC=>native_round_limit_line_approximates_rescaled_frontier hr hp hh hb hρ' hOff hC⟩

#print axioms native_round_boundary_geometric_parameter_subsequence
#print axioms actual_native_near_boundary_round_disks_have_half_plane_subsequence
end CannasHarness.Smooth.Ch11HoferNativeBubble
