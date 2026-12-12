import CannasHarness.Chapter11HoferNativeBoundaryHalfPlaneExtraction

/-! Literally the closed and open Cartesian round disks, the true
rescaled frontiers, the exact affine half-plane and two-sided
compact-local frontier approximation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
noncomputable section
open Set Filter Metric Function
open scoped Topology
open CannasHarness.Smooth.Ch11HoferNativeBubble
local notation "P" => ℝ×ℝ

theorem actual_hofer_rescaled_round_disks_boundary_half_plane_raw
    (r : ℝ) (hr : 0<r) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ₀ : ∀ n,0<ρ n)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hDisk : ∀ n,(b n).1^2+(b n).2^2<r^2)
    (L : ℝ) :
    let D : Set P := {z|z.1^2+z.2^2<r^2}
    let K : Set P := {z|z.1^2+z.2^2≤r^2}
    let C : Set P := {z|z.1^2+z.2^2=r^2}
    (∃ᶠ n : ℕ in atTop,infDist (b n) C/ρ n≤L) →
    ∃ τ : ℕ→ℕ,∃ p : P,∃ d : ℝ,
      let U := fun n=>(fun z : P=>b (τ n)+ρ (τ n) • z) ⁻¹' D
      let B := fun n=>(fun z : P=>b (τ n)+ρ (τ n) • z) ⁻¹' K
      let H : Set P := {z|p.1*z.1+p.2*z.2<d}
      let E : Set P := {z|d<p.1*z.1+p.2*z.2}
      let F : Set P := {z|p.1*z.1+p.2*z.2=d}
      StrictMono τ ∧ (∀ n,infDist (b (τ n)) C/ρ (τ n)≤L) ∧
      p∈C ∧ d∈Icc (0:ℝ) (2*r*L) ∧ Tendsto (b∘τ) atTop (𝓝 p) ∧
      Tendsto (fun n=>(r^2-((b (τ n)).1^2+(b (τ n)).2^2))/(2*ρ (τ n))) atTop (𝓝 d) ∧
      frontier H=F ∧
      (∀ W : Set P,IsCompact W→W⊆H→∀ᶠ n : ℕ in atTop,W⊆U n) ∧
      (∀ W : Set P,IsCompact W→W⊆E→∀ᶠ n : ℕ in atTop,W⊆(B n)ᶜ) ∧
      (∀ W : Set P,IsCompact W→W⊆F→∀ ε>0,
        ∀ᶠ n : ℕ in atTop,∀ z∈W,∃ w∈frontier (U n),dist z w<ε) ∧
      (∀ W : Set P,IsCompact W→∀ ε>0,∀ᶠ n : ℕ in atTop,∀ z∈W,z∈frontier (U n)→
        ∃ w∈F,dist z w<ε) := by
  intro D K C hNear
  exact actual_native_near_boundary_round_disks_have_half_plane_subsequence hr b ρ hρ₀ hρ hDisk L hNear

theorem actual_hofer_scaled_true_disk_offset_bound_raw
    (r ρ : ℝ) (hr : 0<r) (hρ : 0<ρ) (b : P) (hb : b.1^2+b.2^2≤r^2) :
    0≤(r^2-(b.1^2+b.2^2))/(2*ρ) ∧
    (r^2-(b.1^2+b.2^2))/(2*ρ)≤2*r*(infDist b {z : P|z.1^2+z.2^2=r^2}/ρ) :=
  native_round_boundary_offset_bounds hr hρ hb

#print axioms actual_hofer_rescaled_round_disks_boundary_half_plane_raw
#print axioms actual_hofer_scaled_true_disk_offset_bound_raw
