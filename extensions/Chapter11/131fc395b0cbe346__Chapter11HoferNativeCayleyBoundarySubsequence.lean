import CannasHarness.Chapter11HoferNativeCayleyCompactCoordinates

/-! Actual half-plane coordinates on each true reparametrized disk,
with exact boundary and a C¹ limit chart inducing the prior
affine half-plane. Only the coordinates are compactly convergent. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9300000
noncomputable section
open Set Function Filter Complex
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM

private theorem native_cayley_pullback_bijOn {T S B : P→P} {V W : Set P}
    (hT : BijOn T V W) (hB : Injective B) (hE : ∀ z∈V,T z=B (S z)) :
    BijOn S V (B ⁻¹' W) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    change B (S z)∈W
    rw [←hE z hz]
    exact hT.1 hz
  · intro z hz w hw heq
    apply hT.2.1 hz hw
    rw [hE z hz,hE w hw,heq]
  · intro y hy
    obtain ⟨z,hz,heq⟩ := hT.2.2 hy
    exact ⟨z,hz,hB ((hE z hz).symm.trans heq)⟩

theorem native_cayley_cartesian_rescaled_bijective_open {r ρ : ℝ}
    (hr : 0<r) (hρ : 0<ρ) (b : P) :
    BijOn (nativeCayleyDiskRescaled (nativeCayleyRadialDir b)
      ((r-‖Complex.equivRealProdCLM.symm b‖)/ρ) (nativeCayleyScale r ρ)) {z|z.1<0}
      (nativeBubbleAffine b ρ ⁻¹' nativeHoferRoundDisk r) :=
  native_cayley_pullback_bijOn
    (native_cayley_cartesian_bijective_open hr hρ _ (native_cayley_radial_dir_unit b))
    (native_bubble_affine_injective b hρ.ne')
    (fun z hz=>native_cayley_cartesian_exact_affine hr hρ b z (show z.1<0 from hz).le)

theorem native_cayley_cartesian_rescaled_bijective_boundary {r ρ : ℝ}
    (hr : 0<r) (hρ : 0<ρ) (b : P) :
    BijOn (nativeCayleyDiskRescaled (nativeCayleyRadialDir b)
      ((r-‖Complex.equivRealProdCLM.symm b‖)/ρ) (nativeCayleyScale r ρ)) {z|z.1=0}
      {z|z∈frontier (nativeBubbleAffine b ρ ⁻¹' nativeHoferRoundDisk r) ∧
        nativeBubbleAffine b ρ z≠CE (-(nativeCayleyRadialDir b*(r:ℂ)))} := by
  rw [native_bubble_round_rescaled_frontier hr b hρ]
  exact native_cayley_pullback_bijOn
    (native_cayley_cartesian_bijective_boundary hr hρ _ (native_cayley_radial_dir_unit b))
    (native_bubble_affine_injective b hρ.ne')
    (fun z hz=>native_cayley_cartesian_exact_affine hr hρ b z (show z.1=0 from hz).le)

theorem actual_native_near_boundary_cayley_coordinate_subsequence
    {r : ℝ} (hr : 0<r) (b : ℕ→P) (ρ : ℕ→ℝ) (hρ₀ : ∀ n,0<ρ n)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hDisk : ∀ n,b n∈nativeHoferRoundDisk r) (L : ℝ)
    (hNear : ∃ᶠ n : ℕ in atTop,nativeRoundBoundaryDist r (b n)/ρ n≤L) :
    ∃ τ : ℕ→ℕ, ∃ p : P, ∃ d : ℝ,
      let q := fun n=>nativeCayleyRadialDir (b (τ n))
      let h := fun n=>(r-‖Complex.equivRealProdCLM.symm (b (τ n))‖)/ρ (τ n)
      let c := fun n=>nativeCayleyScale r (ρ (τ n))
      let T := fun n=>nativeCayleyDiskChart r (ρ (τ n)) (q n)
      let S := fun n=>nativeCayleyDiskRescaled (q n) (h n) (c n)
      let q₀ := Complex.equivRealProdCLM.symm p/(r:ℂ)
      let F := nativeCayleyDiskRescaled q₀ (d/r) 0
      let U := fun n=>nativeBubbleAffine (b (τ n)) (ρ (τ n)) ⁻¹' nativeHoferRoundDisk r
      let D := fun n (z : P)=>nativeCayleyProdMultiplier
        (nativeCayleyRescaledDeriv (q n) (c n) (Complex.equivRealProdCLM.symm z))
      StrictMono τ ∧ (∀ n,nativeRoundBoundaryDist r (b (τ n))/ρ (τ n)≤L) ∧
      p∈nativeRoundBoundary r ∧ d∈Icc (0:ℝ) (2*r*L) ∧ Tendsto (b∘τ) atTop (𝓝 p) ∧
      Tendsto (fun n=>nativeRoundBoundaryOffset r (ρ (τ n)) (b (τ n))) atTop (𝓝 d) ∧
      (∀ n,BijOn (S n) {z|z.1<0} (U n) ∧
        BijOn (S n) {z|z.1=0}
          {z|z∈frontier (U n) ∧ nativeBubbleAffine (b (τ n)) (ρ (τ n)) z≠CE (-(q n*(r:ℂ)))} ∧
        (∀ z : P,z.1≤0→ T n z=nativeBubbleAffine (b (τ n)) (ρ (τ n)) (S n z) ∧
          HasFDerivAt (S n) (D n z) z ∧ nativeCayleyWorldDeriv r (ρ (τ n)) (q n)
            (Complex.equivRealProdCLM.symm z)≠0)) ∧
      (∀ W : Set P,IsCompact W→(∀ z∈W,z.1≤0)→
        TendstoUniformlyOn (fun n z=>(S n z,D n z)) (fun z=>(F z,nativeCayleyProdMultiplier q₀)) atTop W) ∧
      (∀ z,nativeRoundNormalEval p (F z)=d+r*z.1 ∧ HasFDerivAt F (nativeCayleyProdMultiplier q₀) z) := by
  obtain ⟨τ,p,d,hτ,hNearτ,hP,hd,hb,hρτ,hD⟩ :=
    native_round_boundary_geometric_parameter_subsequence hr b ρ hρ₀ hρ hDisk L hNear
  have hPos (n : ℕ) : 0<(ρ∘τ) n := hρ₀ (τ n)
  obtain ⟨hQ,hHeight,hScale⟩ := native_cayley_radial_parameters_tendsto hr hPos hρτ hb hP hD
  refine ⟨τ,p,d,hτ,hNearτ,hP,hd,hb,hD,?_,?_,?_⟩
  · intro n
    refine ⟨native_cayley_cartesian_rescaled_bijective_open hr (hPos n) (b (τ n)),
      native_cayley_cartesian_rescaled_bijective_boundary hr (hPos n) (b (τ n)),?_⟩
    intro z hz
    have hPole := native_cayley_denominator_ne_zero (native_cayley_scale_pos hr (hPos n)).le
      (show (Complex.equivRealProdCLM.symm z).re≤0 from hz)
    exact ⟨native_cayley_cartesian_exact_affine hr (hPos n) (b (τ n)) z hz,
      native_cayley_cartesian_rescaled_hasFDerivAt _ _ _ z hPole,
      native_cayley_world_deriv_nonzero hr (hPos n) (native_cayley_radial_dir_unit (b (τ n))) hz⟩
  · intro W hW hHalf
    exact native_cayley_rescaled_compact_uniform_cartesian_jets
      (fun n=>(native_cayley_scale_pos hr (hPos n)).le) hQ hHeight hScale hW hHalf
  · intro z
    refine ⟨native_cayley_limit_cartesian_normal hr hP d z,?_⟩
    have hPole : nativeCayleyDenom 0 (Complex.equivRealProdCLM.symm z)≠0 := by simp [nativeCayleyDenom]
    simpa [nativeCayleyRescaledDeriv,nativeCayleyDenom] using
      native_cayley_cartesian_rescaled_hasFDerivAt (Complex.equivRealProdCLM.symm p/(r:ℂ)) (d/r) 0 z hPole

#print axioms native_cayley_cartesian_rescaled_bijective_open
#print axioms native_cayley_cartesian_rescaled_bijective_boundary
#print axioms actual_native_near_boundary_cayley_coordinate_subsequence
end CannasHarness.Smooth.Ch11HoferNativeBubble
