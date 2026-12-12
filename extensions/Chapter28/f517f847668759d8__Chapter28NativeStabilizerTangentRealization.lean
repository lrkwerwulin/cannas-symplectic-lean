import CannasHarness.Chapter28ActualStabilizerKernelCurves

/-! An exact native characterization: the original orbit kernel is
precisely the tangent directions realized by actual full-stabilizer
curves. Also construct one jointly smooth local parametrization of ALL
kernel directions; no subgroup Lie structure or supplied chart occurs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeStabilizerTangentRealization
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
variable (ψ : SmoothAction D G E M) (p : M)

/-- Every actually differentiable full-stabilizer curve has original
native tangent in the literal orbit kernel. This direction needs no
finite-dimensionality, compactness, Hamiltonian or subgroup atlas. -/
theorem actual_stabilizer_curve_tangent_in_kernel
    (γ : ℝ → ↥(ψ.stabilizer p)) (hγ0 : γ 0 = 1)
    (hγ : MDifferentiableAt 𝓘(ℝ,ℝ) ID (fun t ↦ (γ t).val) 0) :
    mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ (γ t).val) 0 (1 : ℝ) ∈
      nativeOrbitKernel (ψ := ψ) (p := p) := by
  let o : G → M := fun g ↦ ψ.action g p
  let c : ℝ → G := fun t ↦ (γ t).val
  have hc0 : c 0 = 1 := congrArg Subtype.val hγ0
  have ho : MDifferentiableAt ID IE o 1 :=
    (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hComp := mfderiv_comp (0 : ℝ) (hc0.symm ▸ ho) hγ
  have hConst : o ∘ c = fun _ : ℝ ↦ p := funext fun t ↦ (γ t).property
  change (mfderiv 𝓘(ℝ,ℝ) IE (o ∘ c) 0 : ℝ →L[ℝ] E) =
    (mfderiv ID IE o (c 0) : D →L[ℝ] E).comp
      (mfderiv 𝓘(ℝ,ℝ) ID c 0 : ℝ →L[ℝ] D) at hComp
  rw [hConst,mfderiv_const] at hComp
  let dO (g : G) : D →L[ℝ] E := mfderiv ID IE o g
  have hBase : dO (c 0) = dO 1 := congrArg dO hc0
  change (0 : ℝ →L[ℝ] E) = (dO (c 0)).comp (mfderiv 𝓘(ℝ,ℝ) ID c 0) at hComp
  rw [hBase] at hComp
  change (mfderiv ID IE o 1 : D →L[ℝ] E)
    ((mfderiv 𝓘(ℝ,ℝ) ID c 0 : ℝ →L[ℝ] D) (1 : ℝ)) = 0
  exact (congrArg (fun A : ℝ →L[ℝ] E ↦ A (1 : ℝ)) hComp).symm

section RawExistence
variable [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]

/-- Exact raw original-action equivalence, with no connected subgroup
or abstract Lie algebra silently substituted for the actual stabilizer. -/
theorem native_orbit_kernel_iff_actual_smooth_stabilizer_curve (b : D) :
    b ∈ nativeOrbitKernel (ψ := ψ) (p := p) ↔
    ∃ γ : ℝ → ↥(ψ.stabilizer p), γ 0 = 1 ∧
      ContMDiffAt 𝓘(ℝ,ℝ) ID ∞ (fun t ↦ (γ t).val) 0 ∧
      mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ (γ t).val) 0 (1 : ℝ) = b := by
  constructor
  · exact fun hb ↦ exists_raw_actual_stabilizer_kernel_curves (ψ := ψ) (p := p) b hb
  · rintro ⟨γ,hγ0,hγ,rfl⟩
    exact actual_stabilizer_curve_tangent_in_kernel ψ p γ hγ0 (hγ.mdifferentiableAt (by simp))

/-- One ACTUALLY CONSTRUCTED jointly C∞ local map into the full original
stabilizer realizes all kernel tangents simultaneously, with exactly
the native inclusion derivative. No local inverse/Lie atlas is claimed. -/
theorem exists_raw_actual_stabilizer_kernel_patch :
    let K := nativeOrbitKernel (ψ := ψ) (p := p)
    ∃ (U : Set K) (a : K → ↥(ψ.stabilizer p)), IsOpen U ∧ (0 : K) ∈ U ∧ a 0 = 1 ∧
      ContMDiffOn 𝓘(ℝ,K) ID ∞ (fun v ↦ (a v).val) U ∧
      mfderiv 𝓘(ℝ,K) ID (fun v ↦ (a v).val) 0 = K.subtypeL := by
  obtain ⟨F⟩ := exists_actual_original_orbit_local_factorization ψ p
  exact ⟨actualKernelPatchWindow F,actualKernelStabilizerPatch F,
    actualKernelPatchWindow_open F,actualKernelPatchWindow_zero F,
    actualKernelStabilizerPatch_zero F,actualKernelStabilizerPatch_smoothOn F,
    actualKernelStabilizerPatch_native_jet F⟩

end RawExistence
end CannasHarness.Chapter28NativeStabilizerTangentRealization
