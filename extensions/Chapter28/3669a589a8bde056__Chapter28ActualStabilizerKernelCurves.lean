import CannasHarness.Chapter28ActualStabilizerRetraction

/-! The native orbit kernel is ACTUALLY realized by smooth local maps
into the full native stabilizer, and by curves with exactly the claimed
original tangent. The stabilizer has only its unchanged subgroup
(topological) structure; no Lie atlas on it is assumed here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23ProperSlice
open CannasHarness.Chapter28ReducedOrbitTangentProduct
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerRetraction
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
variable {ψ : SmoothAction D G E M} {p : M}
  (F : ActualOrbitLocalFactorization ψ p)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)

/-- A map into the ACTUAL full subgroup. The fallback outside its local
window is the unit; no smoothness across that unrelated fallback seam
is claimed. -/
def actualKernelStabilizerPatch (v : K) : ↥(ψ.stabilizer p) := by
  classical
  exact if h : chartSlice (1 : G) K v ∈ F.domain then
    ⟨actualStabilizerCorrector F (chartSlice (1 : G) K v),
      actualStabilizerCorrector_fixes F _ h⟩
  else 1

/-- One genuine open native parameter window for the actual patch. -/
def actualKernelPatchWindow : Set K :=
  actualLieSectionDomain (G := G) K ∩ (chartSlice (1 : G) K) ⁻¹' F.domain

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- This uses the true spatial smoothness of the original chart slice. -/
theorem actualKernelPatchWindow_open : IsOpen (actualKernelPatchWindow F) :=
  (actualLieSection_smooth K).continuousOn.isOpen_inter_preimage
    (actualLieSectionDomain_open K) F.domain_open

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The genuine source window contains the zero native orbit-kernel vector. -/
theorem actualKernelPatchWindow_zero : (0 : K) ∈ actualKernelPatchWindow F := by
  refine ⟨actualLieSectionDomain_zero K,?_⟩
  change chartSlice (1 : G) K 0 ∈ F.domain
  rw [chartSlice_zero]
  exact F.domain_one

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Literal ambient formula on the genuine local window. -/
theorem actualKernelStabilizerPatch_formula (v : K) (hv : v ∈ actualKernelPatchWindow F) :
    (actualKernelStabilizerPatch F v).val =
      actualStabilizerCorrector F (chartSlice (1 : G) K v) := by
  classical
  unfold actualKernelStabilizerPatch
  split_ifs with h
  · rfl
  · exact False.elim (h hv.2)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual subgroup-valued patch is based at its actual unit. -/
theorem actualKernelStabilizerPatch_zero : actualKernelStabilizerPatch F 0 = 1 := by
  apply Subtype.ext
  rw [actualKernelStabilizerPatch_formula F 0 (actualKernelPatchWindow_zero F),chartSlice_zero,
    actualStabilizerCorrector_one]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Genuine ambient C∞ on the displayed open parameter window. This
is deliberately not a claim about an unconstructed Lie atlas on H. -/
theorem actualKernelStabilizerPatch_smoothOn :
    ContMDiffOn 𝓘(ℝ,K) ID ∞ (fun v ↦ (actualKernelStabilizerPatch F v).val)
      (actualKernelPatchWindow F) := by
  apply ((actualStabilizerCorrector_smoothOn F).comp
    ((actualLieSection_smooth K).mono inter_subset_left) (fun _ hv ↦ hv.2)).congr
  intro v hv
  exact actualKernelStabilizerPatch_formula F v hv

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- In particular the original ambient patch is C∞ at zero. -/
theorem actualKernelStabilizerPatch_smoothAt :
    ContMDiffAt 𝓘(ℝ,K) ID ∞ (fun v ↦ (actualKernelStabilizerPatch F v).val) 0 :=
  ((actualKernelStabilizerPatch_smoothOn F) 0 (actualKernelPatchWindow_zero F)).contMDiffAt
    ((actualKernelPatchWindow_open F).mem_nhds (actualKernelPatchWindow_zero F))

/-- The actual subgroup-valued patch realizes the inclusion of the
LITERAL native orbit kernel, not merely an isomorphic abstract space. -/
theorem actualKernelStabilizerPatch_native_jet :
    mfderiv 𝓘(ℝ,K) ID (fun v ↦ (actualKernelStabilizerPatch F v).val) 0 = (K).subtypeL := by
  have hEq : (fun v ↦ (actualKernelStabilizerPatch F v).val) =ᶠ[𝓝 (0 : K)]
      (fun v ↦ actualStabilizerCorrector F (chartSlice (1 : G) K v)) := by
    filter_upwards [(actualKernelPatchWindow_open F).mem_nhds (actualKernelPatchWindow_zero F)] with v hv
    exact actualKernelStabilizerPatch_formula F v hv
  have hc : MDifferentiableAt ID ID (actualStabilizerCorrector F) (chartSlice (1 : G) K 0) := by
    rw [chartSlice_zero]
    exact ((actualStabilizerCorrector_smoothOn F) 1 F.domain_one).contMDiffAt
      (F.domain_open.mem_nhds F.domain_one) |>.mdifferentiableAt (by simp)
  have hComp := mfderiv_comp (0 : K) hc
    ((chartSlice_smoothAt (1 : G) K).mdifferentiableAt (by simp))
  change (mfderiv 𝓘(ℝ,K) ID ((actualStabilizerCorrector F) ∘ chartSlice (1 : G) K) 0 : K →L[ℝ] D) =
    (mfderiv ID ID (actualStabilizerCorrector F) (chartSlice (1 : G) K 0)).comp
      (mfderiv 𝓘(ℝ,K) ID (chartSlice (1 : G) K) 0) at hComp
  have hEqJet : (mfderiv 𝓘(ℝ,K) ID (fun v ↦ (actualKernelStabilizerPatch F v).val) 0 : K →L[ℝ] D) =
      (mfderiv 𝓘(ℝ,K) ID ((actualStabilizerCorrector F) ∘ chartSlice (1 : G) K) 0 : K →L[ℝ] D) :=
    Filter.EventuallyEq.mfderiv_eq hEq
  change (mfderiv 𝓘(ℝ,K) ID (fun v ↦ (actualKernelStabilizerPatch F v).val) 0 : K →L[ℝ] D) = (K).subtypeL
  rw [hEqJet,hComp,chartSlice_zero,chartSlice_mfderiv]
  ext b
  exact actualStabilizerCorrector_kernel_jet F b.val b.property

/-- A full native stabilizer-valued curve with the requested original
tangent direction. It is C∞ on a genuine neighborhood of zero. -/
def actualKernelStabilizerCurve (b : K) (t : ℝ) : ↥(ψ.stabilizer p) :=
  actualKernelStabilizerPatch F (t • b)

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualKernelStabilizerCurve_zero (b : K) : actualKernelStabilizerCurve F b 0 = 1 := by
  change actualKernelStabilizerPatch F ((0 : ℝ) • b) = 1
  rw [zero_smul,actualKernelStabilizerPatch_zero]

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- No only-eventual subgroup membership: the curve is in the actual
full stabilizer for EVERY parameter value. -/
theorem actualKernelStabilizerCurve_fixes (b : K) (t : ℝ) :
    ψ.action (actualKernelStabilizerCurve F b t).val p = p :=
  (actualKernelStabilizerCurve F b t).property

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Ambient smoothness is proved, never supplied as a curve witness. -/
theorem actualKernelStabilizerCurve_smoothAt (b : K) :
    ContMDiffAt 𝓘(ℝ,ℝ) ID ∞ (fun t ↦ (actualKernelStabilizerCurve F b t).val) 0 := by
  have h : ContDiff ℝ ∞ (fun t : ℝ ↦ t • b) := contDiff_id.smul contDiff_const
  have hp := actualKernelStabilizerPatch_smoothAt F
  change ContMDiffAt 𝓘(ℝ,ℝ) ID ∞
    ((fun v : K ↦ (actualKernelStabilizerPatch F v).val) ∘ (fun t : ℝ ↦ t • b)) 0
  apply ContMDiffAt.comp 0 _ h.contMDiff.contMDiffAt
  simpa only [zero_smul] using hp

/-- Exact literal native derivative at the original group unit. -/
theorem actualKernelStabilizerCurve_native_jet (b : K) :
    mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ (actualKernelStabilizerCurve F b t).val) 0 (1 : ℝ) = b.val := by
  let L : ℝ →L[ℝ] K := (ContinuousLinearMap.id ℝ ℝ).smulRight b
  have hL0 : L 0 = 0 := map_zero L
  have hp := (actualKernelStabilizerPatch_smoothAt F).mdifferentiableAt (by simp)
  have hComp := mfderiv_comp (0 : ℝ) (hL0.symm ▸ hp) L.differentiableAt.mdifferentiableAt
  change (mfderiv 𝓘(ℝ,ℝ) ID ((fun v ↦ (actualKernelStabilizerPatch F v).val) ∘ L) 0 : ℝ →L[ℝ] D) =
    (mfderiv 𝓘(ℝ,K) ID (fun v ↦ (actualKernelStabilizerPatch F v).val) (L 0)).comp
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,K) L 0) at hComp
  change (mfderiv 𝓘(ℝ,ℝ) ID ((fun v ↦ (actualKernelStabilizerPatch F v).val) ∘ L) 0 : ℝ →L[ℝ] D) (1 : ℝ) = b.val
  rw [hComp,hL0,actualKernelStabilizerPatch_native_jet,mfderiv_eq_fderiv,L.fderiv]
  change ((1 : ℝ) • b).val = b.val
  rw [one_smul]

/-- An actual curve exists for EVERY literal orbit-kernel direction,
from only the native action and the proved local-factorization theorem. -/
theorem exists_raw_actual_stabilizer_kernel_curves
    [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] (b : D)
    (hb : b ∈ nativeOrbitKernel (ψ := ψ) (p := p)) :
    ∃ γ : ℝ → ↥(ψ.stabilizer p), γ 0 = 1 ∧
      ContMDiffAt 𝓘(ℝ,ℝ) ID ∞ (fun t ↦ (γ t).val) 0 ∧
      mfderiv 𝓘(ℝ,ℝ) ID (fun t ↦ (γ t).val) 0 (1 : ℝ) = b := by
  obtain ⟨F₀⟩ := exists_actual_original_orbit_local_factorization ψ p
  exact ⟨actualKernelStabilizerCurve F₀ ⟨b,hb⟩,
    actualKernelStabilizerCurve_zero F₀ ⟨b,hb⟩,
    actualKernelStabilizerCurve_smoothAt F₀ ⟨b,hb⟩,
    actualKernelStabilizerCurve_native_jet F₀ ⟨b,hb⟩⟩

end CannasHarness.Chapter28ActualStabilizerKernelCurves
