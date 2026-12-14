import CannasHarness.Chapter11HoferNative61ActualParameterGradientContinuous

/-! Joint continuity of the genuine reparametrized lifted gradient
gives continuity of its actual real supremum on the full compact
source disk. The infimum over parameters is not evaluated here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
noncomputable section
open Set Complex Function Manifold Bundle
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "K" => nativeHoferRoundClosedDisk 1
local notation "IP" => 𝓘(ℝ,P)
local notation "PE" => (ℂ × ℂ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

def nativeHofer61ActualLiftedGradientSup
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (u : P→M) (a : P→ℝ) (p : PE) : ℝ :=
  sSup (nativeHofer61ActualParametricLiftedGradient α R J u a p '' K)

private theorem native61_sSup_joint_restrict_continuousOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {C : Set Y} (hC : IsCompact C) (G : X→Y→ℝ)
    (hG : ContinuousOn (fun p : X×Y=>G p.1 p.2) (S×ˢC)) :
    ContinuousOn (fun p=>sSup (G p '' C)) S := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let L : S×C→X×Y := fun x=>(x.1.val,x.2.val)
  let f : S→C→ℝ := fun p z=>G p.val z.val
  have hL₁ : Continuous (fun x : S×C=>x.1.val) := continuous_subtype_val.comp continuous_fst
  have hL₂ : Continuous (fun x : S×C=>x.2.val) := continuous_subtype_val.comp continuous_snd
  have hL : Continuous L := hL₁.prodMk hL₂
  have hD : MapsTo L Set.univ (S×ˢC) := fun x _=>⟨x.1.prop,x.2.prop⟩
  have hG' : Continuous (Function.uncurry f) :=
    continuousOn_univ.mp (hG.comp hL.continuousOn hD)
  have hS : Continuous (fun p : S=>sSup (f p '' (Set.univ : Set C))) :=
    (isCompact_univ : IsCompact (Set.univ : Set C)).continuous_sSup (f:=f) hG'
  have hIm (p : S) : f p '' (Set.univ : Set C)=G p.val '' C := by
    ext v
    constructor
    · rintro ⟨z,_,rfl⟩
      exact ⟨z.val,z.prop,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,mem_univ _,rfl⟩
  apply continuousOn_iff_continuous_restrict.mpr
  change Continuous (fun p : S=>sSup (G p.val '' C))
  simpa only [hIm] using hS

theorem native_hofer_61_original_true_lifted_gradient_sup_continuous_on_closed_parameter_window
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (J : M→E→L[ℝ]E) (hJ : Continuous fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB))
    (u : P→M) (a : P→ℝ) {W : Set P} (hW : IsOpen W) (hWK : K⊆W)
    (hu : ContMDiffOn IP IE ∞ u W) (ha : ContDiffOn ℝ ∞ a W) {r : ℝ} (hr : r<1) :
    ContinuousOn (nativeHofer61ActualLiftedGradientSup α R J u a) (nativeHofer61CompactParameterWindow r) := by
  let G := nativeHofer61ActualParametricLiftedGradient α R J u a
  have hG : ContinuousOn (fun x : PE×P=>G x.1 x.2) (nativeHofer61CompactParameterWindow r ×ˢ K) :=
    native_hofer_61_true_parametric_lifted_gradient_joint_continuous α hα R J hJ u a hW hWK hu ha hr
  exact native61_sSup_joint_restrict_continuousOn
    (native_hofer_round_closed_disk_isCompact (r:=1) zero_le_one) G hG

#print axioms native_hofer_61_original_true_lifted_gradient_sup_continuous_on_closed_parameter_window
end CannasHarness.Smooth.Ch11HoferNativeBubble
