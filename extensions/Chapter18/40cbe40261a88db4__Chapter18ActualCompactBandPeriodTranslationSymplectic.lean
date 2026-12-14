import CannasHarness.Chapter18ActualCompactBandEndpointMixedForm

/-! The original endpoint pullback is invariant under constant time
translation because the actual fixed-time Hamiltonian clocks preserve
the original form. A variable TRUE period translation also preserves
this actual pullback since it leaves the actual joint endpoint fixed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12200000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

section timeTranslation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IV" => 𝓘(ℝ,V)
local notation "IPP" => 𝓘(ℝ,V×V)

def actualBaseTimeShift (ρ : V → V) (z : V×V) : V×V := (z.1,z.2+ρ z.1)

theorem actualBaseTimeShift_hasFDerivAt (ρ : V→V) (z : V×V)
    (hρ : DifferentiableAt ℝ ρ z.1) :
    HasFDerivAt (actualBaseTimeShift ρ)
      ((ContinuousLinearMap.fst ℝ V V).prod ((ContinuousLinearMap.snd ℝ V V) +
        (fderiv ℝ ρ z.1).comp (ContinuousLinearMap.fst ℝ V V))) z :=
  ((ContinuousLinearMap.fst ℝ V V).hasFDerivAt).prodMk
    ((ContinuousLinearMap.snd ℝ V V).hasFDerivAt.add
      (hρ.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ V V).hasFDerivAt))

theorem actualBaseTimeShift_mfderiv_apply (ρ : V→V) (z u : V×V)
    (hρ : DifferentiableAt ℝ ρ z.1) :
    mfderiv IPP IPP (actualBaseTimeShift ρ) z u = (u.1,u.2+(fderiv ℝ ρ z.1) u.1) :=
  DFunLike.congr_fun (actualBaseTimeShift_hasFDerivAt ρ z hρ).hasMFDerivAt.mfderiv u

theorem actualBaseTimeShift_constant_deriv (s : V) (z : V×V) :
    HasMFDerivAt IPP IPP (actualBaseTimeShift (fun _ => s)) z (ContinuousLinearMap.id ℝ (V×V)) := by
  have h : (fun x : V×V => x+(0,s)) = actualBaseTimeShift (fun _ => s) := by
    funext x
    exact Prod.ext (add_zero _) rfl
  have hD : HasFDerivAt (fun x : V×V => x+(0,s)) (ContinuousLinearMap.id ℝ (V×V)) z :=
    (hasFDerivAt_id z).add_const (0,s)
  rw [h] at hD
  exact hD.hasMFDerivAt

end timeTranslation

section germ
variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]

theorem actualCompactPeriod_pullback_germ {f g : M→N} (x : M) (h : f =ᶠ[𝓝 x] g)
    (Ω : Form F N 2) :
    Form.pullback (E := E) (F := F) f Ω x = Form.pullback (E := E) (F := F) g Ω x := by
  unfold Form.pullback
  rw [h.mfderiv_eq,h.self_of_nhds]

end germ

variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n → ℝ) × (Fin n → ℝ))

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)
variable {c : Fin n → ℝ}
variable (D : JointRegularAtlasData (E := E) (Fin n → ℝ) (actualJointIntegralMap H.f) c)

theorem actualBaseTimeSymplecticPullback_constant_time_translation
    (p : H.level c) (C : Opens Y) (hC : ∀ b∈C, CompactSpace (H.level b))
    (z : Y×Y) (hz : z∈H.actualBaseTimeDomain D p C) (s : Y) :
    H.actualBaseTimeSymplecticPullback D p (z.1,z.2+s) =
      H.actualBaseTimeSymplecticPullback D p z := by
  let F := H.actualBaseTimeEndpoint D p
  let G := H.actualAmbientJointEndpoint s
  let T := actualBaseTimeShift (fun _ : Y => s)
  have hMain := H.actualBaseTimeEndpoint_smooth_integral_law D p C hC
  have hF (x : Y×Y) (hx : x∈H.actualBaseTimeDomain D p C) : MDifferentiableAt IYY IM F x :=
    (hMain.2.1.contMDiffAt (hMain.1.mem_nhds hx)).mdifferentiableAt (by simp)
  have hT := actualBaseTimeShift_constant_deriv s z
  have hz' : T z∈H.actualBaseTimeDomain D p C := hz
  have hFb : F z∈H.openValueBand C := by
    change actualJointIntegralMap H.f (F z)∈C
    have hEq : actualJointIntegralMap H.f (F z) = z.1 := hMain.2.2 hz
    rw [hEq]
    exact hz.2
  have hG := H.actualAmbientJointEndpoint_preserves_native_symplectic_at_band C hC s (F z) hFb
  have he : F ∘ T =ᶠ[𝓝 z] G ∘ F := by
    filter_upwards [hMain.1.mem_nhds hz] with x hx
    exact H.actualBaseTimeEndpoint_const_time_translation_value D p C hC x hx s
  have h := actualCompactPeriod_pullback_germ (E := Y×Y) (F := E) z he H.form.form
  rw [actualCompactPeriod_pullback_chain_at T F H.form.form z hT.mdifferentiableAt (hF (T z) hz'),
    actualCompactPeriod_pullback_chain_at F G H.form.form z (hF z hz) hG.1] at h
  change ((Form.pullback F H.form.form) (T z)).compContinuousLinearMap (mfderiv IYY IYY T z) =
    ((Form.pullback G H.form.form) (F z)).compContinuousLinearMap (mfderiv IYY IM F z) at h
  rw [hT.mfderiv,hG.2] at h
  exact h

theorem actualBaseTimeSymplecticPullback_true_variable_period_translation
    (p : H.level c) (C : Opens Y) (hC : ∀ b∈C, CompactSpace (H.level b))
    (S : Opens Y) (hSC : (S : Set Y) ⊆ C) (hSS : (S : Set Y) ⊆ D.actualNearbyLevelSectionDomain p)
    (ρ : Y→Y) (hρ : ContDiffOn ℝ ∞ ρ (S : Set Y))
    (hRet : ∀ b∈S, H.actualAmbientJointEndpoint (ρ b) (D.actualNearbyLevelSection p b) =
        D.actualNearbyLevelSection p b)
    (z : Y×Y) (hz : z.1∈S) :
    Form.pullback (actualBaseTimeShift ρ) (H.actualBaseTimeSymplecticPullback D p) z =
      H.actualBaseTimeSymplecticPullback D p z := by
  let T := actualBaseTimeShift ρ
  let F := H.actualBaseTimeEndpoint D p
  let Q : Set (Y×Y) := Prod.fst ⁻¹' (S : Set Y)
  have hQo : IsOpen Q := S.isOpen.preimage continuous_fst
  have hEq : F ∘ T =ᶠ[𝓝 z] F := by
    filter_upwards [hQo.mem_nhds hz] with y hy
    have hyS : y.1∈S := hy
    have hbC := hSC hyS
    letI := hC y.1 hbC
    let q : H.level y.1 := ⟨D.actualNearbyLevelSection p y.1,
      (D.actualNearbyLevelSection_smooth_section p).2 _ (hSS hyS)⟩
    have hcB : H.CompleteOnLevel y.1 := H.compact_whole_level_original_complete
    change H.actualAmbientJointEndpoint (y.2+ρ y.1) q.val = H.actualAmbientJointEndpoint y.2 q.val
    rw [H.actualAmbientJointEndpoint_add_on_level hcB q y.2 (ρ y.1)]
    exact congrArg (H.actualAmbientJointEndpoint y.2) (hRet _ hyS)
  have hρD : DifferentiableAt ℝ ρ z.1 :=
    (hρ.contDiffAt (S.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have ht := (actualBaseTimeShift_hasFDerivAt ρ z hρD).hasMFDerivAt.mdifferentiableAt
  have hMain := H.actualBaseTimeEndpoint_smooth_integral_law D p C hC
  have hz' : T z∈H.actualBaseTimeDomain D p C := ⟨hSS hz,hSC hz⟩
  have hF : MDifferentiableAt IYY IM F (T z) :=
    (hMain.2.1.contMDiffAt (hMain.1.mem_nhds hz')).mdifferentiableAt (by simp)
  exact (actualCompactPeriod_pullback_chain_at T F H.form.form z ht hF).symm.trans
    (actualCompactPeriod_pullback_germ (E := Y×Y) (F := E) z hEq H.form.form)

end ActualJointHamiltonianData
#print axioms actualBaseTimeShift_mfderiv_apply
#print axioms ActualJointHamiltonianData.actualBaseTimeSymplecticPullback_constant_time_translation
#print axioms ActualJointHamiltonianData.actualBaseTimeSymplecticPullback_true_variable_period_translation
end CannasHarness.Smooth.Ch18JointRegular
