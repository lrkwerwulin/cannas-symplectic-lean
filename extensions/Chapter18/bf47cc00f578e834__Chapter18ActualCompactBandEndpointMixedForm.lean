import CannasHarness.Chapter18ActualCompactBandSymplecticJointClocks
import CannasHarness.Chapter18ActualCompactBandPeriodEndpointIFT

/-! The pullback of the ACTUAL ambient form by the actual joint
endpoint has the canonical mixed block. The proof differentiates
the true time-axis Hamiltonian clocks and the conserved actual
joint integrals; it supplies no canonical two-form as input. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14300000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch06ActualTimeFlow
section eval
variable {E G M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace N] [ChartedSpace G N]
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,G)

theorem actualCompactPeriod_pullback_eval₂ (g : M → N) (Ω : Form G N 2)
    (x : M) (u v : E) :
    Form.eval₂ (Form.pullback (E := E) (F := G) g Ω) x u v =
      Form.eval₂ Ω (g x) ((mfderiv IM IN g x) u) ((mfderiv IM IN g x) v) := by
  change Ω (g x) ((mfderiv IM IN g x) ∘ ![u,v]) =
    Ω (g x) ![mfderiv IM IN g x u,mfderiv IM IN g x v]
  apply congrArg (Ω (g x))
  funext i
  fin_cases i <;> rfl

end eval

variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n → ℝ) × (Fin n → ℝ))

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)
variable {c : Fin n → ℝ}
variable (D : JointRegularAtlasData (E := E) (Fin n → ℝ) (actualJointIntegralMap H.f) c)

def actualBaseTimeSymplecticPullback (p : H.level c) : Form (Y×Y) (Y×Y) 2 :=
  Form.pullback (H.actualBaseTimeEndpoint D p) H.form.form

theorem actualBaseTimeEndpoint_const_time_translation_value (p : H.level c) (C : Opens Y)
    (hC : ∀ b∈C, CompactSpace (H.level b)) (z : Y×Y)
    (hz : z∈H.actualBaseTimeDomain D p C) (s : Y) :
    H.actualBaseTimeEndpoint D p (z.1,z.2+s) =
      H.actualAmbientJointEndpoint s (H.actualBaseTimeEndpoint D p z) := by
  let b := z.1
  letI := hC b hz.2
  let q : H.level b := ⟨D.actualNearbyLevelSection p b,
    (D.actualNearbyLevelSection_smooth_section p).2 b hz.1⟩
  have hb : H.CompleteOnLevel b := H.compact_whole_level_original_complete
  change H.actualAmbientJointEndpoint (z.2+s) q.val = H.actualAmbientJointEndpoint s
    (H.actualAmbientJointEndpoint z.2 q.val)
  rw [add_comm z.2 s,H.actualAmbientJointEndpoint_add_on_level hb q]

theorem actualBaseTimeEndpoint_coordinate_native_clock (p : H.level c) (C : Opens Y)
    (hC : ∀ b∈C, CompactSpace (H.level b)) (z : Y×Y)
    (hz : z∈H.actualBaseTimeDomain D p C) (i : Fin n) (s : ℝ) :
    H.actualBaseTimeEndpoint D p (z.1,z.2+Pi.single i s) =
      H.clock i s (H.actualBaseTimeEndpoint D p z) := by
  let F := H.actualBaseTimeEndpoint D p
  letI := hC z.1 hz.2
  let q : H.level z.1 := ⟨F z,(H.actualBaseTimeEndpoint_smooth_integral_law D p C hC).2.2 hz⟩
  have hb : H.CompleteOnLevel z.1 := H.compact_whole_level_original_complete
  exact (H.actualBaseTimeEndpoint_const_time_translation_value D p C hC z hz (Pi.single i s)).trans
    (H.actualAmbientJointEndpoint_coordinate_single_on_level hb q i s)

theorem actualBaseTimeEndpoint_vertical_coordinate_jet (p : H.level c) (C : Opens Y)
    (hC : ∀ b∈C, CompactSpace (H.level b)) (z : Y×Y)
    (hz : z∈H.actualBaseTimeDomain D p C) (i : Fin n) (s : ℝ) :
    (mfderiv IYY IM (H.actualBaseTimeEndpoint D p) z) (0,Pi.single i s) =
      s • (H.field i).atPoint (H.actualBaseTimeEndpoint D p z) := by
  let F := H.actualBaseTimeEndpoint D p
  let L : (Y×Y)→L[ℝ] E := mfderiv IYY IM F z
  let T : ℝ→L[ℝ] (Y×Y) := (ContinuousLinearMap.inr ℝ Y Y).comp
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
  let γ : ℝ → (Y×Y) := fun r => (z.1,z.2+Pi.single i r)
  have hγ₀ : γ 0 = z := by simp [γ]
  have hLineEq : (fun r : ℝ => z+T r) = γ := by
    funext r
    exact Prod.ext (add_zero _) rfl
  have hLine : HasMFDerivAt IR IYY γ 0 T := by
    rw [←hLineEq]
    exact (T.hasFDerivAt.const_add z).hasMFDerivAt
  have hMain := H.actualBaseTimeEndpoint_smooth_integral_law D p C hC
  have hFD : HasMFDerivAt IYY IM F (γ 0) L := by
    rw [hγ₀]
    exact ((hMain.2.1.contMDiffAt (hMain.1.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt
  have he : F ∘ γ = fun r => H.clock i r (F z) := by
    funext r
    exact H.actualBaseTimeEndpoint_coordinate_native_clock D p C hC z hz i r
  have hD := hFD.comp (0:ℝ) hLine
  rw [he] at hD
  have h0 : (0:ℝ) ∈ H.domain i (F z) :=
    (actualMaximalTimeDomain_initial (H.stationary_smooth i) 0 (F z)).1
  have hClock := H.clock_ode i (F z) h0
  have hEqual := DFunLike.congr_fun (hD.mfderiv.symm.trans hClock.mfderiv) s
  change L (0,Pi.single i s) = s • (H.field i).atPoint (H.clock i 0 (F z)) at hEqual
  rw [H.clock_zero] at hEqual
  exact hEqual

theorem actualBaseTimeEndpoint_vertical_full_jet (p : H.level c) (C : Opens Y)
    (hC : ∀ b∈C, CompactSpace (H.level b)) (z : Y×Y)
    (hz : z∈H.actualBaseTimeDomain D p C) (v : Y) :
    (mfderiv IYY IM (H.actualBaseTimeEndpoint D p) z) (0,v) =
      ∑ i : Fin n, v i • (H.field i).atPoint (H.actualBaseTimeEndpoint D p z) := by
  let F := H.actualBaseTimeEndpoint D p
  let L : (Y×Y)→L[ℝ] E := mfderiv IYY IM F z
  have hSum : (∑ i : Fin n, ((0: Y),(Pi.single i (v i) : Y))) = (0,v) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext j
      simp only [Prod.snd_sum,Finset.sum_apply]
      exact Fintype.sum_pi_single j v
  calc
    L (0,v) = L (∑ i : Fin n, ((0:Y),(Pi.single i (v i) : Y))) := congrArg L hSum.symm
    _ = ∑ i : Fin n, L (0,Pi.single i (v i)) := map_sum L _ _
    _ = _ := Finset.sum_congr rfl (fun i _ => H.actualBaseTimeEndpoint_vertical_coordinate_jet D p C hC z hz i (v i))

theorem actualBaseTimeEndpoint_conserved_scalar_jet (p : H.level c) (C : Opens Y)
    (hC : ∀ b∈C, CompactSpace (H.level b)) (z : Y×Y)
    (hz : z∈H.actualBaseTimeDomain D p C) (i : Fin n) (u : Y×Y) :
    (mfderiv IM IR (H.f i) (H.actualBaseTimeEndpoint D p z))
      ((mfderiv IYY IM (H.actualBaseTimeEndpoint D p) z) u) = u.1 i := by
  let F := H.actualBaseTimeEndpoint D p
  let L : (Y×Y)→L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) i : Y→L[ℝ]ℝ).comp
    (ContinuousLinearMap.fst ℝ Y Y)
  have hMain := H.actualBaseTimeEndpoint_smooth_integral_law D p C hC
  have he : H.f i ∘ F =ᶠ[𝓝 z] L := by
    filter_upwards [hMain.1.mem_nhds hz] with y hy
    exact congrFun (hMain.2.2 hy) i
  have hF := (hMain.2.1.contMDiffAt (hMain.1.mem_nhds hz)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hChain := mfderiv_comp z ((H.hamiltonian i).1.mdifferentiableAt (by simp)) hF
  rw [he.mfderiv_eq,L.hasFDerivAt.hasMFDerivAt.mfderiv] at hChain
  exact (DFunLike.congr_fun hChain u).symm

/-- Pairing a true time tangent with a true base-and-time tangent
uses the original sign i_X Ω = df and the literal first component. -/
theorem actualBaseTimeSymplecticPullback_mixed (p : H.level c) (C : Opens Y)
    (hC : ∀ b∈C, CompactSpace (H.level b)) (z : Y×Y)
    (hz : z∈H.actualBaseTimeDomain D p C) (v : Y) (u : Y×Y) :
    Form.eval₂ (H.actualBaseTimeSymplecticPullback D p) z (0,v) u =
      ∑ i : Fin n, v i * u.1 i := by
  let F := H.actualBaseTimeEndpoint D p
  let T : (Y×Y)→L[ℝ] E := mfderiv IYY IM F z
  let sympL := pointSymplecticLeftDual H.form (F z)
  change Form.eval₂ (Form.pullback F H.form.form) z (0,v) u = _
  rw [actualCompactPeriod_pullback_eval₂,←pointSymplecticLeftDual_eval]
  change sympL (T (0,v)) (T u) = _
  have hT : T (0,v) = ∑ i : Fin n, v i • (H.field i).atPoint (F z) :=
    H.actualBaseTimeEndpoint_vertical_full_jet D p C hC z hz v
  rw [hT,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  apply congrArg (fun r : ℝ => v i * r)
  exact (pointSymplecticLeftDual_eval H.form (F z) _ _).trans
    (((H.hamiltonian i).2 (F z) (T u)).trans (H.actualBaseTimeEndpoint_conserved_scalar_jet D p C hC z hz i u))

end ActualJointHamiltonianData
#print axioms actualCompactPeriod_pullback_eval₂
#print axioms ActualJointHamiltonianData.actualBaseTimeEndpoint_const_time_translation_value
#print axioms ActualJointHamiltonianData.actualBaseTimeEndpoint_vertical_coordinate_jet
#print axioms ActualJointHamiltonianData.actualBaseTimeEndpoint_vertical_full_jet
#print axioms ActualJointHamiltonianData.actualBaseTimeEndpoint_conserved_scalar_jet
#print axioms ActualJointHamiltonianData.actualBaseTimeSymplecticPullback_mixed
end CannasHarness.Smooth.Ch18JointRegular
