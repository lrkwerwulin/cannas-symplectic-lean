import CannasHarness.Chapter18ActualCompactBandJointEndpoint

/-! Fixed-time joint endpoint maps really preserve the original
ambient symplectic form on the compact band. This is obtained by
the chain rule and each actual maximal Hamiltonian clock, not a
model assumption about an action or a Darboux form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10100000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

section pullback
variable {E F G M N P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace P] [ChartedSpace G P]
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,G)

theorem actualCompactPeriod_pullback_chain_at {m : ℕ} (f : M→N) (g : N→P)
    (W : Form G P m) (x : M) (hf : MDifferentiableAt IM IN f x)
    (hg : MDifferentiableAt IN IP g (f x)) :
    Form.pullback (E := E) (F := G) (g ∘ f) W x =
      Form.pullback (E := E) (F := F) f (Form.pullback (E := F) (F := G) g W) x := by
  unfold Form.pullback
  rw [mfderiv_comp x hg hf]
  rfl

end pullback

section ordered
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IM" => 𝓘(ℝ,E)

theorem orderedNativeClocks_fixed_preserving_on_invariant {n : ℕ}
    (G : Fin n → ℝ → M → M) (W : Form E M 2) (B : Set M)
    (hInv : ∀ i t x, x∈B → G i t x∈B)
    (hG : ∀ i t x, x∈B → MDifferentiableAt IM IM (G i t) x ∧ Form.pullback (G i t) W x = W x)
    (t : Fin n → ℝ) (x : M) (hx : x∈B) :
    orderedNativeClocks G t x∈B ∧
      MDifferentiableAt IM IM (orderedNativeClocks G t) x ∧
      Form.pullback (orderedNativeClocks G t) W x = W x := by
  induction n with
  | zero =>
    refine ⟨hx,mdifferentiableAt_id,?_⟩
    change Form.pullback (id : M→M) W x = W x
    unfold Form.pullback
    rw [mfderiv_id]
    rfl
  | succ n ih =>
    let g : M→M := orderedNativeClocks (fun i => G i.succ) (fun i => t i.succ)
    let f := G 0 (t 0)
    have hg := ih (fun i => G i.succ) (fun i => hInv i.succ) (fun i => hG i.succ)
      (fun i => t i.succ)
    have hf := hG 0 (t 0) (g x) hg.1
    change f (g x)∈B ∧ MDifferentiableAt IM IM (f ∘ g) x ∧ Form.pullback (f ∘ g) W x = W x
    refine ⟨hInv 0 (t 0) (g x) hg.1,hf.1.comp x hg.2.1,?_⟩
    rw [actualCompactPeriod_pullback_chain_at g f W x hg.2.1 hf.1]
    change (Form.pullback f W (g x)).compContinuousLinearMap (mfderiv IM IM g x) = W x
    rw [hf.2]
    exact hg.2.2

end ordered

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

theorem actualAmbientJointEndpoint_preserves_native_symplectic_at_band (C : Opens Y)
    (hC : ∀ b∈C, CompactSpace (H.level b)) (t : Y) (p : M) (hp : p∈H.openValueBand C) :
    MDifferentiableAt IM IM (H.actualAmbientJointEndpoint t) p ∧
      Form.pullback (H.actualAmbientJointEndpoint t) H.form.form p = H.form.form p := by
  apply (orderedNativeClocks_fixed_preserving_on_invariant H.clock H.form.form (H.openValueBand C)
    (fun i s x hx => ?_) (fun i s x hx => ?_) t p hp).2
  · change actualJointIntegralMap H.f (H.clock i s x)∈C
    rw [(H.originalClockBand_complete_stays C hC i s x hx).2]
    exact hx
  · let b := actualJointIntegralMap H.f x
    letI := hC b hx
    let q : H.level b := ⟨x,rfl⟩
    have hc : H.CompleteOnLevel b := H.compact_whole_level_original_complete
    exact ⟨(H.clock_native_diffeomorphAt hc i s q).mdifferentiableAt (by simp),
      H.clock_preserves_at_level hc i s q⟩

theorem actualAmbientJointEndpoint_add_on_level {b : Y} (hc : H.CompleteOnLevel b)
    (p : H.level b) (s t : Y) :
    H.actualAmbientJointEndpoint (s+t) p.val =
      H.actualAmbientJointEndpoint s (H.actualAmbientJointEndpoint t p.val) := by
  let q := H.flowOrbit hc p t
  calc
    _ = (H.flowOrbit hc p (s+t)).val := H.actualAmbientJointEndpoint_agrees_levelOrbit hc p (s+t)
    _ = (H.flowOrbit hc q s).val := congrArg Subtype.val ((H.flowAction hc).add_vadd s t p)
    _ = H.actualAmbientJointEndpoint s q.val := (H.actualAmbientJointEndpoint_agrees_levelOrbit hc q s).symm
    _ = H.actualAmbientJointEndpoint s (H.actualAmbientJointEndpoint t p.val) :=
      congrArg (H.actualAmbientJointEndpoint s) (H.actualAmbientJointEndpoint_agrees_levelOrbit hc p t).symm

theorem actualAmbientJointEndpoint_coordinate_single_on_level {b : Y} (hc : H.CompleteOnLevel b)
    (p : H.level b) (i : Fin n) (s : ℝ) :
    H.actualAmbientJointEndpoint (Pi.single i s) p.val = H.clock i s p.val :=
  (H.actualAmbientJointEndpoint_agrees_levelOrbit hc p (Pi.single i s)).trans
    (congrArg Subtype.val (H.flowAction_single hc i s p))

end ActualJointHamiltonianData

#print axioms actualCompactPeriod_pullback_chain_at
#print axioms orderedNativeClocks_fixed_preserving_on_invariant
#print axioms ActualJointHamiltonianData.actualAmbientJointEndpoint_preserves_native_symplectic_at_band
#print axioms ActualJointHamiltonianData.actualAmbientJointEndpoint_add_on_level
#print axioms ActualJointHamiltonianData.actualAmbientJointEndpoint_coordinate_single_on_level
end CannasHarness.Smooth.Ch18JointRegular
