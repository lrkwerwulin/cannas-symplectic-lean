import CannasHarness.Chapter18ActualCompactBandNormalizedAnglePullback

/-! Exact kernel of the actual real angle endpoint on one common
compact regular value window. Its literal image consists exactly of
the real connected components containing the native regular section. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice
variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)
variable {c : Fin n → ℝ}
variable (D : JointRegularAtlasData (E := E) (Fin n → ℝ) (actualJointIntegralMap H.f) c)

def actualSelectedConnectedLevelBand (p : H.level c) (U : Set Y) : Set M :=
  {x | ∃ b∈U, ∃ q r : H.level b, q.val=D.actualNearbyLevelSection p b ∧
    r.val=x ∧ r∈connectedComponent q}

theorem actualPeriodAngleEndpoint_eq_iff_integral_diff (p : H.level c)
    (C : Opens Y) (hC : ∀ b∈C, CompactSpace (H.level b))
    {U : Set Y} (hUC : U⊆C) (hUS : U⊆D.actualNearbyLevelSectionDomain p)
    (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ b∈C, ∀ r : H.level b, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) r.val))
    (v : Y → Fin n → Y) (hInv : ∀ b∈U, (periodFrameCLM (v b)).IsInvertible)
    (hExact : ∀ b∈U, ∀ (q r : H.level b) (hb : H.CompleteOnLevel b),
      q.val = D.actualNearbyLevelSection p b → r ∈ connectedComponent q →
      ∀ t : Y, t ∈ H.periodGroup hb r ↔ ∃ z : IntPeriodBlock n, t=periodFrameCLM (v b) (castBlock z))
    (x y : Y×Y) (hx : x.1∈U) (hy : y.1∈U) :
    H.actualPeriodAngleEndpoint D p v x=H.actualPeriodAngleEndpoint D p v y ↔
      x.1=y.1 ∧ ∃ k : IntPeriodBlock n, x.2-y.2=castBlock k := by
  let G := H.actualPeriodAngleEndpoint D p v
  let σ := D.actualNearbyLevelSection p
  have hSame (b : Y) (hb : b∈U) (s t : Y) :
      G (b,s)=G (b,t) ↔ ∃ k : IntPeriodBlock n,s-t=castBlock k := by
    let A := periodFrameCLM (v b)
    letI := hC b (hUC hb)
    let hcb : H.CompleteOnLevel b := H.compact_whole_level_original_complete
    let q : H.level b := ⟨σ b,(D.actualNearbyLevelSection_smooth_section p).2 b (hUS hb)⟩
    have hVal (a : Y) : G (b,a)=(H.flowOrbit hcb q (A a)).val :=
      H.actualAmbientJointEndpoint_agrees_levelOrbit hcb q (A a)
    have hd : Module.finrank ℝ E=Module.finrank ℝ Y+Module.finrank ℝ Y := by simp [hdim,two_mul]
    let Db := actualJointRegularAtlas (Q := Y) (actualJointIntegralMap H.f) b
      (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)) (hReg b (hUC hb)) hd
    rw [hVal s,hVal t,Subtype.val_inj,H.flowOrbit_eq_iff_period_diff hcb Db hdim (hReg b (hUC hb)) q]
    have hh := hExact b hb q q hcb rfl mem_connectedComponent (A s-A t)
    change A s-A t∈H.periodGroup hcb q ↔ _
    rw [hh,←map_sub]
    exact ⟨fun ⟨k,hk⟩ => ⟨k,(hInv b hb).injective hk⟩,fun ⟨k,hk⟩ => ⟨k,congrArg A hk⟩⟩
  have hG (z : Y×Y) (hz : z.1∈U) : actualJointIntegralMap H.f (G z)=z.1 :=
    (H.actualBaseTimeEndpoint_smooth_integral_law D p C hC).2.2
      (show actualPeriodFrameSubstitution v z ∈ H.actualBaseTimeDomain D p C from ⟨hUS hz,hUC hz⟩)
  rcases x with ⟨b,s⟩
  rcases y with ⟨d,t⟩
  change G (b,s)=G (d,t) ↔ b=d ∧ ∃ k:IntPeriodBlock n,s-t=castBlock k
  constructor
  · intro he
    have hbd : b=d := (hG (b,s) hx).symm.trans (congrArg (actualJointIntegralMap H.f) he |>.trans (hG (d,t) hy))
    subst d
    exact ⟨rfl,(hSame b hx s t).mp he⟩
  · rintro ⟨rfl,h⟩
    exact (hSame b hx s t).mpr h

theorem actualPeriodAngleEndpoint_image_eq_selected_component_band (p : H.level c)
    (C : Opens Y) (hC : ∀ b∈C, CompactSpace (H.level b))
    {U : Set Y} (hUC : U⊆C) (hUS : U⊆D.actualNearbyLevelSectionDomain p)
    (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ b∈C, ∀ r : H.level b, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) r.val))
    (v : Y → Fin n → Y) (hInv : ∀ b∈U, (periodFrameCLM (v b)).IsInvertible) :
    H.actualPeriodAngleEndpoint D p v '' (Prod.fst ⁻¹' U) =
      H.actualSelectedConnectedLevelBand D p U := by
  let G := H.actualPeriodAngleEndpoint D p v
  let σ := D.actualNearbyLevelSection p
  have hd : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by simp [hdim,two_mul]
  let Db (b : Y) (hb : b∈U) := actualJointRegularAtlas (Q := Y) (actualJointIntegralMap H.f) b
    (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)) (hReg b (hUC hb)) hd
  ext x
  constructor
  · rintro ⟨⟨b,θ⟩,hb,rfl⟩
    have hb' : b∈U := hb
    letI := hC b (hUC hb')
    let hcb : H.CompleteOnLevel b := H.compact_whole_level_original_complete
    let q : H.level b := ⟨σ b,(D.actualNearbyLevelSection_smooth_section p).2 b (hUS hb')⟩
    let t := periodFrameCLM (v b) θ
    let r := H.flowOrbit hcb q t
    have hr : r∈connectedComponent q := by
      rw [←H.flowOrbit_eq_connectedComponent hcb (Db b hb') hdim (hReg b (hUC hb')) q]
      exact ⟨t,rfl⟩
    exact ⟨b,hb',q,r,rfl,(H.actualAmbientJointEndpoint_agrees_levelOrbit hcb q t).symm,hr⟩
  · rintro ⟨b,hb,q,r,hq,hr,hrq⟩
    letI := hC b (hUC hb)
    let hcb : H.CompleteOnLevel b := H.compact_whole_level_original_complete
    rw [←H.flowOrbit_eq_connectedComponent hcb (Db b hb) hdim (hReg b (hUC hb)) q] at hrq
    obtain ⟨t,ht⟩ := hrq
    obtain ⟨θ,hθ⟩ := (hInv b hb).surjective t
    refine ⟨(b,θ),hb,?_⟩
    change H.actualAmbientJointEndpoint (periodFrameCLM (v b) θ) (σ b)=x
    change q.val=σ b at hq
    rw [hθ,←hq,H.actualAmbientJointEndpoint_agrees_levelOrbit hcb q t,ht]
    exact hr

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actualPeriodAngleEndpoint_eq_iff_integral_diff
#print axioms ActualJointHamiltonianData.actualPeriodAngleEndpoint_image_eq_selected_component_band
end CannasHarness.Smooth.Ch18JointRegular
