import CannasHarness.Chapter18ActualCompactBandPeriodEndpointIFT

/-! Genuine IFT continuation of any actual fixed period to a smooth
branch of actual periods on nearby compact regular levels. This does
not yet identify the entire period lattice or assert action-angle
coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11200000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n → ℝ) × (Fin n → ℝ))

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

/-- Continue one actual period through its actual original central
point. Nearby base points are on the genuine smooth section made
from the original submersion chart. Period membership at each nearby
point uses the actual native complete Hamiltonian action there. -/
theorem actual_compact_regular_period_branch_with_native_membership {c : Y}
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (p : H.level c) (C : Opens Y) (hc₀ : c∈C)
    (hC : ∀ b ∈ C, CompactSpace (H.level b))
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ q : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (hc : H.CompleteOnLevel c) (τ : Y) (hτ : τ ∈ H.periodGroup hc p) :
    ∃ S : Opens Y, c∈S ∧ (S : Set Y) ⊆ C ∧
      ∃ ρ : Y → Y, ContMDiffOn IY IY ∞ ρ (S : Set Y) ∧ ρ c = τ ∧
        ∀ b ∈ S, ∃ (q : H.level b) (hcb : H.CompleteOnLevel b),
          q.val = D.actualNearbyLevelSection p b ∧ ρ b ∈ H.periodGroup hcb q := by
  let f := actualJointIntegralMap H.f
  let F := H.actualBaseTimeEndpoint D p
  let σ := D.actualNearbyLevelSection p
  let W := H.actualBaseTimeDomain D p C
  have hMain := H.actualBaseTimeEndpoint_smooth_integral_law D p C hC
  have hSec := D.actualNearbyLevelSection_smooth_section p
  have hσ₀ : σ c = p.val := (D.actualNearbyLevelSection_at_center p).2
  have hZ : F (c,τ) = σ c :=
    (H.actualBaseTimeEndpoint_on_centerLevel D p hc τ).trans
      ((congrArg Subtype.val ((H.mem_periodGroup hc p τ).mp hτ)).trans hσ₀.symm)
  obtain ⟨e,hz,he⟩ := H.actualBaseTimeEndpoint_localDiffeomorph D p C hc₀ hC hdim hreg τ
  let V : Set M := e.target ∩ e.symm ⁻¹' W
  have hV : IsOpen V :=
    e.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage e.open_target hMain.1
  have hcen : e (c,τ) = σ c := (he hz).symm.trans hZ
  have hInv₀ : e.symm (e (c,τ)) = (c,τ) := e.toPartialEquiv.left_inv hz
  have hσc : σ c ∈ V := by
    rw [←hcen]
    refine ⟨e.toPartialEquiv.map_source hz,?_⟩
    change e.symm (e (c,τ)) ∈ W
    have hZW : (c,τ) ∈ W := ⟨(D.actualNearbyLevelSection_at_center p).1,hc₀⟩
    exact hInv₀.symm ▸ hZW
  let B : Set Y := ((D.actualNearbyLevelSectionDomain p : Set Y) ∩ σ ⁻¹' V) ∩ C
  have hBo : IsOpen B :=
    (hSec.1.continuousOn.isOpen_inter_preimage (D.actualNearbyLevelSectionDomain p).isOpen hV).inter
      C.isOpen
  let S : Opens Y := ⟨B,hBo⟩
  let ρ : Y → Y := fun b => (e.symm (σ b)).2
  have hcS : c∈S := ⟨⟨(D.actualNearbyLevelSection_at_center p).1,hσc⟩,hc₀⟩
  have heS : ContMDiffOn IY IYY ∞ (e.symm ∘ σ) B :=
    e.contMDiffOn_invFun.comp (hSec.1.mono (fun b hb => hb.1.1)) (fun b hb => hb.1.2.1)
  have hρ : ContMDiffOn IY IY ∞ ρ B :=
    (ContinuousLinearMap.snd ℝ Y Y).contDiff.contMDiff.comp_contMDiffOn heS
  have hρ₀ : ρ c = τ := by
    change (e.symm (σ c)).2 = τ
    exact congrArg Prod.snd ((congrArg (fun y : M => e.symm y) hcen.symm).trans hInv₀)
  refine ⟨S,hcS,fun b hb => hb.2,ρ,hρ,hρ₀,?_⟩
  intro b hb
  have hB : f (σ b) = b := hSec.2 b hb.1.1
  have hVT : σ b ∈ e.target := hb.1.2.1
  have hVW : e.symm (σ b) ∈ W := hb.1.2.2
  have heV : F (e.symm (σ b)) = σ b := (he (e.toPartialEquiv.map_target hVT)).trans (e.toPartialEquiv.right_inv hVT)
  have hbc : (e.symm (σ b)).1 = b :=
    (hMain.2.2 hVW).symm.trans ((congrArg f heV).trans hB)
  have hr : e.symm (σ b) = (b,ρ b) := Prod.ext hbc rfl
  have hF : H.actualAmbientJointEndpoint (ρ b) (σ b) = σ b := by
    rw [hr] at heV
    exact heV
  let q : H.level b := ⟨σ b,hB⟩
  letI := hC b hb.2
  let hcB : H.CompleteOnLevel b := H.compact_whole_level_original_complete
  refine ⟨q,hcB,rfl,(H.mem_periodGroup hcB q (ρ b)).mpr (Subtype.ext ?_)⟩
  exact (H.actualAmbientJointEndpoint_agrees_levelOrbit hcB q (ρ b)).symm.trans hF

end ActualJointHamiltonianData
#print axioms ActualJointHamiltonianData.actual_compact_regular_period_branch_with_native_membership
end CannasHarness.Smooth.Ch18JointRegular
