import CannasHarness.Ch22CoadjointStabilizerLocalRank
import CannasHarness.Ch22EmbeddedSubgroupAtlas

/-! Cannas HW17(3), p.139/PDF147:b003, any finite-dimensional real Lie group.
The actual stabilizer subgroup with its inherited topology receives
the explicit native atlas and actual smooth group operations. The
differential of its actual inclusion at its actual unit is injective
and has image precisely the kernel of the original signed pairing.
No smooth stabilizer, tangent identification, Lie subgroup theorem
or global embedded coadjoint orbit is assumed. The unit chart comes
from the actual local constant-rank theorem; compactness is not needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch22CoadjointStabilizerLieAlgebra
open Ch22NativeCoadjointAction Ch22NativeAdjointBracket Ch22NativeRegularFiber
  Ch22CompactCoadjointStabilizer Ch22CoadjointStabilizerLocalRank Ch22EmbeddedSubgroupAtlas

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- Exact original, with no compactness or embedded-orbit hypothesis: Lie group structure on the actual coadjoint
stabilizer and actual differential image equal to the printed radical. -/
theorem coadjoint_stabilizer_lie_algebra (ξ : DualModel D) :
    letI : MulAction G (DualModel D) := coadjointAction
    let H := MulAction.stabilizer G ξ
    let K := coadjointKernel (G := G) ξ
    ∃ A : ChartedSpace K H,
      letI : ChartedSpace K H := A
      IsManifold 𝓘(ℝ,K) ∞ H ∧ LieGroup 𝓘(ℝ,K) ∞ H ∧
      IsEmbedding (Subtype.val : H → G) ∧
      ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,D) ∞ (Subtype.val : H → G) ∧
      (∀ h : H, Injective (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) (Subtype.val : H → G) h)) ∧
      (show K →L[ℝ] D from mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) (Subtype.val : H → G) (1 : H)).range = K ∧
      (∀ X : D, X ∈
        (show K →L[ℝ] D from mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) (Subtype.val : H → G) (1 : H)).range ↔
        ∀ Y : D, ξ (tangentBracket (G := G) X Y) = 0) := by
  classical
  letI : MulAction G (DualModel D) := coadjointAction
  let H := MulAction.stabilizer G ξ
  let K := coadjointKernel (G := G) ξ
  obtain ⟨P⟩ := actual_stabilizer_patch_from_local_rank (G := G) ξ
  have hFiber : {g : G | coadjointEval (G := G) ξ g = coadjointEval (G := G) ξ 1}
      = (H : Set G) := by
    ext g
    change coadjointEval (G := G) ξ g = coadjointEval (G := G) ξ 1 ↔ g ∈ H
    calc
      _ ↔ coadjointEval (G := G) ξ g = ξ := by rw [coadjointEval_one]
      _ ↔ g ∈ H := (MulAction.mem_stabilizer_iff (a := ξ) (g := g)).symm
  let B : UnitSubgroupPatch (D := D) (K := K) H :=
    ⟨P.ambient,P.parameters,P.sectionMap,P.readout,P.ambient_open,P.ambient_center,
      P.parameters_open,P.parameters_zero,P.section_zero,P.readout_zero,P.section_smooth,
      P.readout_smooth,P.readout_section,P.section_image.trans (congrArg (fun S => S ∩ P.ambient) hFiber)⟩
  let A := subgroupAtlas H B
  letI : ChartedSpace K H := A
  letI : IsManifold 𝓘(ℝ,K) ∞ H := subgroupAtlas_manifold H B
  have hLG : LieGroup 𝓘(ℝ,K) ∞ H := subgroupAtlas_lieGroup H B
  let j : H → G := Subtype.val
  have hj : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,D) ∞ j := subgroup_inclusion_smooth H B
  have hjD := subgroup_inclusion_derivative_injective H B
  let T : K →L[ℝ] D := mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) j (1 : H)
  have hrange : T.range = K := by
    apply le_antisymm
    · rintro X ⟨v,rfl⟩
      have hConst : coadjointEval (G := G) ξ ∘ j = (fun _ : H => ξ) := by
        funext h
        exact MulAction.mem_stabilizer_iff.mp h.property
      have hc := mfderiv_comp (1 : H)
        ((coadjointEval_smooth (G := G) ξ).mdifferentiableAt (x := j 1) (by simp))
        (hj.mdifferentiableAt (by simp))
      rw [hConst,mfderiv_const] at hc
      have he := congrArg (fun L : K →L[ℝ] DualModel D => L v) hc
      exact he.symm
    · intro X hX
      have hmem (v : K) (hv : v ∈ P.parameters) : P.sectionMap v ∈ H := by
        have hi : P.sectionMap v ∈ P.sectionMap '' P.parameters := ⟨v,hv,rfl⟩
        change P.sectionMap v ∈ B.sectionMap '' B.parameters at hi
        rw [B.image_exact] at hi
        exact hi.1
      let σ : K → H := fun v =>
        if hv : v ∈ P.parameters then ⟨P.sectionMap v,hmem v hv⟩ else 1
      have hσ₀ : σ 0 = 1 := by
        apply Subtype.ext
        simpa only [σ,dif_pos P.parameters_zero,Subgroup.coe_one] using P.section_zero
      have he : j ∘ σ =ᶠ[𝓝 (0 : K)] P.sectionMap := by
        filter_upwards [P.parameters_open.mem_nhds P.parameters_zero] with v hv
        change (σ v).val = P.sectionMap v
        simp only [σ,dif_pos hv]
      have hσA : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,D) ∞ (j ∘ σ) (0 : K) :=
        ((P.section_smooth 0 P.parameters_zero).contMDiffAt
          (P.parameters_open.mem_nhds P.parameters_zero)).congr_of_eventuallyEq he
      have hσ : ContMDiffAt 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ σ (0 : K) := smooth_into_subgroup_at H B σ 0 hσA
      have hc := mfderiv_comp (0 : K) (hj.mdifferentiableAt (x := σ 0) (by simp))
        (hσ.mdifferentiableAt (by simp))
      have hD : mfderiv 𝓘(ℝ,K) 𝓘(ℝ,D) P.sectionMap (0 : K) = K.subtypeL :=
        P.section_derivative
      rw [he.mfderiv_eq,hD,hσ₀] at hc
      let v : K := ⟨X,hX⟩
      refine ⟨mfderiv 𝓘(ℝ,K) 𝓘(ℝ,K) σ 0 v,?_⟩
      exact (congrArg (fun L : K →L[ℝ] D => L v) hc).symm
  refine ⟨A,inferInstance,hLG,IsEmbedding.subtypeVal,hj,hjD,hrange,?_⟩
  intro X
  change X ∈ T.range ↔ _
  rw [hrange]
  exact coadjointKernel_mem_iff_pairing (G := G) ξ X

end CannasHarness.Smooth.Ch22CoadjointStabilizerLieAlgebra
