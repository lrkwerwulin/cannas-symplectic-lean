import CannasHarness.Chapter18CompactPeriodCenteredCubeArithmetic
import CannasHarness.Chapter18ActualCompactBandSmoothPeriodBranch

/-! Continue the finitely many genuine central periods on a common
nearby domain. Invertibility of the continued real frame is open;
its actual integer image already belongs to the nearby true group. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11400000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice
variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

theorem actual_compact_band_continued_integral_frame {c : Y}
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (p : H.level c) (C : Opens Y) (hc₀ : c∈C)
    (hC : ∀ b ∈ C, CompactSpace (H.level b))
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ q : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (hc : H.CompleteOnLevel c) (L : Y ≃ₗ[ℝ] Y)
    (hBasis : ∀ t : Y, t ∈ H.periodGroup hc p ↔ ∃ z : Fin n → ℤ, t = L (castBlock z)) :
    ∃ S : Opens Y, c∈S ∧ (S : Set Y) ⊆ C ∧ (S : Set Y) ⊆ D.actualNearbyLevelSectionDomain p ∧
      ∃ v : Y → Fin n → Y,
        (∀ i, ContMDiffOn IY IY ∞ (fun b => v b i) (S : Set Y)) ∧
        periodFrameCLM (v c) = L.toContinuousLinearEquiv.toContinuousLinearMap ∧
        (∀ b ∈ S, (periodFrameCLM (v b)).IsInvertible) ∧
        ∀ b ∈ S, ∀ (q : H.level b) (hcb : H.CompleteOnLevel b),
          q.val = D.actualNearbyLevelSection p b →
          ∀ z : IntPeriodBlock n, periodFrameCLM (v b) (castBlock z) ∈ H.periodGroup hcb q := by
  classical
  have hbasis (i : Fin n) : L (standardPeriodCoordinateVector i) ∈ H.periodGroup hc p := by
    apply (hBasis _).mpr
    refine ⟨(Pi.single i (1:ℤ) : Fin n → ℤ),congrArg L ?_⟩
    funext j
    by_cases hji : j=i
    · subst j
      simp [castBlock,standardPeriodCoordinateVector]
    · simp only [castBlock,standardPeriodCoordinateVector,Pi.single_eq_of_ne hji,Int.cast_zero]
  choose S_i h₀_i hCi f_i hSmooth_i hAt_i hPer_i using
    (fun i : Fin n => H.actual_compact_regular_period_branch_with_native_membership
      D p C hc₀ hC hdim hreg hc (L (standardPeriodCoordinateVector i)) (hbasis i))
  let v : Y → Fin n → Y := fun b i => f_i i b
  let S0 : Set Y := ((⋂ i : Fin n, (S_i i : Set Y)) ∩ (C : Set Y)) ∩ D.actualNearbyLevelSectionDomain p
  have hS0 : IsOpen S0 :=
    ((isOpen_iInter_of_finite (fun i => (S_i i).isOpen)).inter C.isOpen).inter
      (D.actualNearbyLevelSectionDomain p).isOpen
  have hcS0 : c∈S0 := ⟨⟨Set.mem_iInter.mpr h₀_i,hc₀⟩,(D.actualNearbyLevelSection_at_center p).1⟩
  have hv_i (i : Fin n) : ContMDiffOn IY IY ∞ (fun b => v b i) S0 :=
    (hSmooth_i i).mono (fun _ hb => Set.mem_iInter.mp hb.1.1 i)
  let A : Y → (Y→L[ℝ]Y) := fun b => periodFrameCLM (v b)
  have hAc : ContinuousOn A S0 := periodFrameCLM_continuousOn v (fun i => (hv_i i).continuousOn)
  have hA0 : A c = L.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext u i
    have hg : v c = fun j => L (standardPeriodCoordinateVector j) := funext hAt_i
    change periodFrameCLM (v c) u i = L u i
    rw [hg]
    exact congrArg (fun x : Y => x i) (periodFrameCLM_of_linear L.toLinearMap u)
  let U : Set (Y→L[ℝ]Y) := range (fun e : Y ≃L[ℝ] Y => e.toContinuousLinearMap)
  let S : Opens Y := ⟨S0 ∩ A ⁻¹' U,hAc.isOpen_inter_preimage hS0 ContinuousLinearEquiv.isOpen⟩
  have hcS : c∈S := ⟨hcS0,⟨L.toContinuousLinearEquiv,hA0.symm⟩⟩
  refine ⟨S,hcS,(fun _ hb => hb.1.1.2),(fun _ hb => hb.1.2),v,
    (fun i => (hv_i i).mono inter_subset_left),hA0,(fun _ hb => hb.2),?_⟩
  intro b hb q hcb hq z
  apply periodFrameCLM_integer_mem
  intro i
  obtain ⟨p_i,h_i,hqi,hvi⟩ := hPer_i i b (Set.mem_iInter.mp hb.1.1.1 i)
  have he : p_i=q := Subtype.ext (hqi.trans hq.symm)
  subst p_i
  exact hvi

end ActualJointHamiltonianData
#print axioms ActualJointHamiltonianData.actual_compact_band_continued_integral_frame
end CannasHarness.Smooth.Ch18JointRegular
