import CannasHarness.Chapter28RegularToricStabilizerDerivative
import CannasHarness.NativeTorsionTangentKernel

/-!
# Actual general-dimensional regular toric free locus

The stabilizer is proved finite, its actual derivative is proved identity,
and the exact historical finite-order smooth-action rigidity theorem gives
that it is actually trivial. Effectiveness and connectedness come from the
full toric hypotheses. No finite/Lagrangian/faithful-derivative hypothesis is
added, and no arbitrary-toric classification or global quotient chart is claimed.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RegularToricFree
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Chapter28RegularToricOrbitGeometry
open CannasHarness.Chapter28RegularToricStabilizerDerivative

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Every actual regular point of an effective Hamiltonian toric action is free. -/
theorem regular_toric_point_free
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (ht : IsSymplecticToric ψ w μ) (p : M)
    (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    ∀ g : G, ψ.action g p = p → g = 1 := by
  intro g hgp
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : MulAction G M := ψ.toMulAction
  letI : FaithfulSMul G M := ⟨fun {a b} hab ↦ by
    have he : ∀ q : M, ψ.action (b⁻¹ * a) q = q := by
      intro q
      have hh : ψ.action a q = ψ.action b q := hab q
      rw [ψ.mul,hh,← ψ.mul,inv_mul_cancel,ψ.one]
    exact (inv_mul_eq_one.mp (ht.effective (b⁻¹ * a) he)).symm⟩
  letI : Finite ↥(ψ.stabilizer p) := regular_hamiltonian_stabilizer_finite ψ w μ ht.moment_map p hreg
  let gS : ↥(ψ.stabilizer p) := ⟨g,hgp⟩
  have hg : IsOfFinOrder g :=
    (ψ.stabilizer p).subtype.isOfFinOrder (isOfFinOrder_of_finite gS)
  have hs (h : G) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) 1 (fun q : M ↦ h • q) :=
    (ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)
  have hD := regular_toric_stabilizer_mfderiv_eq_id ψ w μ ht p hreg gS
  have hT (v : TangentSpace 𝓘(ℝ,E) p) :
      tangentMap 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : M ↦ g • q)
        (⟨p,v⟩ : TangentBundle 𝓘(ℝ,E) M) = ⟨p,v⟩ := by
    have hv := DFunLike.congr_fun hD v
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v = v at hv
    exact congrArg₂ (fun (q : M) (u : E) ↦ (⟨q,u⟩ : TangentBundle 𝓘(ℝ,E) M)) hgp hv
  exact CannasHarness.NativeDelzant.eq_one_of_finiteOrder_trivial_tangent_action hs g hg hT

/-- Literal equality for the actual subgroup, not merely its Lie algebra. -/
theorem regular_toric_stabilizer_eq_bot
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (ht : IsSymplecticToric ψ w μ) (p : M)
    (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    ψ.stabilizer p = ⊥ := by
  apply le_antisymm
  · intro g hg
    change g = 1
    exact regular_toric_point_free ψ w μ ht p hreg g hg
  · exact bot_le

end CannasHarness.Chapter28RegularToricFree
