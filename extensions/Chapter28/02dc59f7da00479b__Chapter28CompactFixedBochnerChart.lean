import CannasHarness.Chapter28CompactFixedTangentAverage
import CannasHarness.CodexAIGCChapter23SliceSmoothInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Actual ordinary C∞ Bochner linearization for an arbitrary ORIGINAL
smooth compact-group manifold at a common fixed point. The chart and the linear action
are CONSTRUCTED from the original native action. This is not yet a
symplectic linearization, weight classification, or Delzant uniqueness.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CompactFixedBochnerChart
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23ProperSlice
open CannasHarness.NativeInvariantNeighborhood
open CannasHarness.Chapter28CompactFixedCoordinateWindow
open CannasHarness.Chapter28CompactFixedTangentAverage
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
variable (ψ : SmoothAction D G E M) (p : M) (hp : ∀ u : G, ψ.action u p = p)

/-- The ACTUAL averaged original coordinate has a native C∞ local inverse.
Neither an inverse nor a linearizing chart is part of the hypotheses. -/
theorem exists_smooth_haarCoordinate_inverse :
    ∃ b : OpenPartialHomeomorph E E, (0 : E) ∈ b.source ∧
      b.source ⊆ (originalWindowChart ψ p).target ∧
      EqOn b (actualHaarCoordinate ψ p hp) b.source ∧ b 0 = 0 ∧
      ContMDiffOn I I ∞ b b.source ∧ ContMDiffOn I I ∞ b.symm b.target := by
  let κ := originalWindowChart ψ p
  let A := actualHaarCoordinate ψ p hp
  have h0 : (0 : E) ∈ κ.target := originalWindowChart_zero_target ψ p hp
  have hC := ((actualHaarCoordinate_contDiffOn ψ p hp) 0 h0).contDiffAt
    (κ.open_target.mem_nhds h0)
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have hDer : HasFDerivAt A L.toContinuousLinearMap 0 := actualHaarCoordinate_hasFDerivAt_zero ψ p hp
  let a₀ := hC.toOpenPartialHomeomorph A hDer (by simp)
  let a := a₀.restrOpen κ.target κ.open_target
  have ha : (0 : E) ∈ a.source := ⟨hC.mem_toOpenPartialHomeomorph_source hDer (by simp),h0⟩
  have hAF : ContMDiffOn I I ∞ a a.source :=
    ((actualHaarCoordinate_contDiffOn ψ p hp).mono (fun _ hx ↦ hx.2)).contMDiffOn
  have hAD : L.toContinuousLinearMap = mfderiv I I a 0 := by
    rw [mfderiv_eq_fderiv]
    exact hDer.fderiv.symm
  obtain ⟨b,hb,hba,hEq,hF,hI⟩ := exists_smooth_inverse_shrink a 0 ha hAF L hAD
  have hbA : EqOn b A b.source := hEq
  exact ⟨b,hb,fun _ hx ↦ (hba hx).2,hbA,(hbA hb).trans (actualHaarCoordinate_zero ψ p hp),hF,hI⟩

/-- An actual C∞ Bochner chart on the ORIGINAL manifold and unchanged atlas.
Its source is ONE genuine G-invariant neighborhood of p. Equivariance
holds for ALL group elements on that SAME source. The comparison action is
EXACTLY the original native derivative at p, not a supplied representation.
The final derivative normalization is in the actual preferred centered
original coordinates. No symplectic conclusion is asserted here. -/
theorem exists_original_smooth_equivariant_chart :
    ∃ e : OpenPartialHomeomorph M E,
      p ∈ e.source ∧ e.source ⊆ (originalWindowChart ψ p).source ∧ e p = 0 ∧
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target ∧
      (∀ (u : G) (q : M), ψ.action u q ∈ e.source ↔ q ∈ e.source) ∧
      (∀ (u : G) (q : M), q ∈ e.source →
        e (ψ.action u q) = fixedTangentRepresentation ψ p hp u (e q)) ∧
      EqOn e (fun q ↦ actualHaarCoordinate ψ p hp (originalWindowChart ψ p q)) e.source ∧
      HasFDerivAt (fun x : E ↦ e ((originalWindowChart ψ p).symm x))
        (ContinuousLinearMap.id ℝ E) 0 := by
  obtain ⟨b,hb,hbsub,hEq,hb0,hbF,hbI⟩ := exists_smooth_haarCoordinate_inverse ψ p hp
  let κ := originalWindowChart ψ p
  let a := κ.trans b
  have hpκ : p ∈ κ.source := originalWindowChart_mem_source ψ p hp
  have hκp : κ p = 0 := originalWindowChart_center ψ p
  have hpa : p ∈ a.source := ⟨hpκ,by change κ p ∈ b.source; rwa [hκp]⟩
  have haF : ContMDiffOn I I ∞ a a.source :=
    hbF.comp ((originalWindowChart_contMDiffOn ψ p).mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  have haI : ContMDiffOn I I ∞ a.symm a.target :=
    (originalWindowChart_symm_contMDiffOn ψ p).comp (hbI.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  letI : MulAction G M := ψ.toMulAction
  let W := invariantCore (G := G) a.source
  have hW : IsOpen W := isOpen_invariantCore ψ.smooth.continuous a.open_source
  have hpW : p ∈ W := by
    intro u
    change ψ.action u p ∈ a.source
    rw [hp u]
    exact hpa
  let e := a.restrOpen W hW
  have hSrc : e.source = W := inter_eq_right.mpr (invariantCore_subset _)
  have hep : p ∈ e.source := hSrc ▸ hpW
  have hsub : e.source ⊆ κ.source := fun _ hx ↦ hx.1.1
  have hInv (u : G) (q : M) : ψ.action u q ∈ e.source ↔ q ∈ e.source := by
    rw [hSrc]
    exact smul_mem_invariantCore_iff a.source u q
  have heq : EqOn e (fun q ↦ actualHaarCoordinate ψ p hp (κ q)) e.source := by
    intro q hq
    exact hEq hq.1.2
  refine ⟨e,hep,hsub,?_,haF.mono (fun _ hx ↦ hx.1),haI.mono (fun _ hy ↦ hy.1),hInv,?_,heq,?_⟩
  · rw [heq hep]
    change actualHaarCoordinate ψ p hp (κ p) = 0
    rw [hκp,actualHaarCoordinate_zero]
  · intro u q hq
    have huq : ψ.action u q ∈ e.source := (hInv u q).mpr hq
    rw [heq huq,heq hq]
    change actualHaarCoordinate ψ p hp (κ (ψ.action u q)) =
      fixedTangentRepresentation ψ p hp u (actualHaarCoordinate ψ p hp (κ q))
    have hκq : κ (ψ.action u q) = coordinateAction ψ p (κ q,u) := by
      unfold coordinateAction
      rw [κ.left_inv (hsub hq)]
    rw [hκq]
    exact actualHaarCoordinate_equivariant ψ p hp (κ.map_source (hsub hq)) u
  · have h0t : (0 : E) ∈ κ.target := originalWindowChart_zero_target ψ p hp
    have hκ0 : κ.symm 0 = p := originalWindowChart_symm_zero ψ p hp
    have hnear : ∀ᶠ x in 𝓝 (0 : E), x ∈ κ.target ∧ κ.symm x ∈ e.source := by
      have hc : ContinuousAt κ.symm 0 := κ.continuousOn_symm.continuousAt (κ.open_target.mem_nhds h0t)
      have hn : ∀ᶠ x in 𝓝 (0 : E), κ.symm x ∈ e.source :=
        hc.eventually (by
          change e.source ∈ 𝓝 (κ.symm 0)
          rw [hκ0]
          exact e.open_source.mem_nhds hep)
      have ht : ∀ᶠ x in 𝓝 (0 : E), x ∈ κ.target := κ.open_target.mem_nhds h0t
      exact ht.and hn
    have hEventually : (fun x : E ↦ e (κ.symm x)) =ᶠ[𝓝 0] actualHaarCoordinate ψ p hp := by
      filter_upwards [hnear] with x hx
      rw [heq hx.2]
      change actualHaarCoordinate ψ p hp (κ (κ.symm x)) = actualHaarCoordinate ψ p hp x
      rw [κ.right_inv hx.1]
    exact (actualHaarCoordinate_hasFDerivAt_zero ψ p hp).congr_of_eventuallyEq hEventually

end CannasHarness.Chapter28CompactFixedBochnerChart
