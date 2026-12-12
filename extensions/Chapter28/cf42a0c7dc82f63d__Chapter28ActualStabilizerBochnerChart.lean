import CannasHarness.Chapter28ActualStabilizerHaarCoordinate
import CannasHarness.CodexAIGCChapter23SliceSmoothInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A genuine C-infinity actual STABILIZER chart near an arbitrary
original orbit point, including nonfixed orbits. Only ambient G has a
native Lie atlas. The compact subgroup H is never supplied such an
atlas. This is not yet the associated-bundle orbit tube or symplectic
slice normal form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStabilizerBochnerChart
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23ProperSlice
open CannasHarness.NativeInvariantNeighborhood
open CannasHarness.Chapter28ActualStabilizerCoordinateWindow
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I" => 𝓘(ℝ,E)
variable (ψ : SmoothAction D G E M) (p : M)

/-- Actual native inverse for the actual stabilizer average. No inverse,
linearization, smooth subgroup atlas or averaged jets are assumed. -/
theorem exists_actual_stabilizer_haarCoordinate_inverse :
    ∃ b : OpenPartialHomeomorph E E, (0 : E) ∈ b.source ∧
      b.source ⊆ (stabilizerWindowChart ψ p).target ∧
      EqOn b (actualStabilizerHaarCoordinate ψ p) b.source ∧ b 0 = 0 ∧
      ContMDiffOn I I ∞ b b.source ∧ ContMDiffOn I I ∞ b.symm b.target := by
  let κ := stabilizerWindowChart ψ p
  let A := actualStabilizerHaarCoordinate ψ p
  have h0 : (0 : E) ∈ κ.target := stabilizerWindowChart_zero_target ψ p
  have hC := ((actualStabilizerHaarCoordinate_smooth ψ p) 0 h0).contDiffAt (κ.open_target.mem_nhds h0)
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have hDer : HasFDerivAt A L.toContinuousLinearMap 0 := actualStabilizerHaarCoordinate_hasFDerivAt_zero ψ p
  let a₀ := hC.toOpenPartialHomeomorph A hDer (by simp)
  let a := a₀.restrOpen κ.target κ.open_target
  have ha : (0 : E) ∈ a.source := ⟨hC.mem_toOpenPartialHomeomorph_source hDer (by simp),h0⟩
  have haF : ContMDiffOn I I ∞ a a.source :=
    ((actualStabilizerHaarCoordinate_smooth ψ p).mono (fun _ hx ↦ hx.2)).contMDiffOn
  have hAD : L.toContinuousLinearMap = mfderiv I I a 0 := by
    rw [mfderiv_eq_fderiv]
    exact hDer.fderiv.symm
  obtain ⟨b,hb,hSub,hEq,hF,hI⟩ := exists_smooth_inverse_shrink a 0 ha haF L hAD
  have hbA : EqOn b A b.source := hEq
  exact ⟨b,hb,fun _ hx ↦ (hSub hx).2,hbA,(hbA hb).trans (actualStabilizerHaarCoordinate_zero ψ p),hF,hI⟩

/-- RAW ORIGINAL action and ANY point: a true C-infinity local chart on
ONE open actual stabilizer-invariant domain, conjugating the ACTUAL
stabilizer action to its ACTUAL native derivative representation. The
point need NOT be fixed by G; no native smooth structure on H is added.
This says nothing yet about the full G-orbit associated-bundle tube. -/
theorem exists_actual_original_stabilizer_bochner_chart :
    ∃ e : OpenPartialHomeomorph M E, p ∈ e.source ∧
      e.source ⊆ (stabilizerWindowChart ψ p).source ∧ e p = 0 ∧
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target ∧
      (∀ h : ↥(ψ.stabilizer p), ∀ q : M, ψ.action h.val q ∈ e.source ↔ q ∈ e.source) ∧
      (∀ h : ↥(ψ.stabilizer p), ∀ q ∈ e.source,
        e (ψ.action h.val q) = stabilizerRepresentation ψ p h (e q)) ∧
      EqOn e (fun q ↦ actualStabilizerHaarCoordinate ψ p (stabilizerWindowChart ψ p q)) e.source ∧
      HasFDerivAt (fun x : E ↦ e ((stabilizerWindowChart ψ p).symm x)) (ContinuousLinearMap.id ℝ E) 0 := by
  obtain ⟨b,hb,hbSub,hEq,hb0,hbF,hbI⟩ := exists_actual_stabilizer_haarCoordinate_inverse ψ p
  let κ := stabilizerWindowChart ψ p
  let a := κ.trans b
  have hpκ : p ∈ κ.source := stabilizerWindowChart_mem_source ψ p
  have hκp : κ p = 0 := stabilizerWindowChart_center ψ p
  have hpa : p ∈ a.source := ⟨hpκ,by change κ p ∈ b.source; rwa [hκp]⟩
  have haF : ContMDiffOn I I ∞ a a.source :=
    hbF.comp ((stabilizerWindowChart_smooth ψ p).mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  have haI : ContMDiffOn I I ∞ a.symm a.target :=
    (stabilizerWindowChart_inverse_smooth ψ p).comp (hbI.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  let W := invariantCore (G := ↥(ψ.stabilizer p)) a.source
  have hc : Continuous (fun q : ↥(ψ.stabilizer p) × M ↦ ψ.action q.1.val q.2) :=
    ψ.smooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hW : IsOpen W := isOpen_invariantCore hc a.open_source
  have hpW : p ∈ W := by
    intro h
    change ψ.action h.val p ∈ a.source
    rw [h.property]
    exact hpa
  let e := a.restrOpen W hW
  have hSrc : e.source = W := inter_eq_right.mpr (invariantCore_subset _)
  have hep : p ∈ e.source := hSrc ▸ hpW
  have hSub : e.source ⊆ κ.source := fun _ hx ↦ hx.1.1
  have hInv (h : ↥(ψ.stabilizer p)) (q : M) : ψ.action h.val q ∈ e.source ↔ q ∈ e.source := by
    rw [hSrc]
    exact smul_mem_invariantCore_iff a.source h q
  have heq : EqOn e (fun q ↦ actualStabilizerHaarCoordinate ψ p (κ q)) e.source :=
    fun q hq ↦ hEq hq.1.2
  refine ⟨e,hep,hSub,?_,haF.mono (fun _ hx ↦ hx.1),haI.mono (fun _ hx ↦ hx.1),hInv,?_,heq,?_⟩
  · rw [heq hep]
    change actualStabilizerHaarCoordinate ψ p (κ p) = 0
    rw [hκp,actualStabilizerHaarCoordinate_zero]
  · intro h q hq
    rw [heq ((hInv h q).mpr hq),heq hq]
    have he : κ (ψ.action h.val q) = coordinateFamily ψ p (κ q,h) := by
      unfold coordinateFamily ambientCoordinateFamily
      rw [κ.left_inv (hSub hq)]
    change actualStabilizerHaarCoordinate ψ p (κ (ψ.action h.val q)) =
      stabilizerRepresentation ψ p h (actualStabilizerHaarCoordinate ψ p (κ q))
    rw [he]
    exact actualStabilizerHaarCoordinate_equivariant ψ p (κ.map_source (hSub hq)) h
  · have h0 := stabilizerWindowChart_zero_target ψ p
    have hc0 : ContinuousAt κ.symm 0 := κ.continuousOn_symm.continuousAt (κ.open_target.mem_nhds h0)
    have hNear : ∀ᶠ x in 𝓝 (0 : E), x ∈ κ.target ∧ κ.symm x ∈ e.source := by
      have hn := hc0.eventually (show e.source ∈ 𝓝 (κ.symm 0) from by
        rw [stabilizerWindowChart_symm_zero]
        exact e.open_source.mem_nhds hep)
      have ht : ∀ᶠ x in 𝓝 (0 : E), x ∈ κ.target := κ.open_target.mem_nhds h0
      exact ht.and hn
    have hGerm : (fun x : E ↦ e (κ.symm x)) =ᶠ[𝓝 0] actualStabilizerHaarCoordinate ψ p := by
      filter_upwards [hNear] with x hx
      rw [heq hx.2]
      change actualStabilizerHaarCoordinate ψ p (κ (κ.symm x)) = actualStabilizerHaarCoordinate ψ p x
      rw [κ.right_inv hx.1]
    exact (actualStabilizerHaarCoordinate_hasFDerivAt_zero ψ p).congr_of_eventuallyEq hGerm

end CannasHarness.Chapter28ActualStabilizerBochnerChart
