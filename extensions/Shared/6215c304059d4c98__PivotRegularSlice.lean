import CannasHarness.ActualRegularPrefixFiberConnected
import CannasHarness.MomentDirectionCoordinates
import CannasHarness.SingularSegmentAssembly

set_option autoImplicit false
noncomputable section
open Set Function ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27PivotRegularSlice

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27IntegralMomentPullback
open Ch27IntegralPivot Ch27MomentDirectionCoordinates
open Ch27ActualRegularPrefixFiberConnected
open CannasHarness.SingularSegmentAssembly

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]

/-- After the actual integral change of coordinates, the literal regular
prefix theorem applies to each regular rational-line slice. -/
theorem actual_pivot_regular_slice_last_fibers (n : ℕ) (d : Fin (n+1) → ℤ)
    (j : Fin (n+1)) (hj : d j ≠ 0) :
    letI := periodOneTorusChartedSpace (n+1)
    letI := periodOneTorus_lieGroup (n+1)
    ∀ (ψ : SmoothAction (TorusVector (n+1)) (PeriodOneGroup (n+1)) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector (n+1) →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ψ.IsSymplectic w →
      ∀ b : TorusVector n,
      let f : M → TorusVector (n+1) := dualCoords ∘ μ
      let e := pivotSplit d j hj
      let G : M → TorusVector n := dualCoords ∘ pullbackCovector (pivotPrefix d j) ∘ μ
      IsPreconnected (partialLevel f e b) →
      (∀ p : M, G p = b →
        Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,TorusVector n) G p : E →L[ℝ] TorusVector n)) →
      ∀ t : ℝ, IsPreconnected (lastHeight f e b ⁻¹' {t}) := by
  letI := periodOneTorusChartedSpace (n+1)
  letI := periodOneTorus_lieGroup (n+1)
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ b f e G hconn hreg t
  let A := pivotFull d j
  let ψ₁ := pullbackAction A ψ
  let μ₁ := pullbackCovector A ∘ μ
  let Y (i : Fin n) : TorusVector (n+1) := Pi.single i.castSucc 1
  let X : TorusVector (n+1) := Pi.single (Fin.last n) 1
  let S : Set M := {q | ∀ i, μ₁ q (Y i) = b i}
  let P : Set M := partialLevel f e b
  let H : S → ℝ := fun p ↦ μ₁ p.val X
  have hprefix (q : M) : (fun i ↦ μ₁ q (Y i)) = G q := by
    funext i
    change dualCoords (pullbackCovector A (μ q)) i.castSucc =
      dualCoords (pullbackCovector (pivotPrefix d j) (μ q)) i
    rw [pivotFull_dualCoords_prefix, pivotPrefix_dualCoords]
  have hG (q : M) : G q = (e (f q)).1 := by
    change dualCoords (pullbackCovector (pivotPrefix d j) (μ q)) = (pivotSplit d j hj (f q)).1
    rw [pivotPrefix_dualCoords, pivotSplit_apply]
    rfl
  have hS : S = P := by
    ext q
    change (∀ i, μ₁ q (Y i) = b i) ↔ (e (f q)).1 = b
    rw [← hG, ← hprefix]
    exact ⟨funext,congrFun⟩
  have hc : IsCompact S := by
    rw [hS]
    exact (isClosed_singleton.preimage (e.continuous.comp
      ((Ch27MomentDualCoordinate.dualCoordinateEquiv (n+1)).continuous.comp hm.smooth.continuous)).fst).isCompact
  have hdiff : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,TorusVector n) ∞ G :=
    (Ch27MomentDualCoordinate.dualCoordinateEquiv n).toContinuousLinearMap.contDiff.contMDiff.comp
      (pullbackAction_isMomentMap (pivotPrefix d j) ψ w μ hm).smooth
  have hloc (q : M) (hq : q ∈ S) :
      ∃ L : E →L[ℝ] TorusVector n,
        HasFDerivAt (fun y i ↦ componentInChart μ₁ (Y i) q y) L (chartAt E q q) ∧ Surjective L := by
    have hb : G q = b := (hprefix q).symm.trans (funext hq)
    let L : E →L[ℝ] TorusVector n := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,TorusVector n) G q
    have h : HasFDerivAt (G ∘ (chartAt E q).symm) L (chartAt E q q) :=
      hasFDerivAt_in_chart_of_mdifferentiable (hdiff.mdifferentiableAt (x := q) (by simp))
    have he : (fun y i ↦ componentInChart μ₁ (Y i) q y) = G ∘ (chartAt E q).symm :=
      funext (fun y ↦ hprefix ((chartAt E q).symm y))
    exact ⟨L,he.symm ▸ h,hreg q hb⟩
  have hC : IsPreconnected S := by rw [hS]; exact hconn
  have hF (c : ℝ) : IsPreconnected (H ⁻¹' {c}) := by
    by_cases hx : c ∈ range H
    · exact (actual_regular_prefix_connected_last_fiber (n+1) ψ₁ w μ₁
        (pullbackAction_isMomentMap A ψ w μ hm) (pullbackAction_isSymplectic A ψ w hψ)
        X Y b hc hC hloc c hx).isPreconnected
    · have he : H ⁻¹' ({c} : Set ℝ) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun p hp ↦ hx ⟨p,hp⟩)
      rw [he]
      exact isPreconnected_empty
  let incl (p : S) : P := ⟨p.val,hS ▸ p.property⟩
  have hi : Continuous incl := continuous_subtype_val.subtype_mk _
  have hheight (p : S) : H p = lastHeight f e b (incl p) := by
    change dualCoords (pullbackCovector A (μ p.val)) (Fin.last n) =
      (pivotSplit d j hj (f p.val)).2
    rw [pivotFull_dualCoords_last, pivotSplit_apply]
    rfl
  have him : incl '' (H ⁻¹' ({t} : Set ℝ)) = lastHeight f e b ⁻¹' {t} := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact (hheight q).symm.trans hq
    · intro hp
      let q : S := ⟨p.val,hS.symm ▸ p.property⟩
      exact ⟨q,(hheight q).trans hp,Subtype.ext rfl⟩
  rw [← him]
  exact (hF t).image _ hi.continuousOn

end CannasHarness.Smooth.Ch27PivotRegularSlice
