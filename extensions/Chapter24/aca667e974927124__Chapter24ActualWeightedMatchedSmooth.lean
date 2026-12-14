import CannasHarness.Chapter24ActualWeightedMatchedPivot
import CannasHarness.Chapter24ActualWeightedPivotSlitSmooth

/-! Cannas da Silva §24.5. A single actual matched pair of invariant
open neighborhoods carries both fixed C∞ representative branches. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

noncomputable section
open Set Function Topology
open scoped ContDiff

namespace CannasHarness.Chapter24ActualWeightedMatchedSmooth

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedResidualBall
  Chapter24ActualWeightedCrossPivotStabilizer Chapter24ActualWeightedPivotInverse
  Chapter24ActualWeightedMatchedPivot Chapter24ActualWeightedPivotSlitSmooth

variable {n : ℕ}

/-- Stabilizing the center fixes its nonzero pivot coordinate at every
representative; hence the literal slit cut is stabilizer invariant. -/
private theorem actualWeightedPivotSlit_stabilizer (w : Fin n → ℕ) (i j : Fin n)
    (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0) (a : ℂ)
    (g : actualWeightedAffineStabilizer w i v) :
    MapsTo (residualScale w i g.val) (actualWeightedPivotSlit i j a)
      (actualWeightedPivotSlit i j a) := by
  let g' := actualWeightedAffineStabilizer_fullEquiv w i v g
  have hFix := (actualWeightedFullCenterStabilizer_mem w (sliceVector i v) g'.val).1 g'.property j
  have hg' : g'.val = g.val.val := actualWeightedAffineStabilizer_fullEquiv_val w i v g
  rw [hg'] at hFix
  have hPow : ((g.val.val : ℂˣ) : ℂ)^w j = 1 := by
    apply mul_right_cancel₀ hv
    simpa only [one_mul] using hFix
  intro x hx
  change (sliceVector i (residualScale w i g.val x)).val j / a ∈ Complex.slitPlane
  rw [actualWeightedResidualSlice_fullVector w i g.val x j,hPow,one_mul]
  exact hx

/-- Refine the *given* already matched open sets in the same balls.
The source is cut by its forward slit and by the preimage of the
reverse slit under the same actual transition. The target is its
genuine open image. Neither fixed representative branch is replaced. -/
theorem actualWeightedMatchedPivot_smooth_refinement (w : Fin n → ℕ) (i j : Fin n)
    (hi : 0 < w i) (hj : 0 < w j)
    (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0)
    (r s : ℝ) (m : ActualWeightedMatchedPivot w i j hj v hv r s) :
    ∃ m' : ActualWeightedMatchedPivot w i j hj v hv r s,
      m'.map.source =
        (m.map.source ∩ m.map ⁻¹' actualWeightedPivotSlit j i
          (actualWeightedPivotReverseCenter w i j v)) ∩
          actualWeightedPivotSlit i j ((sliceVector i v).val j) ∧
      m'.map.target ⊆ m.map.target ∧
      ContDiffOn ℂ ∞ (m'.map : Transverse i → Transverse j) m'.map.source ∧
      ContDiffOn ℂ ∞ (m'.map.symm : Transverse j → Transverse i) m'.map.target := by
  let e := m.map
  let F := actualWeightedPivotForward w i j v
  let u := F v
  let a := (sliceVector i v).val j
  let b := actualWeightedPivotReverseCenter w i j v
  let S := actualWeightedPivotSlit i j a
  let T := actualWeightedPivotSlit j i b
  let U := (e.source ∩ e ⁻¹' T) ∩ S
  have hb : (sliceVector j u).val i ≠ 0 := actualWeightedPivotReverseCenter_ne_zero w i j hj v hv
  have hU : IsOpen U := (e.isOpen_inter_preimage (actualWeightedPivotSlit_open j i b)).inter
    (actualWeightedPivotSlit_open i j a)
  have hev : e v = u := congrFun m.forward_eq v
  have hvU : v ∈ U := by
    refine ⟨⟨m.source_center,?_⟩,?_⟩
    · change (sliceVector j (e v)).val i ∈ actualWeightedRootSlit b
      rw [hev]
      exact actualWeightedRootSlit_center hb
    · exact actualWeightedRootSlit_center hv
  let e' := e.restrOpen U hU
  have hs : e'.source = U := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr (fun x hx => (hx : x ∈ U).1.1)
  have hSrc₀ : e'.source ⊆ e.source := fun x hx => (hs ▸ hx : x ∈ U).1.1
  have hSrcS : e'.source ⊆ S := fun x hx => (hs ▸ hx : x ∈ U).2
  have hTgt : e'.target ⊆ e.target ∩ T := by
    intro y hy
    have hY : y ∈ e' '' e'.source := by rwa [e'.image_source_eq_target]
    obtain ⟨x,hx,rfl⟩ := hY
    exact ⟨e.map_source (hSrc₀ hx),(hs ▸ hx : x ∈ U).1.2⟩
  have hSrcI : ∀ g : actualWeightedAffineStabilizer w i v,
      MapsTo (residualScale w i g.val) e'.source e'.source := by
    rw [hs]
    intro g x hx
    refine ⟨⟨m.invariant_source g hx.1.1,?_⟩,
      actualWeightedPivotSlit_stabilizer w i j v hv a g hx.2⟩
    change e (residualScale w i g.val x) ∈ T
    rw [m.equivariant_forward g x]
    exact actualWeightedPivotSlit_stabilizer w j i u hb b
      (actualWeightedCrossPivotStabilizerEquiv w i j hj v hv g) hx.1.2
  have hTgtI : ∀ h : actualWeightedAffineStabilizer w j u,
      MapsTo (residualScale w j h.val) e'.target e'.target := by
    intro h y hy
    let E := actualWeightedCrossPivotStabilizerEquiv w i j hj v hv
    let x := e'.symm y
    have hx : x ∈ e'.source := e'.map_target hy
    have hCov : e' (residualScale w i (E.symm h).val x) = residualScale w j h.val y := by
      change e (residualScale w i (E.symm h).val x) = residualScale w j h.val y
      rw [m.equivariant_forward (E.symm h) x,E.apply_symm_apply h]
      exact congrArg (residualScale w j h.val) (e'.right_inv hy)
    rw [← hCov]
    exact e'.map_source (hSrcI (E.symm h) hx)
  have hF : ContDiffOn ℂ ∞ F e'.source :=
    (actualWeightedPivotForward_contDiffOn_slit w i j hj v hv).mono hSrcS
  have hG : ContDiffOn ℂ ∞ (actualWeightedPivotReverse w i j v) e'.target :=
    (actualWeightedPivotReverse_contDiffOn_slit w i j hi hj v hv).mono (fun _ hx => (hTgt hx).2)
  let m' : ActualWeightedMatchedPivot w i j hj v hv r s :=
    { map := e'
      source_center := hs.symm ▸ hvU
      target_center := by
        have hp := e'.map_source (hs.symm ▸ hvU)
        change e v ∈ e'.target at hp
        rwa [hev] at hp
      forward_eq := m.forward_eq
      reverse_eq := m.reverse_eq
      source_ball := hSrc₀.trans m.source_ball
      target_ball := (fun _ hy => m.target_ball (hTgt hy).1)
      source_overlap := hSrc₀.trans m.source_overlap
      target_overlap := (fun _ hy => m.target_overlap (hTgt hy).1)
      invariant_source := hSrcI
      invariant_target := hTgtI
      equivariant_forward := m.equivariant_forward
      equivariant_reverse := fun h y hy => m.equivariant_reverse h y (hTgt hy).1
      forward_c1 := hF.of_le (by simp)
      reverse_c1 := hG.of_le (by simp) }
  refine ⟨m',hs,fun _ hy => (hTgt hy).1,?_,?_⟩
  · rw [m'.forward_eq]
    exact hF
  · rw [m'.reverse_eq]
    exact hG

#print axioms actualWeightedMatchedPivot_smooth_refinement

end CannasHarness.Chapter24ActualWeightedMatchedSmooth
