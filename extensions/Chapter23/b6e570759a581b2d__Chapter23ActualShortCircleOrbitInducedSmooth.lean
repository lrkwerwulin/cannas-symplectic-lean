import CannasHarness.Chapter23ActualShortCircleOrbitInducedCover

/-! Cannas §23.2 p.151 b010: smooth transitions of the horizontal atlas on
the genuine finite-stabilizer orbit, using only the known actual real
window changes of the original shortened circle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Chapter23CircleOrbitPeriod

open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable (P : ℝ) [AddAction (AddCircle P) M] [ContinuousVAdd (AddCircle P) M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IM" => 𝓘(ℝ,E)
variable (hP : 0 < P)
variable (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
variable (x : M) [Finite (pointStabilizer P x)]

/-- The transition between two chosen actual orbit-horizontal charts is
smooth on its full true source. It factors through the old actual circle
window transition, with no assumed smooth horizontal change of charts. -/
theorem actualShortOrbitInduced_overlap (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (t u : ℝ) :
    let A := (actualShortOrbitInducedWindow (E:=E) P hP hA x t).chart
    let B := (actualShortOrbitInducedWindow (E:=E) P hP hA x u).chart
    let D := (A.symm.trans B).source
    let H := actualShortOrbitHomeo P hP x
    let W := shortCircleOrbitTimeChart P hP x t
    let Z := shortCircleOrbitTimeChart P hP x u
    let J := W.trans Z.symm
    let F := W.symm ∘ H.symm ∘ A.symm
    let G := B ∘ H ∘ Z
    D = A.target ∩ A.symm ⁻¹' B.source ∧
    MapsTo F D J.source ∧
    MapsTo (J ∘ F) D (actualShortOrbitInducedWindow (E:=E) P hP hA x u).timeWindow ∧
    EqOn (A.symm.trans B) (G ∘ J ∘ F) D ∧
    ContDiffOn ℝ ∞ (A.symm.trans B) D := by
  let a := actualShortOrbitInducedWindow (E:=E) P hP hA x t
  let b := actualShortOrbitInducedWindow (E:=E) P hP hA x u
  let A := a.chart
  let B := b.chart
  let H := actualShortOrbitHomeo P hP x
  let W := shortCircleOrbitTimeChart P hP x t
  let Z := shortCircleOrbitTimeChart P hP x u
  let J := W.trans Z.symm
  let F : ℝ → ℝ := W.symm ∘ H.symm ∘ A.symm
  let G : ℝ → ℝ := B ∘ H ∘ Z
  let D := (A.symm.trans B).source
  have hD (z : ℝ) (hz : z ∈ D) : z ∈ A.target ∧ A.symm z ∈ B.source := by
    change z ∈ (A.symm.trans B).source at hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    exact hz
  have ha (z : ℝ) (hz : z ∈ D) : H.symm (A.symm z) ∈ W.target :=
    a.backwards_in (hD z hz).1
  have hb (z : ℝ) (hz : z ∈ D) : H.symm (A.symm z) ∈ Z.target := by
    have hzB := (hD z hz).2
    have h := b.backwards_in (B.map_source hzB)
    change H.symm (B.symm (B (A.symm z))) ∈ Z.target at h
    rwa [B.left_inv hzB] at h
  have hF (z : ℝ) (hz : z ∈ D) : W (F z) = H.symm (A.symm z) :=
    W.right_inv (ha z hz)
  have hFJ : MapsTo F D J.source := by
    intro z hz
    change F z ∈ (W.trans Z.symm).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨W.map_target (ha z hz),?_⟩
    change W (F z) ∈ Z.target
    rw [hF z hz]
    exact hb z hz
  have hZ (z : ℝ) (hz : z ∈ D) : Z (J (F z)) = H.symm (A.symm z) := by
    change Z (Z.symm (W (F z))) = _
    rw [hF z hz,Z.right_inv (hb z hz)]
  have hJB : MapsTo (J ∘ F) D b.timeWindow := by
    intro z hz
    rw [b.time_eq]
    change J (F z) ∈ Z.source ∩ (H ∘ Z) ⁻¹' B.source
    have hmem : J (F z) ∈ Z.source := by
      change Z.symm (W (F z)) ∈ Z.source
      rw [hF z hz]
      exact Z.map_target (hb z hz)
    refine ⟨hmem,?_⟩
    change H (Z (J (F z))) ∈ B.source
    rw [hZ z hz,H.apply_symm_apply]
    exact (hD z hz).2
  let τ := shortenedOrbitPeriod P x
  have hpτ : 0 < τ := div_pos hP (Nat.cast_pos.mpr Nat.card_pos)
  have hJ : ContDiffOn ℝ ∞ J J.source :=
    actualCircleWindowTransition_contDiffOn τ hpτ (t - τ / 2) (u - τ / 2)
  have hFs : ContDiffOn ℝ ∞ F D := a.backwards_smooth.mono (fun z hz => (hD z hz).1)
  have hGs : ContDiffOn ℝ ∞ G b.timeWindow := b.forwards_smooth
  have hEq : EqOn (A.symm.trans B) (G ∘ J ∘ F) D := by
    intro z hz
    change B (A.symm z) = B (H (Z (J (F z))))
    rw [hZ z hz,H.apply_symm_apply]
  exact ⟨OpenPartialHomeomorph.trans_source _ _,hFJ,hJB,hEq,
    (hGs.comp (hJ.comp hFs hFJ) hJB).congr hEq⟩

/-- The atlas made of actual ambient-horizontal orbit-subtype charts
therefore gives a genuine stock smooth manifold on that subtype. -/
theorem actualShortOrbitInduced_isManifold (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] :
    letI := actualShortOrbitInducedChartedSpace (E:=E) P hP hA x
    IsManifold IR ∞ (actualPointOrbit P x) := by
  letI := actualShortOrbitInducedChartedSpace (E:=E) P hP hA x
  apply isManifold_of_contDiffOn
  intro e f he hf
  change e ∈ Set.range (fun t => (actualShortOrbitInducedWindow (E:=E) P hP hA x t).chart) at he
  change f ∈ Set.range (fun u => (actualShortOrbitInducedWindow (E:=E) P hP hA x u).chart) at hf
  obtain ⟨t,rfl⟩ := he
  obtain ⟨u,rfl⟩ := hf
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Set.range_id,
    Set.preimage_id_eq,id_eq,Set.inter_univ,Function.id_comp,Function.comp_id] using
    (actualShortOrbitInduced_overlap (E:=E) P hP hA x t u).2.2.2.2

#print axioms actualShortOrbitInduced_overlap
#print axioms actualShortOrbitInduced_isManifold

end CannasHarness.Smooth.Chapter23CircleOrbitPeriod
