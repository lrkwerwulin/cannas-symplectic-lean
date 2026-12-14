import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.DiscreteSubset
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Cannas §23.2, PDF p.151 b010: the actual additive-circle interval
windows, genuine integer-translation overlaps and resulting smooth atlas.
The topology remains the existing real-quotient topology. The smooth
ambient orbit embedding and Lie group operations are not asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

/-- A literal Mathlib open window of the real quotient. -/
def actualCircleWindow (p : ℝ) (hp : 0 < p) (a : ℝ) :
    OpenPartialHomeomorph ℝ (AddCircle p) := by
  letI : Fact (0 < p) := ⟨hp⟩
  exact AddCircle.openPartialHomeomorphCoe p a

@[simp]
theorem actualCircleWindow_apply (p : ℝ) (hp : 0 < p) (a t : ℝ) :
    actualCircleWindow p hp a t = (t : AddCircle p) :=
  rfl

@[simp]
theorem actualCircleWindow_source (p : ℝ) (hp : 0 < p) (a : ℝ) :
    (actualCircleWindow p hp a).source = Ioo a (a + p) :=
  rfl

/-- The actual coordinate change from window `a` to window `b`. -/
def actualCircleWindowTransition (p : ℝ) (hp : 0 < p) (a b : ℝ) :
    OpenPartialHomeomorph ℝ ℝ :=
  (actualCircleWindow p hp a).trans (actualCircleWindow p hp b).symm

theorem actualCircleWindowTransition_displacement_mem (p : ℝ) (hp : 0 < p) (a b : ℝ)
    {t : ℝ} (ht : t ∈ (actualCircleWindowTransition p hp a b).source) :
    actualCircleWindowTransition p hp a b t - t ∈ AddSubgroup.zmultiples p := by
  let A := actualCircleWindow p hp a
  let B := actualCircleWindow p hp b
  have ht' : t ∈ (A.trans B.symm).source := ht
  rw [OpenPartialHomeomorph.trans_source] at ht'
  have hBt : A t ∈ B.target := ht'.2
  have heq : (actualCircleWindowTransition p hp a b t : AddCircle p) = (t : AddCircle p) :=
    B.right_inv hBt
  exact QuotientAddGroup.eq_iff_sub_mem.mp heq

/-- In a genuine neighborhood of every point in the true source the
transition is translation by one fixed integer multiple of the period. -/
theorem actualCircleWindowTransition_eventually_translation (p : ℝ) (hp : 0 < p) (a b : ℝ)
    {t : ℝ} (ht : t ∈ (actualCircleWindowTransition p hp a b).source) :
    ∃ j : ℤ, (actualCircleWindowTransition p hp a b : ℝ → ℝ) =ᶠ[𝓝 t]
      (fun u : ℝ => u + j • p) := by
  let T := actualCircleWindowTransition p hp a b
  let δ : ℝ → ℝ := fun u => T u - u
  let Z : Set ℝ := AddSubgroup.zmultiples p
  have hmaps : MapsTo δ T.source Z :=
    fun _ h => actualCircleWindowTransition_displacement_mem p hp a b h
  have hcont : ContinuousWithinAt δ T.source t :=
    (T.continuousOn t ht).sub continuous_id.continuousWithinAt
  have hdisc : IsDiscrete Z := ⟨inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples p))⟩
  have h := hcont.tendsto_nhdsWithin hmaps
  rw [hdisc.nhdsWithin _ (hmaps ht), T.open_source.nhdsWithin_eq ht] at h
  have hδ := Filter.tendsto_pure.mp h
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp (hmaps ht)
  refine ⟨j, hδ.mono ?_⟩
  intro u hu
  change T u - u = δ t at hu
  change T u = u + j • p
  rw [← hj] at hu
  linarith

theorem actualCircleWindowTransition_contDiffOn (p : ℝ) (hp : 0 < p) (a b : ℝ) :
    ContDiffOn ℝ ∞ (actualCircleWindowTransition p hp a b)
      (actualCircleWindowTransition p hp a b).source := by
  intro t ht
  obtain ⟨j, hj⟩ := actualCircleWindowTransition_eventually_translation p hp a b ht
  have hc : ContDiff ℝ ∞ (fun u : ℝ => u + j • p) :=
    contDiff_id.add contDiff_const
  exact (hc.contDiffAt.congr_of_eventuallyEq hj).contDiffWithinAt

theorem actualCircleWindowTransition_fderiv (p : ℝ) (hp : 0 < p) (a b : ℝ)
    {t : ℝ} (ht : t ∈ (actualCircleWindowTransition p hp a b).source) :
    fderiv ℝ (actualCircleWindowTransition p hp a b) t = ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨j, hj⟩ := actualCircleWindowTransition_eventually_translation p hp a b ht
  rw [hj.fderiv_eq]
  exact ((hasFDerivAt_id (𝕜 := ℝ) t).add_const (j • p)).fderiv

/-- All genuine inverse interval windows, with preferred window centered at a
representative. No new topology is put on the circle. -/
@[reducible]
def actualAddCircleChartedSpace (p : ℝ) (hp : 0 < p) : ChartedSpace ℝ (AddCircle p) where
  atlas := Set.range fun a : ℝ => (actualCircleWindow p hp a).symm
  chartAt q := (actualCircleWindow p hp (Quotient.out q - p / 2)).symm
  mem_chart_source q := by
    let t : ℝ := Quotient.out q
    let e := actualCircleWindow p hp (t - p / 2)
    have ht : t ∈ e.source := by
      change t ∈ Ioo (t - p / 2) (t - p / 2 + p)
      exact ⟨by linarith, by linarith⟩
    have hq : (t : AddCircle p) = q := QuotientAddGroup.out_eq' q
    change q ∈ e.target
    simpa only [e, actualCircleWindow_apply, hq] using e.map_source ht
  chart_mem_atlas q := ⟨Quotient.out q - p / 2, rfl⟩

theorem actualAddCircleWindow_mem_atlas (p : ℝ) (hp : 0 < p) (a : ℝ) :
    letI := actualAddCircleChartedSpace p hp
    (actualCircleWindow p hp a).symm ∈ atlas ℝ (AddCircle p) :=
  ⟨a, rfl⟩

/-- The actual interval atlas is compatible with the smooth groupoid of
the real model; in particular it gives a genuine smooth structure. -/
theorem actualAddCircle_isManifold (p : ℝ) (hp : 0 < p) :
    letI := actualAddCircleChartedSpace p hp
    IsManifold 𝓘(ℝ,ℝ) ∞ (AddCircle p) := by
  letI := actualAddCircleChartedSpace p hp
  apply isManifold_of_contDiffOn
  intro e f he hf
  change e ∈ Set.range (fun a => (actualCircleWindow p hp a).symm) at he
  change f ∈ Set.range (fun b => (actualCircleWindow p hp b).symm) at hf
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := hf
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
    Set.preimage_id_eq, id_eq, Set.inter_univ, Function.id_comp, Function.comp_id,
    OpenPartialHomeomorph.symm_symm, actualCircleWindowTransition] using actualCircleWindowTransition_contDiffOn p hp a b

#print axioms actualCircleWindowTransition_eventually_translation
#print axioms actualCircleWindowTransition_contDiffOn
#print axioms actualCircleWindowTransition_fderiv
#print axioms actualAddCircleWindow_mem_atlas
#print axioms actualAddCircle_isManifold
end CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
