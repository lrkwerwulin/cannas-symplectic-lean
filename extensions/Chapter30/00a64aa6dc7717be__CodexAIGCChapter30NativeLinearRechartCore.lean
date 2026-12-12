import CannasHarness.CodexAIGCChapter30NativeAmbientCollarSymplecticForm

/-! The precise old V421 linear recoding of a native manifold atlas as
an identity diffeomorphism, without any ambient Hodge or model-measure
assumptions. This does not alter the point set or its topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch30CouplingNearZero

section ChangeModel
variable {P Q M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [TopologicalSpace M] [ChartedSpace P M]
local notation "IP" => 𝓘(ℝ,P)
local notation "IQ" => 𝓘(ℝ,Q)

/-- Postcompose the actual native charts with a fixed real continuous linear
equivalence. The manifold itself and its topology do not change. -/
@[implicit_reducible]
def linearRechart (L : P ≃L[ℝ] Q) : ChartedSpace Q M where
  atlas := (fun e => e.trans L.toHomeomorph.toOpenPartialHomeomorph) '' atlas P M
  chartAt x := (chartAt P x).trans L.toHomeomorph.toOpenPartialHomeomorph
  mem_chart_source x := ⟨mem_chart_source P x, mem_univ _⟩
  chart_mem_atlas x := ⟨chartAt P x,chart_mem_atlas P x,rfl⟩

theorem linearRechart_isManifold [IsManifold IP ∞ M] (L : P ≃L[ℝ] Q) :
    letI := linearRechart (M := M) L
    IsManifold IQ ∞ M := by
  letI := linearRechart (M := M) L
  refine isManifold_of_contDiffOn IQ ∞ M ?_
  intro e e' he he'
  obtain ⟨a,ha,rfl⟩ := (show e ∈ (fun e => e.trans L.toHomeomorph.toOpenPartialHomeomorph) '' atlas P M from he)
  obtain ⟨a',ha',rfl⟩ := (show e' ∈ (fun e => e.trans L.toHomeomorph.toOpenPartialHomeomorph) '' atlas P M from he')
  let l := L.toHomeomorph.toOpenPartialHomeomorph
  let c := a.symm.trans a'
  let d := l.symm.trans (c.trans l)
  have hd : ((a.trans l).symm.trans (a'.trans l)) = d := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    unfold d c
    simp only [OpenPartialHomeomorph.trans_assoc]
  have hc : ContDiffOn ℝ ∞ c c.source := by
    have h := (mem_groupoid_of_pregroupoid.mp ((contDiffGroupoid ∞ IP).compatible ha ha')).1
    simpa [c,contDiffPregroupoid] using h
  have hmap : MapsTo L.symm d.source c.source := by
    intro x hx
    exact (show x ∈ l.symm.source ∩ l.symm ⁻¹' (c.trans l).source from hx).2.1
  have hsm : ContDiffOn ℝ ∞ d d.source := by
    exact L.contDiff.comp_contDiffOn (hc.comp L.symm.contDiff.contDiffOn hmap)
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,
    preimage_id,range_id,inter_univ]
  change ContDiffOn ℝ ∞ ((a.trans l).symm.trans (a'.trans l))
    ((a.trans l).symm.trans (a'.trans l)).source
  rw [hd]
  exact hsm

/-- The identity on points, changed only from the recharted atlas to the
original atlas, is genuinely smooth, with literal inverse model derivative. -/
theorem linearRechart_id_derivative (L : P ≃L[ℝ] Q) (x : M) :
    letI := linearRechart (M := M) L
    ContMDiffAt IQ IP ∞ (id : M → M) x ∧
    (mfderiv IQ IP (id : M → M) x : Q →L[ℝ] P) = L.symm.toContinuousLinearMap := by
  letI := linearRechart (M := M) L
  let c := chartAt P x
  let d := chartAt Q x
  let l := L.toHomeomorph.toOpenPartialHomeomorph
  have hE : d = c.trans l := rfl
  have hcx : c x ∈ c.target := c.map_source (mem_chart_source P x)
  have hV : d x ∈ d.target := d.map_source (mem_chart_source Q x)
  have hlocal : (c ∘ d.symm) =ᶠ[𝓝 (d x)] L.symm := by
    filter_upwards [d.open_target.mem_nhds hV] with y hy
    rw [hE] at hy
    have ht : L.symm y ∈ c.target := hy.2
    change c (d.symm y) = L.symm y
    rw [hE]
    exact c.right_inv ht
  have hW : writtenInExtChartAt IQ IP x (id : M → M) =ᶠ[𝓝 (d x)] L.symm :=
    hlocal
  have hmd : ContMDiffAt IQ IP ∞ (id : M → M) x := by
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id,?_⟩
    change ContDiffWithinAt ℝ ∞ (c ∘ d.symm) (range (IQ : Q → Q)) (d x)
    exact (L.symm.contDiff.contDiffAt.congr_of_eventuallyEq hlocal).contDiffWithinAt
  refine ⟨hmd,?_⟩
  have hdiff := hmd.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hR : Set.range (IQ : Q → Q) = Set.univ := by simp
  have hC : extChartAt IQ x x = d x := rfl
  simp only [mfderiv,hdiff,if_pos,hR,fderivWithin_univ,hC]
  change fderiv ℝ (writtenInExtChartAt IQ IP x (id : M → M)) (d x) = _
  rw [hW.fderiv_eq]
  exact L.symm.toContinuousLinearMap.fderiv

/-- The reverse identity between the native and the postcomposed charted
spaces is genuinely smooth as well. -/
theorem linearRechart_id_forward (L : P ≃L[ℝ] Q) :
    letI := linearRechart (M := M) L
    ContMDiff IP IQ ∞ (id : M → M) := by
  letI := linearRechart (M := M) L
  intro x
  let c := chartAt P x
  let d := chartAt Q x
  let l := L.toHomeomorph.toOpenPartialHomeomorph
  have hE : d = c.trans l := rfl
  have hx : x ∈ c.source := mem_chart_source P x
  have hcx : c x ∈ c.target := c.map_source hx
  have hlocal : (d ∘ c.symm) =ᶠ[𝓝 (c x)] L := by
    filter_upwards [c.open_target.mem_nhds hcx] with q hq
    change d (c.symm q) = L q
    rw [hE]
    change L (c (c.symm q)) = L q
    rw [c.right_inv hq]
  rw [contMDiffAt_iff]
  refine ⟨continuousAt_id,?_⟩
  change ContDiffWithinAt ℝ ∞ (d ∘ c.symm) (range (IP : P → P)) (c x)
  exact (L.contDiff.contDiffAt.congr_of_eventuallyEq hlocal).contDiffWithinAt

/-- The actual equivalence of the recharted and original smooth atlases
on the same point set, with no new topology installed. -/
def nativeLinearRechart_diffeomorph (L : P ≃L[ℝ] Q) :
    letI := linearRechart (M := M) L
    M ≃ₘ⟮IQ,IP⟯ M := by
  letI := linearRechart (M := M) L
  exact ⟨Equiv.refl M,fun x => (linearRechart_id_derivative L x).1, linearRechart_id_forward L⟩

end ChangeModel
#print axioms linearRechart_isManifold
#print axioms linearRechart_id_derivative
#print axioms linearRechart_id_forward
#print axioms nativeLinearRechart_diffeomorph
end CannasHarness.Smooth.Ch30CouplingNearZero
