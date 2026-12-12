import CannasHarness.Chapter23SliceQuotientRadiusAudit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch23SliceQuotient
open Ch23FreeBallSlice
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A positive-radius actual ball slice gives the ORIGINAL quotient of its
actual invariant image, with its EXISTING quotient topology, one genuine
full-domain open chart to the literal ball and the original projection's
literal coordinate formula. No quotient atlas or smoothness is supplied. -/
theorem positive_slice_actual_quotient_chart (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) (hε : 0 < ε) :
    let U := s.chart.target
    ∃ hinv : ∀ g x, x ∈ U → ψ.action g x ∈ U,
      letI : MulAction G U := invariantSetAction ψ U hinv
      let r := MulAction.orbitRel G U
      ∃ c : OpenPartialHomeomorph (Quotient r) (EuclideanSpace ℝ (Fin k)),
        c.source = univ ∧ c.target = Metric.ball 0 ε ∧
        ∀ x : U, c (Quotient.mk r x) = (s.chart.symm x.val).2 := by
  classical
  let F := EuclideanSpace ℝ (Fin k)
  let U := s.chart.target
  let hinv := ballSlice_target_invariant ψ p s
  refine ⟨hinv, ?_⟩
  letI : MulAction G U := invariantSetAction ψ U hinv
  let r := MulAction.orbitRel G U
  let Q := Quotient r
  let coord : U → F := fun x => (s.chart.symm x.val).2
  have hcoord_ball (x : U) : coord x ∈ Metric.ball 0 ε :=
    (s.source_eq ▸ s.chart.map_target x.property).2
  have hcoord_action (g : G) (x : U) : coord (g • x) = coord x := by
    let z := s.chart.symm x.val
    have hz : z ∈ s.chart.source := s.chart.map_target x.property
    have hu : z.2 ∈ Metric.ball (0 : F) ε := (s.source_eq ▸ hz).2
    have hnew : (g*z.1,z.2) ∈ s.chart.source := s.source_eq.symm ▸ ⟨mem_univ _,hu⟩
    have heq : s.chart (g*z.1,z.2) = ψ.action g x.val :=
      (ballSlice_mul ψ p s g z.1 z.2 hu).trans (congrArg (ψ.action g) (s.chart.right_inv x.property))
    change (s.chart.symm (ψ.action g x.val)).2 = (s.chart.symm x.val).2
    rw [← heq]
    have hcoords := congrArg Prod.snd (s.chart.left_inv hnew)
    exact hcoords
  have hrel (x y : U) (h : r x y) : coord x = coord y := by
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    rw [← hg]
    exact hcoord_action g y
  let f : Q → F := Quotient.lift coord hrel
  have hf_ball (q : Q) : f q ∈ Metric.ball 0 ε := by
    exact Quotient.inductionOn q hcoord_ball
  have hcont_coord : Continuous coord :=
    (s.chart.continuousOn_symm.comp_continuous continuous_subtype_val (fun x => x.property)).snd
  have hcont_f : Continuous f := hcont_coord.quotient_lift hrel
  have hzero : (0 : F) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  have hp : p ∈ U := s.centered ▸ s.chart.map_source (s.source_eq.symm ▸ ⟨mem_univ _,hzero⟩)
  let center : U := ⟨p,hp⟩
  let point : F → M := fun u => s.chart (1,u)
  have hpoint_mem (u : F) (hu : u ∈ Metric.ball 0 ε) : point u ∈ U :=
    s.chart.map_source (s.source_eq.symm ▸ ⟨mem_univ _,hu⟩)
  let a : F → U := fun u => if hu : u ∈ Metric.ball 0 ε then ⟨point u,hpoint_mem u hu⟩ else center
  have ha (u : F) (hu : u ∈ Metric.ball 0 ε) : a u = ⟨point u,hpoint_mem u hu⟩ := by
    exact dif_pos hu
  let g : F → Q := fun u => Quotient.mk r (a u)
  have hfg (u : F) (hu : u ∈ Metric.ball 0 ε) : f (g u) = u := by
    change coord (a u) = u
    rw [ha u hu]
    exact congrArg Prod.snd (s.chart.left_inv (s.source_eq.symm ▸ ⟨mem_univ _,hu⟩))
  have hgf (q : Q) : g (f q) = q := by
    refine Quotient.inductionOn q ?_
    intro x
    have hu := hcoord_ball x
    change Quotient.mk r (a (coord x)) = Quotient.mk r x
    rw [ha _ hu]
    apply Quotient.sound
    apply MulAction.orbitRel_apply.mpr
    apply MulAction.mem_orbit_iff.mpr
    let z := s.chart.symm x.val
    refine ⟨z.1⁻¹, Subtype.ext ?_⟩
    change ψ.action z.1⁻¹ x.val = s.chart (1,z.2)
    have heq : ψ.action z.1 (s.chart (1,z.2)) = x.val :=
      (s.action_formula z.1 z.2 hu).symm.trans (s.chart.right_inv x.property)
    rw [← heq, ← ψ.mul, inv_mul_cancel, ψ.one]
  have hcont_point : ContinuousOn point (Metric.ball 0 ε) :=
    s.chart.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hu => s.source_eq.symm ▸ ⟨mem_univ _,hu⟩)
  have hcont_a_restrict : Continuous (fun u : Metric.ball (0 : F) ε => a u.val) := by
    have hh : Continuous (fun u : Metric.ball (0 : F) ε =>
        (⟨point u.val,hpoint_mem u.val u.property⟩ : U)) :=
      hcont_point.restrict.subtype_mk (fun u => hpoint_mem u.val u.property)
    exact hh.congr (fun u => (ha u.val u.property).symm)
  have hcont_g : ContinuousOn g (Metric.ball 0 ε) :=
    continuousOn_iff_continuous_restrict.mpr (continuous_quotient_mk'.comp hcont_a_restrict)
  let c : OpenPartialHomeomorph Q F := {
    toFun := f
    invFun := g
    source := univ
    target := Metric.ball 0 ε
    map_source' := fun q _ => hf_ball q
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun q _ => hgf q
    right_inv' := hfg
    open_source := isOpen_univ
    open_target := Metric.isOpen_ball
    continuousOn_toFun := hcont_f.continuousOn
    continuousOn_invFun := hcont_g }
  exact ⟨c,rfl,rfl,fun _ => rfl⟩

#print axioms positive_slice_actual_quotient_chart
end CannasHarness.Smooth.Ch23SliceQuotient
