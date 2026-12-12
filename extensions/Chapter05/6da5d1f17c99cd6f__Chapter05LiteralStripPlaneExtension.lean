import CannasHarness.Chapter05ActualOpenAnnulusDynamics

/-! A genuine extension of an edge-preserving homeomorphism of the
closed strip to the entire plane, with the exact original Euclidean
coordinates inside. Clamping and carrying the exterior excess gives a
single formula, a native continuous inverse, and joint family continuity. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05LiteralStripPlaneExtension
open Set Function
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05ActualOpenAnnulusDynamics
  Ch05ActualReturningDisks

abbrev Plane := ℝ × ℝ

def EdgesPreserved (f : ClosedStrip → ClosedStrip) : Prop :=
  (∀ p, (f p).2 = bottomRadius ↔ p.2 = bottomRadius) ∧
  (∀ p, (f p).2 = topRadius ↔ p.2 = topRadius)

def clampedStrip (p : Plane) : ClosedStrip :=
  (p.1, projIcc (-1) 1 (by norm_num : (-1 : ℝ) ≤ 1) p.2)

def intoPlane (p : ClosedStrip) : Plane := (p.1, p.2)

def verticalExcess (p : Plane) : ℝ := p.2 - ((clampedStrip p).2 : ℝ)

def planeExtend (f : ClosedStrip → ClosedStrip) (p : Plane) : Plane :=
  let q := f (clampedStrip p)
  (q.1, (q.2 : ℝ) + verticalExcess p)

theorem continuous_clampedStrip : Continuous clampedStrip :=
  continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)

theorem continuous_intoPlane : Continuous intoPlane :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem continuous_verticalExcess : Continuous verticalExcess :=
  continuous_snd.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_clampedStrip))

@[simp] theorem clamp_intoPlane (p : ClosedStrip) : clampedStrip (intoPlane p) = p :=
  Prod.ext rfl (projIcc_val (by norm_num : (-1 : ℝ) ≤ 1) p.2)

@[simp] theorem verticalExcess_intoPlane (p : ClosedStrip) : verticalExcess (intoPlane p) = 0 := by
  unfold verticalExcess
  rw [clamp_intoPlane]
  exact sub_self _

theorem continuous_planeExtend {f : ClosedStrip → ClosedStrip} (hf : Continuous f) :
    Continuous (planeExtend f) := by
  exact (continuous_fst.comp (hf.comp continuous_clampedStrip)).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp (hf.comp continuous_clampedStrip))).add
      continuous_verticalExcess)

theorem continuous_planeExtend_family {T : Type*} [TopologicalSpace T]
    (f : T → ClosedStrip → ClosedStrip) (hf : Continuous (fun v : T × ClosedStrip => f v.1 v.2)) :
    Continuous (fun v : T × Plane => planeExtend (f v.1) v.2) := by
  have hg := hf.comp (continuous_fst.prodMk (continuous_clampedStrip.comp continuous_snd))
  exact (continuous_fst.comp hg).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp hg)).add
      (continuous_verticalExcess.comp continuous_snd))

@[simp] theorem planeExtend_intoPlane (f : ClosedStrip → ClosedStrip) (p : ClosedStrip) :
    planeExtend f (intoPlane p) = intoPlane (f p) := by
  unfold planeExtend
  rw [clamp_intoPlane, verticalExcess_intoPlane]
  simp [intoPlane]

private theorem clamped_lower (p : Plane) (hp : p.2 ≤ -1) :
    (clampedStrip p).2 = bottomRadius :=
  projIcc_of_le_left (by norm_num : (-1 : ℝ) ≤ 1) hp

private theorem clamped_upper (p : Plane) (hp : 1 ≤ p.2) :
    (clampedStrip p).2 = topRadius :=
  projIcc_of_right_le (by norm_num : (-1 : ℝ) ≤ 1) hp

private theorem lower_output {f : ClosedStrip → ClosedStrip} (he : EdgesPreserved f)
    {p : Plane} (hp : p.2 ≤ -1) : (planeExtend f p).2 = p.2 := by
  change ((f (clampedStrip p)).2 : ℝ) + (p.2 - ((clampedStrip p).2 : ℝ)) = p.2
  rw [(he.1 _).mpr (clamped_lower p hp), clamped_lower p hp]
  ring

private theorem upper_output {f : ClosedStrip → ClosedStrip} (he : EdgesPreserved f)
    {p : Plane} (hp : 1 ≤ p.2) : (planeExtend f p).2 = p.2 := by
  change ((f (clampedStrip p)).2 : ℝ) + (p.2 - ((clampedStrip p).2 : ℝ)) = p.2
  rw [(he.2 _).mpr (clamped_upper p hp), clamped_upper p hp]
  ring

/-- The exact strip dynamics is the projection of the plane extension.
Outside, this is the genuine same-edge action and unchanged height. -/
theorem clamp_planeExtend {f : ClosedStrip → ClosedStrip} (hf : EdgesPreserved f) (p : Plane) :
    clampedStrip (planeExtend f p) = f (clampedStrip p) := by
  by_cases hlow : p.2 ≤ -1
  · have hy := lower_output hf hlow
    exact Prod.ext rfl ((clamped_lower _ (hy.symm ▸ hlow)).trans
      ((hf.1 _).mpr (clamped_lower p hlow)).symm)
  by_cases hhigh : 1 ≤ p.2
  · have hy := upper_output hf hhigh
    exact Prod.ext rfl ((clamped_upper _ (hy.symm ▸ hhigh)).trans
      ((hf.2 _).mpr (clamped_upper p hhigh)).symm)
  have hc : ((clampedStrip p).2 : ℝ) = p.2 := by
    change (projIcc (-1) 1 (by norm_num : (-1 : ℝ) ≤ 1) p.2 : ℝ) = p.2
    rw [projIcc_of_mem _ (show p.2 ∈ Icc (-1 : ℝ) 1 from ⟨le_of_not_ge hlow, le_of_not_ge hhigh⟩)]
  have hp : intoPlane (clampedStrip p) = p := Prod.ext rfl hc
  conv_lhs => rw [← hp]
  rw [planeExtend_intoPlane, clamp_intoPlane]

@[simp] theorem verticalExcess_planeExtend {f : ClosedStrip → ClosedStrip}
    (hf : EdgesPreserved f) (p : Plane) :
    verticalExcess (planeExtend f p) = verticalExcess p := by
  unfold verticalExcess
  rw [clamp_planeExtend hf]
  change ((f (clampedStrip p)).2 : ℝ) + verticalExcess p -
    ((f (clampedStrip p)).2 : ℝ) = p.2 - ((clampedStrip p).2 : ℝ)
  rw [add_sub_cancel_left]
  rfl

private theorem clamp_excess_inj {p q : Plane} (hcl : clampedStrip p = clampedStrip q)
    (hV : verticalExcess p = verticalExcess q) : p = q := by
  have h1 : p.1 = q.1 := congrArg (fun z : ClosedStrip => z.1) hcl
  have h2 := congrArg (fun z : ClosedStrip => (z.2 : ℝ)) hcl
  apply Prod.ext h1
  unfold verticalExcess at hV
  linarith

theorem edgesPreserved_symm (f : ClosedStrip ≃ₜ ClosedStrip) (hf : EdgesPreserved f) :
    EdgesPreserved f.symm := by
  exact ⟨fun p => by simpa only [f.apply_symm_apply] using (hf.1 (f.symm p)).symm,
    fun p => by simpa only [f.apply_symm_apply] using (hf.2 (f.symm p)).symm⟩

/-- The actual extension is a homeomorphism, with the extension of the
native inverse as its inverse. -/
def planeExtendHomeomorph (f : ClosedStrip ≃ₜ ClosedStrip) (hf : EdgesPreserved f) : Plane ≃ₜ Plane where
  toFun := planeExtend f
  invFun := planeExtend f.symm
  left_inv p := by
    apply clamp_excess_inj
    · rw [clamp_planeExtend (edgesPreserved_symm f hf), clamp_planeExtend hf, f.symm_apply_apply]
    · rw [verticalExcess_planeExtend (edgesPreserved_symm f hf), verticalExcess_planeExtend hf]
  right_inv p := by
    apply clamp_excess_inj
    · rw [clamp_planeExtend hf, clamp_planeExtend (edgesPreserved_symm f hf), f.apply_symm_apply]
    · rw [verticalExcess_planeExtend hf, verticalExcess_planeExtend (edgesPreserved_symm f hf)]
  continuous_toFun := continuous_planeExtend f.continuous
  continuous_invFun := continuous_planeExtend f.symm.continuous

theorem planeExtend_fix_iff {f : ClosedStrip → ClosedStrip} (hf : EdgesPreserved f) (p : Plane) :
    planeExtend f p = p ↔ f (clampedStrip p) = clampedStrip p := by
  constructor
  · intro h
    exact (clamp_planeExtend hf p).symm.trans (congrArg clampedStrip h)
  · intro h
    exact clamp_excess_inj ((clamp_planeExtend hf p).trans h) (verticalExcess_planeExtend hf p)

theorem actual_lift_edgesPreserved {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (he : PreservesBoundaryLevels e) : EdgesPreserved F.toFun := by
  refine ⟨fun p => ?_, fun p => ?_⟩
  · rw [actual_lift_radial_projects, Subtype.ext_iff, Subtype.ext_iff]
    exact he.1 (annulusCover p)
  · rw [actual_lift_radial_projects, Subtype.ext_iff, Subtype.ext_iff]
    exact he.2 (annulusCover p)

#print axioms planeExtendHomeomorph
#print axioms continuous_planeExtend_family
#print axioms clamp_planeExtend
#print axioms planeExtend_fix_iff
#print axioms actual_lift_edgesPreserved
end CannasHarness.Ch05LiteralStripPlaneExtension
