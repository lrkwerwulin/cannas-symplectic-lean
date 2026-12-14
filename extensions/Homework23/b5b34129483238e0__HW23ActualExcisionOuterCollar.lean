import CannasHarness.HW23ActualFixedPointExcision
import Mathlib.Topology.Homeomorph.Lemmas

/-! The original small removed disk has an explicit outer collar in the
literal excised surface. Its radius and inverse use the same ordinary
chart, without an abstract collar or a boundary integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

noncomputable section
open Set Topology Metric Function
open scoped Manifold

namespace CannasHarness.Smooth.HW23ActualExcisionOuterCollar

open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualFixedPointExcision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual radial change from radius r to radius s in the same affine chart. -/
def collarRadialChange (z : E) (r s : ℝ) (x : E) : E :=
  z + (s / r) • (x-z)

theorem collarRadialChange_distance (z x : E) {r s : ℝ} (hr : 0 < r)
    (hs : 0 ≤ s) (hx : dist x z = r) :
    dist (collarRadialChange z r s x) z = s := by
  rw [collarRadialChange,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hs hr.le),← dist_eq_norm,hx,div_mul_cancel₀ _ hr.ne']

@[simp] theorem collarRadialChange_self (z x : E) {r : ℝ} (hr : r ≠ 0) :
    collarRadialChange z r r x = x := by
  rw [collarRadialChange,div_self hr,one_smul]
  abel

theorem collarRadialChange_comp (z x : E) {r s t : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    collarRadialChange z s t (collarRadialChange z r s x) = collarRadialChange z r t x := by
  have h : (t/s)*(s/r) = t/r := by field_simp [hr,hs]
  simp only [collarRadialChange,add_sub_cancel_left,smul_smul,h]

/-- The actual coordinate shell; its inner edge is included and its
outer edge is excluded. -/
def outerChartShell (z : E) (r R : ℝ) : Set E :=
  {y | dist y z ∈ Ico r R}

/-- The explicit radial change is a homeomorphism of the entire shell, not
just an angular branch. The inverse records radius and projects radially. -/
def radialOuterChartHomeo (z : E) {r R : ℝ} (hr : 0 < r) :
    (sphere z r × Ico r R) ≃ₜ outerChartShell z r R where
  toFun a := ⟨collarRadialChange z r a.2.val a.1.val,by
    change dist _ z ∈ Ico r R
    rw [collarRadialChange_distance z a.1.val hr (hr.le.trans a.2.property.1)
      (mem_sphere.mp a.1.property)]
    exact a.2.property⟩
  invFun y := (⟨collarRadialChange z (dist y.val z) r y.val,mem_sphere.mpr
      (collarRadialChange_distance z y.val (hr.trans_le y.property.1) hr.le rfl)⟩,
    ⟨dist y.val z,y.property⟩)
  left_inv := by
    intro a
    have ha := collarRadialChange_distance z a.1.val hr (hr.le.trans a.2.property.1)
      (mem_sphere.mp a.1.property)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ha)
    change collarRadialChange z (dist (collarRadialChange z r a.2.val a.1.val) z)
      r (collarRadialChange z r a.2.val a.1.val) = a.1.val
    rw [ha,collarRadialChange_comp z a.1.val hr.ne' (hr.trans_le a.2.property.1).ne',
      collarRadialChange_self z a.1.val hr.ne']
  right_inv := by
    intro y
    apply Subtype.ext
    change collarRadialChange z r (dist y.val z)
      (collarRadialChange z (dist y.val z) r y.val) = y.val
    rw [collarRadialChange_comp z y.val (hr.trans_le y.property.1).ne' hr.ne',
      collarRadialChange_self z y.val (hr.trans_le y.property.1).ne']
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.add (((continuous_subtype_val.comp continuous_snd).div_const r).smul
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const))
  continuous_invFun := by
    have hd : Continuous (fun y : outerChartShell z r R => dist y.val z) :=
      continuous_subtype_val.dist continuous_const
    have hS : Continuous (fun y : outerChartShell z r R => r / dist y.val z) :=
      continuous_const.div hd (fun y => (hr.trans_le y.property.1).ne')
    have hV : Continuous (fun y : outerChartShell z r R => collarRadialChange z (dist y.val z) r y.val) :=
      continuous_const.add (hS.smul (continuous_subtype_val.sub continuous_const))
    exact (hV.subtype_mk _).prodMk (hd.subtype_mk _)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => (𝓘(ℝ,E))
local notation "C" p:max => (extChartAt IE p)
local notation "z" p:max => (extChartAt IE p p)

/-- Restrict the original ordinary extended chart to an actual subset of
its target, with both inherited topologies and the unchanged chart maps. -/
private def actualChartImageHomeo (p : M) (S : Set E) (hS : S ⊆ (C p).target) :
    ((C p).symm '' S : Set M) ≃ₜ S where
  toFun x := ⟨(C p) x.val,by
    obtain ⟨y,hy,he⟩ := x.property
    rw [← he,(C p).right_inv (hS hy)]
    exact hy⟩
  invFun y := ⟨(C p).symm y.val,⟨y.val,y.property,rfl⟩⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply (C p).left_inv
    obtain ⟨y,hy,he⟩ := x.property
    rw [← he]
    exact (C p).map_target (hS hy)
  right_inv := by
    intro y
    exact Subtype.ext ((C p).right_inv (hS y.property))
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (continuousOn_extChartAt p).comp_continuous continuous_subtype_val ?_
    intro x
    obtain ⟨y,hy,he⟩ := x.property
    rw [← he]
    exact (C p).map_target (hS hy)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuousOn_extChartAt_symm p).comp_continuous continuous_subtype_val
      (fun x => hS x.property)

variable [AddAction RadianCircle M]
local notation "F" => (actualSurfaceFixedSet M)
local notation "A" r:max => (actualFiniteFixedExcision (E := E) r : Set M)

/-- Literal neighborhood of the removed disk in the original
surface complement, with the exact two ambient membership predicates. -/
def actualExcisionCollarPatch (p : M) (r R : ℝ) : Set M :=
  (A r) ∩ actualFixedOpenDisk (E := E) p R

theorem actualExcisionCollarPatch_chart_eq (p : M) (hp : p ∈ F) {r R : ℝ}
    (hrR : r < R) (hT : closedBall (z p) R ⊆ (C p).target)
    (hD : (F).PairwiseDisjoint (fun q : M => actualFixedClosedDisk (E := E) q R)) :
    (C p).symm '' outerChartShell (z p) r R = actualExcisionCollarPatch (E := E) p r R := by
  have hSmall (q : M) : actualFixedOpenDisk (E := E) q r ⊆
      actualFixedClosedDisk (E := E) q R := by
    apply image_mono
    intro y hy
    exact mem_closedBall.mpr ((mem_ball.mp hy).trans hrR).le
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hyB : y ∈ ball (z p) R := mem_ball.mpr hy.2
    have hyT := hT (ball_subset_closedBall hyB)
    refine ⟨?_,⟨y,hyB,rfl⟩⟩
    intro hBad
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hBad
    by_cases he : q = p
    · subst q
      obtain ⟨w,hw,hEq⟩ := hxq
      have hwB : w ∈ ball (z p) R := mem_ball.mpr ((mem_ball.mp hw).trans hrR)
      have hwEq := (C p).symm.injOn (hT (ball_subset_closedBall hwB)) hyT hEq
      exact (not_lt_of_ge hy.1) (mem_ball.mp (hwEq ▸ hw))
    · exact Set.disjoint_left.mp (hD hp hq (Ne.symm he))
        ⟨y,ball_subset_closedBall hyB,rfl⟩ (hSmall q hxq)
  · rintro ⟨hx,⟨y,hy,he⟩⟩
    refine ⟨y,⟨le_of_not_gt ?_,mem_ball.mp hy⟩,he⟩
    intro hy'
    exact hx (mem_iUnion₂.mpr ⟨p,hp,y,mem_ball.mpr hy',he⟩)

/-- The radial collar image is open in the actual excised subtype,
though its inner circle is not open in the ambient surface. -/
theorem actualExcisionCollarPatch_relativeOpen (p : M) {r R : ℝ}
    (hT : closedBall (z p) R ⊆ (C p).target) :
    IsOpen {x : (A r) | x.val ∈ actualFixedOpenDisk (E := E) p R} :=
  (actualFixedOpenDisk_isOpen p R (ball_subset_closedBall.trans hT)).preimage continuous_subtype_val

/-- Whole actual local boundary collar, including the seam at radius r.
The result is on the inherited complement, not a replacement carrier. -/
def actualExcisionOuterCollar (p : M) (hp : p ∈ F) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hT : closedBall (z p) R ⊆ (C p).target)
    (hD : (F).PairwiseDisjoint (fun q : M => actualFixedClosedDisk (E := E) q R)) :
    (actualFixedChartSphere (E := E) p r × Ico r R) ≃ₜ actualExcisionCollarPatch (E := E) p r R :=
  ((actualChartImageHomeo p (sphere (z p) r) (fun _ hx =>
    hT (mem_closedBall.mpr ((mem_sphere.mp hx).trans_le hrR.le)))).prodCongr
    (Homeomorph.refl _)).trans
    ((radialOuterChartHomeo (z p) hr).trans
      ((actualChartImageHomeo p (outerChartShell (z p) r R) (fun _ hy =>
        hT (mem_closedBall.mpr hy.2.le))).symm.trans
        (Homeomorph.setCongr (actualExcisionCollarPatch_chart_eq p hp hrR hT hD))))

theorem actualExcisionOuterCollar_apply (p : M) (hp : p ∈ F) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hT : closedBall (z p) R ⊆ (C p).target)
    (hD : (F).PairwiseDisjoint (fun q : M => actualFixedClosedDisk (E := E) q R))
    (x : actualFixedChartSphere (E := E) p r) (s : Ico r R) :
    (actualExcisionOuterCollar p hp hr hrR hT hD (x,s) : M) =
      (C p).symm (collarRadialChange (z p) r s.val ((C p) x.val)) := rfl

theorem actualExcisionOuterCollar_seam (p : M) (hp : p ∈ F) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hT : closedBall (z p) R ⊆ (C p).target)
    (hD : (F).PairwiseDisjoint (fun q : M => actualFixedClosedDisk (E := E) q R))
    (x : actualFixedChartSphere (E := E) p r) :
    (actualExcisionOuterCollar p hp hr hrR hT hD (x,⟨r,le_rfl,hrR⟩) : M) = x.val := by
  rw [actualExcisionOuterCollar_apply p hp hr hrR hT hD,collarRadialChange_self (z p) ((C p) x.val) hr.ne']
  apply (C p).left_inv
  obtain ⟨y,hy,he⟩ := x.property
  rw [← he]
  exact (C p).map_target (hT (mem_closedBall.mpr ((mem_sphere.mp hy).trans_le hrR.le)))

/-- The exact true geometric clockwise ray is preserved by the collar. -/
theorem actualExcisionOuterCollar_sameClock (p : M) (hp : p ∈ F) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hT : closedBall (z p) R ⊆ (C p).target)
    (hD : (F).PairwiseDisjoint (fun q : M => actualFixedClosedDisk (E := E) q R))
    (e : E ≃ₗᵢ[ℝ] ℂ) (t : ℝ) (s : Ico r R)
    (x : actualFixedChartSphere (E := E) p r)
    (hx : x.val = (C p).symm (ordinaryFixedPointChartCircle p e r (-t))) :
    (actualExcisionOuterCollar p hp hr hrR hT hD (x,s) : M) =
      (C p).symm (ordinaryFixedPointChartCircle p e s.val (-t)) := by
  rw [actualExcisionOuterCollar_apply p hp hr hrR hT hD,hx]
  have ht : ordinaryFixedPointChartCircle p e r (-t) ∈ (C p).target := by
    apply hT
    rw [mem_closedBall,ordinaryFixedPointChartCircle,dist_eq_norm,add_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_of_pos hr,e.symm.norm_map,ordinaryUnitClock_norm,mul_one]
    exact hrR.le
  rw [(C p).right_inv ht,ordinaryFixedPointChartCircle,ordinaryFixedPointChartCircle,
    collarRadialChange,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hr.ne']

variable [ProperSpace E] [T2Space M]

/-- One common outer radius works at the actual finite fixed set, with
unconditional local collars at every positive smaller excision radius. -/
theorem actualExcisionOuterCollar_commonRadius (hF : (F).Finite) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R → ∀ p ∈ F,
      ∃ H : (actualFixedChartSphere (E := E) p r × Ico r R) ≃ₜ actualExcisionCollarPatch (E := E) p r R,
        ∀ (x : actualFixedChartSphere (E := E) p r) (s : Ico r R),
          (H (x,s) : M) = (C p).symm (collarRadialChange (z p) r s.val ((C p) x.val)) := by
  obtain ⟨R,hR,h⟩ := actualFiniteFixedDisks_commonRadius (E := E) hF
  obtain ⟨hD,hW⟩ := h R hR le_rfl
  refine ⟨R,hR,?_⟩
  intro r hr hrR p hp
  exact ⟨actualExcisionOuterCollar p hp hr hrR (hW p hp).1 hD,
    actualExcisionOuterCollar_apply p hp hr hrR (hW p hp).1 hD⟩

#print axioms collarRadialChange_distance
#print axioms collarRadialChange_comp
#print axioms radialOuterChartHomeo
#print axioms actualExcisionCollarPatch_chart_eq
#print axioms actualExcisionCollarPatch_relativeOpen
#print axioms actualExcisionOuterCollar_apply
#print axioms actualExcisionOuterCollar_seam
#print axioms actualExcisionOuterCollar_sameClock
#print axioms actualExcisionOuterCollar_commonRadius
end CannasHarness.Smooth.HW23ActualExcisionOuterCollar
