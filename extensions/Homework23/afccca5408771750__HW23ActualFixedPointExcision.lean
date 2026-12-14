import CannasHarness.HW23ActualUniformRadialJet
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Simultaneous excision disks for the actual finite fixed set, in the
original ordinary manifold charts. The topological frontier is identified
with true chart spheres; no manifold-with-boundary or integration claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
noncomputable section
open Set Filter Topology ChartedSpace Metric
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
variable (p : M)
local notation "c" => extChartAt IE p
local notation "z₀" => extChartAt IE p p

/-- True inverse-chart images of balls, not supplied disk neighborhoods. -/
def actualFixedOpenDisk (r : ℝ) : Set M := (c).symm '' ball z₀ r
def actualFixedClosedDisk (r : ℝ) : Set M := (c).symm '' closedBall z₀ r
def actualFixedChartSphere (r : ℝ) : Set M := (c).symm '' sphere z₀ r

theorem actualFixedOpenDisk_subset_closedDisk (r : ℝ) :
    actualFixedOpenDisk (E := E) p r ⊆ actualFixedClosedDisk (E := E) p r :=
  image_mono ball_subset_closedBall

theorem actualFixedOpenDisk_isOpen (r : ℝ) (hT : ball z₀ r ⊆ (c).target) :
    IsOpen (actualFixedOpenDisk (E := E) p r) := by
  have hEq : actualFixedOpenDisk (E := E) p r = (c).source ∩ (c) ⁻¹' ball z₀ r := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨(c).map_target (hT hy),?_⟩
      change (c) ((c).symm y) ∈ ball z₀ r
      rwa [(c).right_inv (hT hy)]
    · rintro ⟨hx,hxB⟩
      exact ⟨(c) x,hxB,(c).left_inv hx⟩
  rw [hEq]
  exact isOpen_extChartAt_preimage' p isOpen_ball

variable [ProperSpace E] [T2Space M]

omit [T2Space M] in
theorem actualFixedClosedDisk_isCompact (r : ℝ) (hT : closedBall z₀ r ⊆ (c).target) :
    IsCompact (actualFixedClosedDisk (E := E) p r) :=
  (isCompact_closedBall z₀ r).image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hT)

/-- The closure computation is on the actual original chart images. -/
theorem closure_actualFixedOpenDisk (r : ℝ) (hr : 0 < r)
    (hT : closedBall z₀ r ⊆ (c).target) :
    closure (actualFixedOpenDisk (E := E) p r) = actualFixedClosedDisk (E := E) p r := by
  apply le_antisymm
  · exact closure_minimal (actualFixedOpenDisk_subset_closedDisk (E := E) p r)
      (actualFixedClosedDisk_isCompact (E := E) p r hT).isClosed
  · have hCont : ContinuousOn (c).symm (closure (ball z₀ r)) := by
      rw [closure_ball z₀ hr.ne']
      exact (continuousOn_extChartAt_symm p).mono hT
    have hh := hCont.image_closure
    rw [closure_ball z₀ hr.ne'] at hh
    exact hh

omit [ProperSpace E] [T2Space M] in
theorem actualFixedClosedDisk_sdiff_openDisk (r : ℝ)
    (hT : closedBall z₀ r ⊆ (c).target) :
    actualFixedClosedDisk (E := E) p r \ actualFixedOpenDisk (E := E) p r = actualFixedChartSphere (E := E) p r := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hne⟩
    have hb : y ∉ ball z₀ r := fun hh => hne ⟨y,hh,rfl⟩
    refine ⟨y,mem_sphere.mpr ?_,rfl⟩
    exact (mem_closedBall.mp hy).antisymm (le_of_not_gt (fun h => hb (mem_ball.mpr h)))
  · rintro ⟨y,hy,rfl⟩
    have hyC : y ∈ closedBall z₀ r := sphere_subset_closedBall hy
    refine ⟨⟨y,hyC,rfl⟩,?_⟩
    rintro ⟨y',hy',hEq⟩
    have he : y' = y := (c).symm.injOn (hT (ball_subset_closedBall hy')) (hT hyC) hEq
    have hl := mem_ball.mp (he ▸ hy')
    exact (lt_irrefl r) ((mem_sphere.mp hy) ▸ hl)

theorem frontier_actualFixedOpenDisk (r : ℝ) (hr : 0 < r)
    (hT : closedBall z₀ r ⊆ (c).target) :
    frontier (actualFixedOpenDisk (E := E) p r) = actualFixedChartSphere (E := E) p r := by
  rw [frontier,closure_actualFixedOpenDisk (E := E) p r hr hT,
    (actualFixedOpenDisk_isOpen (E := E) p r (ball_subset_closedBall.trans hT)).interior_eq,
    actualFixedClosedDisk_sdiff_openDisk (E := E) p r hT]

variable [AddAction RadianCircle M]
local notation "F" => actualSurfaceFixedSet M

/-- For all positive radii below one common bound, the actual chart
disks have disjoint compact closures and intersect the actual fixed
set exactly at their marked centers. This includes an empty fixed set. -/
theorem actualFiniteFixedDisks_commonRadius (hF : (F).Finite) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ R →
      (F).PairwiseDisjoint (fun q : M => actualFixedClosedDisk (E := E) q r) ∧
      ∀ q ∈ F,
        closedBall (extChartAt IE q q) r ⊆ (extChartAt IE q).target ∧
        IsCompact (actualFixedClosedDisk (E := E) q r) ∧
        actualFixedClosedDisk (E := E) q r ∩ F = {q} ∧
        frontier (actualFixedOpenDisk (E := E) q r) = actualFixedChartSphere (E := E) q r := by
  obtain ⟨U,hU,hD⟩ := hF.t2_separation
  have hLoc (q : M) :
      ∀ᶠ r : ℝ in 𝓝 (0:ℝ), closedBall (extChartAt IE q q) r ⊆
        (extChartAt IE q).target ∩ (extChartAt IE q).symm ⁻¹' U q := by
    have hT : (extChartAt IE q).target ∈ 𝓝 (extChartAt IE q q) :=
      (isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)
    have hN : U q ∈ 𝓝 ((extChartAt IE q).symm (extChartAt IE q q)) := by
      rw [(extChartAt IE q).left_inv (mem_extChartAt_source q)]
      exact (hU q).2.mem_nhds (hU q).1
    have hPre : (extChartAt IE q).symm ⁻¹' U q ∈ 𝓝 (extChartAt IE q q) :=
      (continuousAt_extChartAt_symm (I := IE) q).preimage_mem_nhds hN
    obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp (inter_mem hT hPre)
    filter_upwards [Iio_mem_nhds hδ] with r hr y hy
    exact hB (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt hr))
  have hNear : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), ∀ q ∈ F,
      closedBall (extChartAt IE q q) r ⊆
        (extChartAt IE q).target ∩ (extChartAt IE q).symm ⁻¹' U q :=
    hF.eventually_all.mpr (fun q _ => hLoc q)
  obtain ⟨δ,hδ,hAll⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro r hr hrR
  have hsmall : r ∈ ball (0:ℝ) δ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]
    linarith
  have hIn (q : M) (hq : q ∈ F) : actualFixedClosedDisk (E := E) q r ⊆ U q := by
    intro x hx
    obtain ⟨y,hy,hEq⟩ := hx
    rw [← hEq]
    exact (hAll hsmall q hq hy).2
  refine ⟨?_,?_⟩
  · intro p hp q hq hpq
    exact (hD hp hq hpq).mono (hIn p hp) (hIn q hq)
  · intro q hq
    have hT : closedBall (extChartAt IE q q) r ⊆ (extChartAt IE q).target :=
      fun _ hy => (hAll hsmall q hq hy).1
    refine ⟨hT,actualFixedClosedDisk_isCompact (E := E) q r hT,?_,frontier_actualFixedOpenDisk (E := E) q r hr hT⟩
    ext x
    constructor
    · rintro ⟨hx,hxF⟩
      refine mem_singleton_iff.mpr ?_
      by_contra hne
      exact Set.disjoint_left.mp (hD hq hxF (Ne.symm hne)) (hIn q hq hx) (hU x).1
    · intro hx
      have he : x = q := mem_singleton_iff.mp hx
      subst x
      exact ⟨⟨extChartAt IE q q,mem_closedBall_self hr.le,
        (extChartAt IE q).left_inv (mem_extChartAt_source q)⟩,hq⟩

/-- Actual complement of all small open coordinate disks. -/
def actualFiniteFixedExcision (r : ℝ) : Set M :=
  (⋃ q ∈ F, actualFixedOpenDisk (E := E) q r)ᶜ

/-- All topological frontier points of the simultaneous excision, and
only those points, lie on the actual chart spheres. The excised
region is closed and contains no original fixed points. -/
theorem actualFiniteFixedExcision_frontier (hF : (F).Finite) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ R →
      IsClosed (actualFiniteFixedExcision (E := E) r : Set M) ∧
      Disjoint (actualFiniteFixedExcision (E := E) r : Set M) F ∧
      frontier (actualFiniteFixedExcision (E := E) r : Set M) =
        ⋃ q ∈ F, actualFixedChartSphere (E := E) q r := by
  obtain ⟨R,hR,hSmall⟩ := actualFiniteFixedDisks_commonRadius (E := E) hF
  refine ⟨R,hR,?_⟩
  intro r hr hrR
  let U := fun q : M => actualFixedOpenDisk (E := E) q r
  let C := fun q : M => actualFixedClosedDisk (E := E) q r
  obtain ⟨hSep,hC⟩ := hSmall r hr hrR
  have hT (q : M) (hq : q ∈ F) :
      closedBall (extChartAt IE q q) r ⊆ (extChartAt IE q).target := (hC q hq).1
  have hU : IsOpen (⋃ q ∈ F, U q) :=
    isOpen_biUnion (fun q hq =>
      actualFixedOpenDisk_isOpen (E := E) q r (ball_subset_closedBall.trans (hT q hq)))
  have hClosed : IsClosed (⋃ q ∈ F, C q) :=
    hF.isClosed_biUnion (fun q hq => (hC q hq).2.1.isClosed)
  have hUSub (q : M) : U q ⊆ C q := actualFixedOpenDisk_subset_closedDisk (E := E) q r
  have hClosure : closure (⋃ q ∈ F, U q) = ⋃ q ∈ F, C q := by
    apply le_antisymm
    · apply closure_minimal _ hClosed
      intro x hx
      obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨q,hq,hUSub q hxq⟩
    · intro x hx
      obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hx
      have hl : closure (U q) = C q := closure_actualFixedOpenDisk (E := E) q r hr (hT q hq)
      have hSub : U q ⊆ ⋃ s ∈ F, U s := fun _ hx => mem_iUnion₂.mpr ⟨q,hq,hx⟩
      exact closure_mono hSub (hl.symm ▸ hxq)
  refine ⟨hU.isClosed_compl,?_⟩
  constructor
  · apply Set.disjoint_left.mpr
    intro q hq hqF
    apply hq
    apply mem_iUnion₂.mpr
    exact ⟨q,hqF,extChartAt IE q q,mem_ball_self hr,
      (extChartAt IE q).left_inv (mem_extChartAt_source q)⟩
  · change frontier (⋃ q ∈ F,U q)ᶜ = ⋃ q ∈ F, actualFixedChartSphere (E := E) q r
    rw [frontier_compl,frontier,hClosure,hU.interior_eq]
    have hS (q : M) (hq : q ∈ F) : C q \ U q = actualFixedChartSphere (E := E) q r :=
      actualFixedClosedDisk_sdiff_openDisk (E := E) q r (hT q hq)
    ext x
    constructor
    · intro hx
      obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hx.1
      have hxs : x ∈ C q \ U q := ⟨hxq,fun huv => hx.2 (mem_iUnion₂.mpr ⟨q,hq,huv⟩)⟩
      exact mem_iUnion₂.mpr ⟨q,hq,hS q hq ▸ hxs⟩
    · intro hx
      obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
      have hxs : x ∈ C p \ U p := (hS p hp).symm ▸ hxp
      refine ⟨mem_iUnion₂.mpr ⟨p,hp,hxs.1⟩,?_⟩
      intro hu
      obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hu
      by_cases heq : q = p
      · subst q
        exact hxs.2 hxq
      · exact Set.disjoint_left.mp (hSep hp hq (Ne.symm heq)) hxs.1 (hUSub q hxq)

omit [ProperSpace E] [T2Space M] [AddAction RadianCircle M] in
/-- The actual clockwise inverse-chart loop parametrizes the entire
chart sphere, not merely a subset of it. No orientation is recomputed. -/
theorem actualFixedChartSphere_eq_clockwiseRange (e : E ≃ₗᵢ[ℝ] ℂ) (r : ℝ) (hr : 0 < r) :
    actualFixedChartSphere (E := E) p r =
      range (fun t : ℝ => (c).symm (ordinaryFixedPointChartCircle p e r (-t))) := by
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    let w : ℂ := e (y-z₀)
    let a : ℂ := r⁻¹ • w
    have hw : ‖w‖ = r := by
      rw [show w = e (y-z₀) from rfl,e.norm_map,← dist_eq_norm]
      exact mem_sphere.mp hy
    have ha : ‖a‖ = 1 := by
      rw [show a = r⁻¹ • w from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),hw,
        inv_mul_cancel₀ hr.ne']
    have harg : ordinaryUnitClock (Complex.arg a) = a := by
      have hh := Complex.norm_mul_exp_arg_mul_I a
      rw [ha,Complex.ofReal_one,one_mul,mul_comm (Complex.arg a : ℂ) Complex.I] at hh
      exact hh
    have hBack : r • e.symm a = y-z₀ := by
      apply e.injective
      rw [map_smul,e.apply_symm_apply,show a = r⁻¹ • w from rfl,smul_smul,mul_inv_cancel₀ hr.ne',
        one_smul]
    refine ⟨-(Complex.arg a),?_⟩
    apply congrArg (c).symm
    rw [neg_neg,ordinaryFixedPointChartCircle,harg,hBack]
    abel
  · rintro _ ⟨t,rfl⟩
    refine ⟨ordinaryFixedPointChartCircle p e r (-t),mem_sphere.mpr ?_,rfl⟩
    rw [ordinaryFixedPointChartCircle,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hr,e.symm.norm_map,ordinaryUnitClock_norm,mul_one]

#print axioms closure_actualFixedOpenDisk
#print axioms frontier_actualFixedOpenDisk
#print axioms actualFiniteFixedDisks_commonRadius
#print axioms actualFiniteFixedExcision_frontier
#print axioms actualFixedChartSphere_eq_clockwiseRange
end CannasHarness.Smooth.HW23ActualFixedPointExcision
