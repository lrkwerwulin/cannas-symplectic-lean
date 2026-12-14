import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The actual Euclidean round four-sphere with real stereographic charts

The two signed charts have literal domain in the unit sphere of real
Euclidean 5-space and model the same rank-four hyperplane. The true rational
inverse lands on the unit sphere. This supplies an actual native tangent
carrier for a stable tangent-bundle calculation, not a sphere obstruction.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

noncomputable section
open Set Function Module
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace CannasHarness.Chapter13ActualFourSphere

abbrev E5 := EuclideanSpace ℝ (Fin 5)
abbrev ActualS4 := Metric.sphere (0 : E5) 1

def sphere4North : E5 := EuclideanSpace.single (0 : Fin 5) 1

theorem sphere4_north_norm : ‖sphere4North‖ = 1 := by
  simp [sphere4North]

def sphere4Q (x : E5) : ℝ := ⟪x,x⟫

theorem sphere4_q_norm (x : E5) : sphere4Q x = ‖x‖ ^ 2 :=
  real_inner_self_eq_norm_sq x

theorem sphere4_north_Q : sphere4Q sphere4North = 1 := by
  rw [sphere4_q_norm, sphere4_north_norm, one_pow]

theorem sphere4_q_smooth : ContDiff ℝ ∞ sphere4Q :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E5)).contDiff.comp
    (contDiff_id.prodMk contDiff_id)

theorem sphere4_unit_norm (x : ActualS4) : ‖(x : E5)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.property

theorem sphere4_unit_Q (x : ActualS4) : sphere4Q (x : E5) = 1 := by
  rw [sphere4_q_norm, sphere4_unit_norm, one_pow]

def sphere4Height : E5 →L[ℝ] ℝ := innerSL ℝ sphere4North

abbrev K4 := sphere4Height.toLinearMap.ker

theorem sphere4_height_north : sphere4Height sphere4North = 1 := sphere4_north_Q

theorem sphere4_height_K (v : K4) : sphere4Height (v : E5) = 0 := v.property

theorem sphere4_model_rank : Module.finrank ℝ K4 = 4 := by
  have hs : Surjective sphere4Height.toLinearMap :=
    fun a => ⟨a • sphere4North, by
      change sphere4Height (a • sphere4North) = a
      rw [map_smul, sphere4_height_north, smul_eq_mul, mul_one]⟩
  have h := LinearMap.finrank_range_add_finrank_ker sphere4Height.toLinearMap
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self,
    finrank_euclideanSpace_fin] at h
  change 1 + Module.finrank ℝ K4 = 5 at h
  omega

def sphere4Horiz : E5 →L[ℝ] K4 :=
  (ContinuousLinearMap.id ℝ E5 - sphere4Height.smulRight sphere4North).codRestrict _ fun x => by
    change sphere4Height (x - sphere4Height x • sphere4North) = 0
    rw [map_sub, map_smul, sphere4_height_north, smul_eq_mul, mul_one, sub_self]

theorem sphere4_horiz_apply (x : E5) :
    (sphere4Horiz x : E5) = x - sphere4Height x • sphere4North := rfl

theorem sphere4_horiz_north : sphere4Horiz sphere4North = 0 := by
  apply Subtype.ext
  rw [sphere4_horiz_apply, sphere4_height_north, one_smul, sub_self]
  rfl

theorem sphere4_horiz_K (v : K4) : sphere4Horiz (v : E5) = v := by
  apply Subtype.ext
  rw [sphere4_horiz_apply, sphere4_height_K, zero_smul, sub_zero]

theorem sphere4_split (x : E5) :
    sphere4Height x • sphere4North + (sphere4Horiz x : E5) = x := by
  rw [sphere4_horiz_apply]
  abel

theorem sphere4_Q_join (a b : ℝ) (v : K4) :
    sphere4Q (a • sphere4North + b • (v : E5)) =
      a^2 + b^2 * sphere4Q (v : E5) := by
  have hv : ⟪sphere4North,(v : E5)⟫ = 0 := sphere4_height_K v
  have hr : ⟪(v : E5),sphere4North⟫ = 0 := (real_inner_comm _ _).trans hv
  unfold sphere4Q
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hv, hr, mul_zero, add_zero, zero_add, show ⟪sphere4North,sphere4North⟫ = 1 from sphere4_north_Q]
  ring

theorem sphere4_unit_split (x : ActualS4) :
    (sphere4Height (x : E5))^2 + sphere4Q (sphere4Horiz (x : E5) : E5) = 1 := by
  have h := sphere4_Q_join (sphere4Height (x : E5)) 1 (sphere4Horiz (x : E5))
  rw [one_smul, sphere4_split, sphere4_unit_Q, one_pow, one_mul] at h
  exact h.symm

def sphere4Den (s : ℝ) (x : E5) : ℝ := 1 + s * sphere4Height x
def sphere4Rad (v : K4) : ℝ := sphere4Q (v : E5) / 4
def sphere4BackDen (v : K4) : ℝ := 1 + sphere4Rad v
def sphere4C (v : K4) : ℝ := (1 - sphere4Rad v) / sphere4BackDen v
def sphere4T (v : K4) : ℝ := 1 / sphere4BackDen v

theorem sphere4_back_den_pos (v : K4) : 0 < sphere4BackDen v := by
  unfold sphere4BackDen sphere4Rad
  linarith [show 0 ≤ sphere4Q (v : E5) from real_inner_self_nonneg]

def sphere4F (s : ℝ) (x : E5) : K4 := (2 / sphere4Den s x) • sphere4Horiz x

def sphere4B (s : ℝ) (v : K4) : E5 :=
  (sphere4C v * s) • sphere4North + sphere4T v • (v : E5)

theorem sphere4_back_mem (s : ℝ) (hs : s^2 = 1) (v : K4) :
    sphere4B s v ∈ ActualS4 := by
  have hq : sphere4Q (sphere4B s v) = 1 := by
    unfold sphere4B
    rw [sphere4_Q_join, mul_pow, hs, mul_one]
    have hv : sphere4Q (v : E5) = 4 * sphere4Rad v := by unfold sphere4Rad; ring
    rw [hv]
    unfold sphere4C sphere4T
    field_simp [(sphere4_back_den_pos v).ne']
    unfold sphere4BackDen
    ring
  rw [sphere4_q_norm] at hq
  rw [Metric.mem_sphere, dist_zero_right]
  nlinarith [norm_nonneg (sphere4B s v)]

def sphere4Back (s : ℝ) (hs : s^2 = 1) (v : K4) : ActualS4 :=
  ⟨sphere4B s v, sphere4_back_mem s hs v⟩

theorem sphere4_den_back (s : ℝ) (hs : s^2 = 1) (v : K4) :
    sphere4Den s (sphere4B s v) = 2 / sphere4BackDen v := by
  unfold sphere4Den sphere4B
  rw [map_add, map_smul, map_smul, sphere4_height_north, sphere4_height_K,
    smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
  calc
    _ = 1 + s^2 * sphere4C v := by ring
    _ = _ := by
      rw [hs, one_mul]
      unfold sphere4C
      field_simp [(sphere4_back_den_pos v).ne']
      unfold sphere4BackDen
      ring

theorem sphere4_F_B (s : ℝ) (hs : s^2 = 1) (v : K4) :
    sphere4F s (sphere4B s v) = v := by
  unfold sphere4F
  rw [sphere4_den_back s hs]
  have h : sphere4Horiz (sphere4B s v) = sphere4T v • v := by
    unfold sphere4B
    rw [map_add, map_smul, map_smul, sphere4_horiz_north, sphere4_horiz_K,
      smul_zero, zero_add]
  rw [h, smul_smul]
  have ha : (2:ℝ) / (2 / sphere4BackDen v) * sphere4T v = 1 := by
    unfold sphere4T
    field_simp [(sphere4_back_den_pos v).ne']
  rw [ha, one_smul]

theorem sphere4_B_F (s : ℝ) (hs : s^2 = 1) (x : ActualS4)
    (hd : sphere4Den s (x : E5) ≠ 0) :
    sphere4B s (sphere4F s (x : E5)) = (x : E5) := by
  let h := sphere4Height (x : E5)
  let d := sphere4Den s (x : E5)
  let v := sphere4F s (x : E5)
  have hdn : d ≠ 0 := hd
  have hdef : d = 1 + s*h := rfl
  have hsq : (s*h)^2 = h^2 := by rw [mul_pow, hs, one_mul]
  have hQ : sphere4Q (sphere4Horiz (x : E5) : E5) = d * (1 - s*h) := by
    calc
      _ = 1 - h^2 := by linarith [sphere4_unit_split x]
      _ = 1 - (s*h)^2 := by rw [hsq]
      _ = _ := by rw [hdef]; ring
  have hrad : sphere4Rad v = (1-s*h)/d := by
    unfold sphere4Rad
    change ⟪(2/d) • (sphere4Horiz (x : E5) : E5),
      (2/d) • (sphere4Horiz (x : E5) : E5)⟫ / 4 = _
    rw [real_inner_smul_left, real_inner_smul_right]
    change (2/d * (2/d * sphere4Q (sphere4Horiz (x : E5) : E5))) / 4 = _
    rw [hQ]
    field_simp [hdn]
    ring
  have hplus : sphere4BackDen v = 2/d := by
    unfold sphere4BackDen
    rw [hrad]
    field_simp [hdn]
    rw [hdef]
    ring
  have hminus : 1 - sphere4Rad v = 2*(s*h)/d := by
    rw [hrad]
    field_simp [hdn]
    rw [hdef]
    ring
  have hcoef : sphere4C v = s*h := by
    unfold sphere4C
    rw [hminus, hplus]
    field_simp [hdn]
  have hscale : sphere4T v = d/2 := by
    unfold sphere4T
    rw [hplus]
    field_simp [hdn]
  have hh : s*h*s = h := by linear_combination h*hs
  have hv : d/2 * (2/d) = 1 := by field_simp [hdn]
  change sphere4B s v = (x : E5)
  unfold sphere4B
  rw [hcoef, hscale, hh]
  change h • sphere4North + (d/2) • ((2/d) • (sphere4Horiz (x : E5) : E5)) = (x : E5)
  rw [smul_smul, hv, one_smul, sphere4_split]

theorem sphere4_den_smooth (s : ℝ) : ContDiff ℝ ∞ (sphere4Den s) :=
  contDiff_const.add (contDiff_const.mul sphere4Height.contDiff)

theorem sphere4_den_open (s : ℝ) : IsOpen {x : E5 | sphere4Den s x ≠ 0} :=
  isOpen_ne_fun (sphere4_den_smooth s).continuous continuous_const

theorem sphere4_F_smooth (s : ℝ) :
    ContDiffOn ℝ ∞ (sphere4F s) {x : E5 | sphere4Den s x ≠ 0} := by
  unfold sphere4F
  exact (contDiff_const.contDiffOn.div (sphere4_den_smooth s).contDiffOn
    (fun _ h => h)).smul sphere4Horiz.contDiff.contDiffOn

theorem sphere4_B_smooth (s : ℝ) : ContDiff ℝ ∞ (sphere4B s) := by
  have ha : ContDiff ℝ ∞ sphere4Rad :=
    (sphere4_q_smooth.comp K4.subtypeL.contDiff).div_const 4
  have hb : ContDiff ℝ ∞ sphere4BackDen := contDiff_const.add ha
  have hn (v : K4) : sphere4BackDen v ≠ 0 := (sphere4_back_den_pos v).ne'
  have hc : ContDiff ℝ ∞ sphere4C := (contDiff_const.sub ha).div hb hn
  have ht : ContDiff ℝ ∞ sphere4T := contDiff_const.div hb hn
  exact ((hc.mul contDiff_const).smul_const sphere4North).add (ht.smul K4.subtypeL.contDiff)

def sphere4Chart (s : ℝ) (hs : s^2 = 1) : OpenPartialHomeomorph ActualS4 K4 where
  toFun x := sphere4F s (x : E5)
  invFun := sphere4Back s hs
  source := {x | sphere4Den s (x : E5) ≠ 0}
  target := univ
  map_source' := fun _ _ => Set.mem_univ _
  map_target' := fun v _ => by
    change sphere4Den s (sphere4B s v) ≠ 0
    rw [sphere4_den_back s hs]
    exact div_ne_zero (by norm_num) (sphere4_back_den_pos v).ne'
  left_inv' := fun x hx => Subtype.ext (sphere4_B_F s hs x hx)
  right_inv' := fun v _ => sphere4_F_B s hs v
  open_source := (sphere4_den_open s).preimage continuous_subtype_val
  open_target := isOpen_univ
  continuousOn_toFun := (sphere4_F_smooth s).continuousOn.comp
    continuous_subtype_val.continuousOn (fun _ h => h)
  continuousOn_invFun := ((sphere4_B_smooth s).continuous.subtype_mk
    (sphere4_back_mem s hs)).continuousOn

theorem sphere4_chart_target (s : ℝ) (hs : s^2 = 1) : (sphere4Chart s hs).target = univ := rfl

theorem sphere4_chart_transition_smooth (s t : ℝ) (hs : s^2=1) (ht : t^2=1) :
    ContDiffOn ℝ ∞ ((sphere4Chart s hs).symm.trans (sphere4Chart t ht))
      ((sphere4Chart s hs).symm.trans (sphere4Chart t ht)).source := by
  have hmap : MapsTo (sphere4B s)
      ((sphere4Chart s hs).symm.trans (sphere4Chart t ht)).source
      {x : E5 | sphere4Den t x ≠ 0} := by
    intro v hv
    rw [OpenPartialHomeomorph.trans_source] at hv
    exact hv.2
  exact (sphere4_F_smooth t).comp (sphere4_B_smooth s).contDiffOn hmap

def sphere4Plus : (1:ℝ)^2=1 := by norm_num
def sphere4Minus : (-1:ℝ)^2=1 := by norm_num

theorem sphere4_cover (x : ActualS4) :
    x ∈ (sphere4Chart 1 sphere4Plus).source ∨ x ∈ (sphere4Chart (-1) sphere4Minus).source := by
  change sphere4Den 1 (x : E5) ≠ 0 ∨ sphere4Den (-1) (x : E5) ≠ 0
  by_cases h : sphere4Den 1 (x : E5) = 0
  · right
    intro h'
    unfold sphere4Den at h h'
    linarith
  · exact Or.inl h

@[implicit_reducible]
def sphere4Atlas : ChartedSpace K4 ActualS4 := by
  classical
  refine {
    atlas := {e | ∃ s : ℝ, ∃ hs : s^2=1, e = sphere4Chart s hs}
    chartAt := fun x => if x ∈ (sphere4Chart 1 sphere4Plus).source then
      sphere4Chart 1 sphere4Plus else sphere4Chart (-1) sphere4Minus
    mem_chart_source := ?_
    chart_mem_atlas := ?_
  }
  · intro x
    split_ifs with hx
    · exact hx
    · exact (sphere4_cover x).resolve_left hx
  · intro x
    split_ifs
    · exact ⟨1,sphere4Plus,rfl⟩
    · exact ⟨-1,sphere4Minus,rfl⟩

local instance : ChartedSpace K4 ActualS4 := sphere4Atlas
local notation "IS4" => 𝓘(ℝ,K4)

theorem sphere4_chart_mem (s : ℝ) (hs : s^2=1) :
    sphere4Chart s hs ∈ atlas K4 ActualS4 := ⟨s,hs,rfl⟩

theorem sphere4_chart_at (x : ActualS4) :
    ∃ s : ℝ, ∃ hs : s^2=1, chartAt K4 x = sphere4Chart s hs :=
  chart_mem_atlas K4 x

theorem sphere4_manifold : IsManifold IS4 ∞ ActualS4 := by
  apply isManifold_of_contDiffOn
  rintro e f ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    Function.comp_id, Function.id_comp, preimage_id, inter_univ] using
    sphere4_chart_transition_smooth s t hs ht

local instance : IsManifold IS4 ∞ ActualS4 := sphere4_manifold

def sphere4Inclusion : ActualS4 → E5 := Subtype.val

theorem sphere4_inclusion_smooth : ContMDiff IS4 𝓘(ℝ,E5) ∞ sphere4Inclusion := by
  intro x
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  obtain ⟨s,hs,he⟩ := sphere4_chart_at x
  rw [extChartAt_coe_symm, he]
  change ContDiffWithinAt ℝ ∞ (sphere4B s) _ _
  exact (sphere4_B_smooth s).contDiffAt.contDiffWithinAt

#print axioms sphere4_model_rank
#print axioms sphere4_q_smooth
#print axioms sphere4_unit_split
#print axioms sphere4_back_mem
#print axioms sphere4_F_B
#print axioms sphere4_B_F
#print axioms sphere4_chart_transition_smooth
#print axioms sphere4Atlas
#print axioms sphere4_manifold
#print axioms sphere4_inclusion_smooth
end CannasHarness.Chapter13ActualFourSphere
