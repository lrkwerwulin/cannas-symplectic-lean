import CannasHarness.Chapter28ActualMinimalRouteCorners
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Strict real-inner-product geometry: actual positive adjacent
triangle equalities propagate ONE unit direction; the route length
is the endpoint distance. The actual full ray interval is attained
inside the original patches, not only its endpoints. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open Set
namespace CannasHarness.Chapter28EuclideanRouteStraightness
open CannasHarness.Chapter28FinitePatchRoutes
open CannasHarness.Chapter28MinimalRouteSubsegments
open CannasHarness.Chapter28ActualMinimalRouteCorners
variable {X I V : Type*} {K : I→Set X}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (f : X→V)

def EdgesDirection (u : V) : {x y : X}→PatchRoute K x y→Prop
  | _,_,.nil _ => True
  | x,_,.cons (y := a) _ _ _ tail => f a-f x=dist (f x) (f a)•u ∧ EdgesDirection u tail

def FirstDirection (u : V) : {x y : X}→PatchRoute K x y→Prop
  | _,_,.nil _ => True
  | x,_,.cons (y := a) _ _ _ _ => f a-f x=dist (f x) (f a)•u

theorem propagate_one_direction (u : V) {x y : X} (gamma : PatchRoute K x y)
    (hp : PositiveEdges f gamma) (hl : LocallyStraight K f gamma) (hFirst : FirstDirection f u gamma) :
    EdgesDirection f u gamma := by
  induction gamma with
  | nil => trivial
  | @cons x a y i hx ha tail ih =>
    refine ⟨hFirst,ih hp.2 hl.2 ?_⟩
    cases tail with
    | nil => trivial
    | @cons a b y j ha' hb rest =>
      have htri : dist (f x) (f b)=dist (f x) (f a)+dist (f a) (f b) := hl.1
      have hv : (f a-f x)+(f b-f a)=f b-f x := by abel
      have hnorm : ‖(f a-f x)+(f b-f a)‖=‖f a-f x‖+‖f b-f a‖ := by
        rw [hv]
        simpa only [dist_eq_norm'] using htri
      have heq := norm_add_eq_iff_real.mp hnorm
      have hn1 : ‖f a-f x‖=dist (f x) (f a) := (dist_eq_norm' (f x) (f a)).symm
      have hn2 : ‖f b-f a‖=dist (f a) (f b) := (dist_eq_norm' (f a) (f b)).symm
      rw [hn1,hn2,hFirst] at heq
      have heq' : dist (f x) (f a)•(dist (f a) (f b)•u)=dist (f x) (f a)•(f b-f a) := by
        simpa only [smul_smul,mul_comm] using heq
      exact (smul_right_injective V (ne_of_gt hp.1) heq').symm

theorem displacement_of_direction (u : V) {x y : X} (gamma : PatchRoute K x y)
    (hd : EdgesDirection f u gamma) : f y-f x=gamma.cost f•u := by
  induction gamma with
  | nil => simp [PatchRoute.cost]
  | @cons x a y i hx ha tail ih =>
    change f y-f x=(dist (f x) (f a)+tail.cost f)•u
    rw [add_smul,← hd.1,← ih hd.2]
    abel

theorem first_unit_direction {x a y : X} (i : I) (hx : x∈K i) (ha : a∈K i)
    (tail : PatchRoute K a y) (hp : PositiveEdges f (.cons i hx ha tail))
    (hl : LocallyStraight K f (.cons i hx ha tail)) :
    ∃u : V,‖u‖=1 ∧ EdgesDirection f u (.cons i hx ha tail) := by
  let d : ℝ := dist (f x) (f a)
  have hd : 0<d := hp.1
  let u : V := d⁻¹•(f a-f x)
  have hFirst : FirstDirection f u (.cons i hx ha tail) := by
    change f a-f x=d•(d⁻¹•(f a-f x))
    rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hd),one_smul]
  have hu : ‖u‖=1 := by
    change ‖d⁻¹•(f a-f x)‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),← dist_eq_norm',inv_mul_cancel₀ (ne_of_gt hd)]
  exact ⟨u,hu,propagate_one_direction f u (.cons i hx ha tail) hp hl hFirst⟩

theorem positive_straight_cost_eq_chord {x y : X} (gamma : PatchRoute K x y)
    (hp : PositiveEdges f gamma) (hl : LocallyStraight K f gamma) : gamma.cost f=dist (f x) (f y) := by
  cases gamma with
  | nil => simp [PatchRoute.cost]
  | @cons x a y i hx ha tail =>
    obtain ⟨u,hu,hd⟩ := first_unit_direction f i hx ha tail hp hl
    have he := displacement_of_direction f u (.cons i hx ha tail) hd
    rw [dist_eq_norm',he,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (PatchRoute.cost_nonneg f (.cons i hx ha tail)),hu,mul_one]

variable (hConv : ∀i : I,Convex ℝ (f '' K i))
include hConv in
theorem directional_ray_interval {x y : X} (u : V) (gamma : PatchRoute K x y)
    (hp : PositiveEdges f gamma) (hd : EdgesDirection f u gamma) :
    ∀s : ℝ,0≤s→s≤gamma.cost f→f x+s•u∈Set.range f := by
  induction gamma with
  | nil x =>
    intro s hs0 hs1
    have hs : s=0 := le_antisymm hs1 hs0
    exact ⟨x,by simp [hs]⟩
  | @cons x a y i hx ha tail ih =>
    intro s hs0 hs1
    let d : ℝ := dist (f x) (f a)
    have hdpos : 0<d := hp.1
    have haEq : f a=f x+d•u := (sub_eq_iff_eq_add.mp hd.1).trans (add_comm _ _)
    by_cases hsd : s≤d
    · let t : ℝ := s/d
      have ht0 : 0≤t := div_nonneg hs0 hdpos.le
      have ht1 : t≤1 := (div_le_iff₀ hdpos).mpr (by simpa only [one_mul] using hsd)
      have hv := (hConv i).lineMap_mem ⟨x,hx,rfl⟩ ⟨a,ha,rfl⟩ ⟨ht0,ht1⟩
      have hscale : t*d=s := div_mul_cancel₀ s (ne_of_gt hdpos)
      have he : AffineMap.lineMap (f x) (f a) t=f x+s•u := by
        rw [AffineMap.lineMap_apply_module,haEq,smul_add,smul_smul,hscale]
        simp only [sub_smul,one_smul]
        abel
      obtain ⟨z,_hz,hfz⟩ := hv
      exact ⟨z,hfz.trans he⟩
    · have hr0 : 0≤s-d := sub_nonneg.mpr (le_of_not_ge hsd)
      have hr1 : s-d≤tail.cost f := by change s≤d+tail.cost f at hs1;linarith
      obtain ⟨z,hz⟩ := ih hp.2 hd.2 (s-d) hr0 hr1
      refine ⟨z,hz.trans ?_⟩
      rw [haEq,sub_smul]
      abel

end CannasHarness.Chapter28EuclideanRouteStraightness
