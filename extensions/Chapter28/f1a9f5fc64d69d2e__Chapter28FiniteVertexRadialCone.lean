import CannasHarness.Chapter28FiniteVertexConeBase
import Mathlib.Geometry.Convex.Cone.Pointed

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28FiniteVertexRadialCone
open CannasHarness.Chapter28FiniteVertexConeBase
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Literal actual radial tangent directions: a POSITIVE real time
really lands in the ORIGINAL convex set,not merely its closure. -/
def actualRadialDirections (P : Set V) (p : V) : Set V :=
  {u | ∃t : ℝ,0<t ∧ p+t•u∈P}

theorem actualRadialDirections_add (P : Set V) (hP : Convex ℝ P) (p : V)
    (u v : V) (hu : u∈actualRadialDirections P p) (hv : v∈actualRadialDirections P p) :
    u+v∈actualRadialDirections P p := by
  obtain ⟨t,ht,huP⟩ := hu
  obtain ⟨s,hs,hvP⟩ := hv
  have hts : 0<t+s := add_pos ht hs
  refine ⟨t*s/(t+s),by positivity,?_⟩
  have hab : s/(t+s)+t/(t+s)=1 := by field_simp;ring
  have h := hP huP hvP (div_nonneg hs.le hts.le) (div_nonneg ht.le hts.le) hab
  have he : (s/(t+s))•(p+t•u)+(t/(t+s))•(p+s•v)=
      p+(t*s/(t+s))•(u+v) := by
    linear_combination (norm := module) hab • p
  exact he ▸ h

theorem actualRadialDirections_smul (P : Set V) (p : V) (hp : p∈P)
    (c : ℝ) (hc : 0≤c) (u : V) (hu : u∈actualRadialDirections P p) :
    c•u∈actualRadialDirections P p := by
  rcases hc.eq_or_lt with he|hc
  · subst c
    exact ⟨1,by norm_num,by simpa using hp⟩
  · obtain ⟨t,ht,huP⟩ := hu
    refine ⟨t/c,div_pos ht hc,?_⟩
    simpa only [smul_smul,div_mul_cancel₀ _ hc.ne'] using huP

/-- ACTUAL radial cone on the unchanged set. Its zero/addition/scalar
axioms are proved from genuine convexity and p membership. -/
def actualConvexRadialCone (P : Set V) (hP : Convex ℝ P) (p : V) (hp : p∈P) :
    PointedCone ℝ V where
  carrier := actualRadialDirections P p
  zero_mem' := ⟨1,by norm_num,by simpa using hp⟩
  add_mem' hu hv := actualRadialDirections_add P hP p _ _ hu hv
  smul_mem' c u hu := actualRadialDirections_smul P p hp c.val c.property u hu

variable (vertices : Set V) (p : V) (A : ActualFiniteVertexSupport vertices p)
local notation "B" => actualFiniteVertexConeBase vertices p A

/-- Native nonnegative cone hull of the actual normalized finite-V
directions;NOT a cone given by assumed edge or halfspace data. -/
def actualFiniteVertexDirectionCone : PointedCone ℝ V :=
  PointedCone.hull ℝ (actualNormalizeVertexDirection vertices p A '' (vertices\{p}))
local notation "C" => actualFiniteVertexDirectionCone vertices p A

theorem actualFiniteVertexDirectionCone_vertex (v : V) (hv : v∈vertices) : v-p∈C := by
  by_cases he : v=p
  · subst v
    simpa only [sub_self] using (C).zero_mem
  · have hPos := actualFiniteVertexSupport_positive vertices p A v ⟨hv,he⟩
    have hn : actualNormalizeVertexDirection vertices p A v∈C :=
      PointedCone.subset_hull ⟨v,⟨hv,he⟩,rfl⟩
    have h := PointedCone.smul_mem C hPos.le hn
    simpa only [actualNormalizeVertexDirection,smul_smul,mul_inv_cancel₀ hPos.ne',one_smul] using h

/-- Every ACTUAL original convex-hull point has its full displacement
in the constructed cone. No tangent-cone representation is input. -/
theorem actualFiniteVertexDirectionCone_mem (x : V) (hx : x∈convexHull ℝ vertices) : x-p∈C := by
  have hConv : Convex ℝ {x : V | x-p∈C} := by
    intro x hx y hy a b ha hb hab
    have h := (C).convex hx hy ha hb hab
    have he : a•(x-p)+b•(y-p)=a•x+b•y-p := by
      calc
        _ = a•x+b•y-(a+b)•p := by module
        _ = a•x+b•y-p := by rw [hab,one_smul]
    change a•x+b•y-p∈C
    exact he ▸ h
  exact convexHull_min (fun v hv↦actualFiniteVertexDirectionCone_vertex vertices p A v hv) hConv hx

/-- ACTUAL normalization of every nonvertex original point belongs
to the compact base. Finite conical weights are constructed from the
native cone hull,then genuinely normalized into a convex combination. -/
theorem actualFiniteVertexDirectionCone_normalize (x : V) (hx : x∈convexHull ℝ vertices)
    (hxp : x≠p) :
    0<A.height (x-p) ∧ actualNormalizeVertexDirection vertices p A x∈B := by
  classical
  obtain ⟨w,hwSupport,hwPos,hwSum⟩ := PointedCone.mem_hull_set.mp
    (actualFiniteVertexDirectionCone_mem vertices p A x hx)
  have hHeight (u : V) (hu : u∈w.support) : A.height u=1 := by
    obtain ⟨v,hv,rfl⟩ := hwSupport hu
    exact actualNormalizeVertexDirection_height vertices p A v hv
  let total : ℝ := ∑u∈w.support,w u
  have hTotalNonneg : 0≤total := Finset.sum_nonneg (fun u _↦hwPos u)
  have hSum : ∑u∈w.support,w u•u=x-p := hwSum
  have hTotalNe : total≠0 := by
    intro h0
    have hc : ∀u∈w.support,w u=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _↦hwPos u)).mp h0
    have hs : (∑u∈w.support,w u•u)=0 := Finset.sum_eq_zero (fun u hu↦by rw [hc u hu,zero_smul])
    exact hxp (sub_eq_zero.mp (hSum.symm.trans hs))
  have hTotal : 0<total := lt_of_le_of_ne hTotalNonneg (Ne.symm hTotalNe)
  have hLevel : A.height (x-p)=total := by
    rw [←hSum,map_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [map_smul,hHeight u hu,smul_eq_mul,mul_one]
  refine ⟨hLevel ▸ hTotal,?_⟩
  have hn : actualNormalizeVertexDirection vertices p A x∈convexHull ℝ (w.support : Set V) := by
    apply Finset.mem_convexHull'.mpr
    refine ⟨(fun u↦w u/total),(fun u _↦div_nonneg (hwPos u) hTotal.le),?_,?_⟩
    · simp_rw [div_eq_mul_inv]
      rw [←Finset.sum_mul]
      exact mul_inv_cancel₀ hTotalNe
    · calc
        (∑u∈w.support,(w u/total)•u)=total⁻¹•(∑u∈w.support,w u•u) := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro u _
          rw [smul_smul]
          congr 1
          ring
        _ = actualNormalizeVertexDirection vertices p A x := by
          rw [hSum,←hLevel]
          rfl
  exact convexHull_mono hwSupport hn

/-- The normalized cone is made of GENUINE radial directions in the
original convex hull,not just formal limits of directions. -/
theorem actualFiniteVertexDirectionCone_le_radial
    (hp : p∈convexHull ℝ vertices) :
    C≤actualConvexRadialCone (convexHull ℝ vertices) (convex_convexHull ℝ vertices) p hp := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,rfl⟩
  have ht := actualFiniteVertexSupport_positive vertices p A v hv
  refine ⟨A.height (v-p),ht,?_⟩
  change p+A.height (v-p)•((A.height (v-p))⁻¹•(v-p))∈convexHull ℝ vertices
  rw [smul_smul,mul_inv_cancel₀ ht.ne',one_smul,add_sub_cancel]
  exact subset_convexHull ℝ vertices hv.1

/-- Exact native cone EQUALITY with actual positive-time displacements
of the original finite-V polytope. No closed tangent-cone hypothesis. -/
theorem actualFiniteVertexDirectionCone_eq_radial
    (hp : p∈convexHull ℝ vertices) :
    C=actualConvexRadialCone (convexHull ℝ vertices) (convex_convexHull ℝ vertices) p hp := by
  apply le_antisymm (actualFiniteVertexDirectionCone_le_radial vertices p A hp)
  rintro u ⟨t,ht,hu⟩
  have h := actualFiniteVertexDirectionCone_mem vertices p A (p+t•u) hu
  have h' : t•u∈C := by simpa only [add_sub_cancel_left] using h
  have h'' := PointedCone.smul_mem C (inv_pos.mpr ht).le h'
  simpa only [smul_smul,inv_mul_cancel₀ ht.ne',one_smul] using h''

/-- Every point of the ACTUAL compact base is genuinely realizable
at positive time in the ORIGINAL polytope. -/
theorem actualFiniteVertexConeBase_radial (hp : p∈convexHull ℝ vertices)
    (b : V) (hb : b∈B) : ∃t : ℝ,0<t ∧ p+t•b∈convexHull ℝ vertices := by
  have hc : b∈C := convexHull_min PointedCone.subset_hull (C).convex hb
  exact actualFiniteVertexDirectionCone_le_radial vertices p A hp hc

end CannasHarness.Chapter28FiniteVertexRadialCone
