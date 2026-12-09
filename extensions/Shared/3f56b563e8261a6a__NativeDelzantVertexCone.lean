import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
The finite vertex-cone normalization toward existence in Cannas da Silva
Theorem 28.2. No finite halfspace or pre-enumerated facet presentation is
assumed in this step. The finite convex-hull model is the book's.
-/
set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section
open Set ContinuousLinearMap
open scoped BigOperators

namespace NativeDelzantVertexCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The genuine positive cone of rays of a section, including its vertex. -/
def positiveCone (H : Set E) : Set E :=
  {x | x = 0 ∨ ∃ t : ℝ, 0 < t ∧ ∃ z ∈ H, x = t • z}

private theorem positiveCone_smul {H : Set E} {x : E} (hx : x ∈ positiveCone H)
    (a : ℝ) (ha : 0 ≤ a) : a • x ∈ positiveCone H := by
  by_cases ha0 : a = 0
  · exact Or.inl (by simp [ha0])
  · rcases hx with hx | ⟨t,ht,z,hz,rfl⟩
    · exact Or.inl (by simp [hx])
    · exact Or.inr ⟨a*t,mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) ht,z,hz,smul_smul _ _ _⟩

/-- Positive scaling of a convex section, and the cone vertex, form a
convex set. No assumption that the section avoids zero is needed. -/
theorem convex_positiveCone {H : Set E} (hH : Convex ℝ H) : Convex ℝ (positiveCone H) := by
  intro x hx y hy a b ha hb _
  rcases hx with hx | ⟨s,hs,u,hu,rfl⟩
  · simpa [hx] using positiveCone_smul hy b hb
  rcases hy with hy | ⟨t,ht,v,hv,rfl⟩
  · simpa [hy] using positiveCone_smul
      (show s • u ∈ positiveCone H from Or.inr ⟨s,hs,u,hu,rfl⟩) a ha
  let c := a*s + b*t
  have hA := mul_nonneg ha hs.le
  have hB := mul_nonneg hb ht.le
  by_cases hc0 : c = 0
  · have hsum : a*s + b*t = 0 := hc0
    have h1 : a*s = 0 := le_antisymm (by linarith) hA
    have h2 : b*t = 0 := le_antisymm (by linarith) hB
    exact Or.inl (by simp only [smul_smul,h1,h2,zero_smul,zero_add])
  · have hc : 0 < c := lt_of_le_of_ne (add_nonneg hA hB) (Ne.symm hc0)
    have hsum : (a*s)/c + (b*t)/c = 1 := by
      rw [← add_div]
      exact div_self hc.ne'
    refine Or.inr ⟨c,hc,(a*s/c) • u + (b*t/c) • v,
      hH hu hv (div_nonneg hA hc.le) (div_nonneg hB hc.le) hsum,?_⟩
    have h1 : c*(a*s/c) = a*s := by rw [mul_comm c,div_mul_cancel₀ _ hc.ne']
    have h2 : c*(b*t/c) = b*t := by rw [mul_comm c,div_mul_cancel₀ _ hc.ne']
    simp only [smul_add,smul_smul,h1,h2]

/-- A continuous linear height strictly exposes every genuine vertex of
a finite convex hull, by separating the vertex from the other generators. -/
theorem exists_vertexHeight {s : Set E} (hs : s.Finite)
    (p : E) (hp : p ∈ (convexHull ℝ s).extremePoints ℝ) :
    ∃ L : E →L[ℝ] ℝ, ∀ z ∈ s \ {p}, 0 < L (z-p) := by
  have hn : p ∉ convexHull ℝ ((convexHull ℝ s) \ {p}) :=
    ((convex_convexHull ℝ s).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hp).2
  have hsub : s \ {p} ⊆ (convexHull ℝ s) \ {p} := by
    intro z hz
    exact ⟨subset_convexHull ℝ s hz.1,hz.2⟩
  have hn' : p ∉ convexHull ℝ (s \ {p}) :=
    fun h ↦ hn (convexHull_mono hsub h)
  obtain ⟨L,c,hpc,hc⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (s \ {p})) ((hs.sdiff (t := {p})).isCompact_convexHull ℝ).isClosed hn'
  refine ⟨L,fun z hz ↦ ?_⟩
  rw [map_sub]
  exact sub_pos.mpr (hpc.trans (hc z (subset_convexHull ℝ _ hz)))

/-- Normalize the nonzero vertex rays into the height-one section. -/
def normalizedSection (s : Set E) (p : E) (L : E →L[ℝ] ℝ) : Set E :=
  convexHull ℝ ((fun z : E ↦ (L (z-p))⁻¹ • (z-p)) '' (s \ {p}))

theorem height_one_on_section (s : Set E) (p : E) (L : E →L[ℝ] ℝ)
    (hL : ∀ z ∈ s \ {p}, 0 < L (z-p)) :
    ∀ w ∈ normalizedSection s p L, L w = 1 := by
  have hc : Convex ℝ {w : E | L w = 1} :=
    (convex_singleton (1 : ℝ)).linear_preimage L.toLinearMap
  apply convexHull_min _ hc
  rintro w ⟨z,hz,rfl⟩
  change L ((L (z-p))⁻¹ • (z-p)) = 1
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (hL z hz).ne']

/-- The positive rays of the normalized finite section contain the
translation of the entire convex hull, not just its named generators. -/
theorem sub_mem_positiveCone_normalized (s : Set E) (p : E) (L : E →L[ℝ] ℝ)
    (hL : ∀ z ∈ s \ {p}, 0 < L (z-p)) :
    ∀ q ∈ convexHull ℝ s, q-p ∈ positiveCone (normalizedSection s p L) := by
  classical
  let K := positiveCone (normalizedSection s p L)
  have hK : Convex ℝ K := convex_positiveCone (convex_convexHull _ _)
  have hc : Convex ℝ {x : E | x-p ∈ K} := by
    intro x hx y hy a b ha hb hab
    change a • x + b • y - p ∈ K
    have he : a • x + b • y - p = a • (x-p) + b • (y-p) := by
      rw [smul_sub,smul_sub]
      calc
        _ = (a • x + b • y) - (a • p + b • p) := by rw [← add_smul,hab,one_smul]
        _ = _ := by abel
    rw [he]
    exact hK hx hy ha hb hab
  apply convexHull_min _ hc
  intro q hq
  change q-p ∈ K
  by_cases h : q = p
  · exact Or.inl (by simp [h])
  · have hq' : q ∈ s \ {p} := ⟨hq,h⟩
    refine Or.inr ⟨L (q-p),hL q hq',(L (q-p))⁻¹ • (q-p),
      subset_convexHull ℝ _ ⟨q,hq',rfl⟩,?_⟩
    rw [smul_smul,mul_inv_cancel₀ (hL q hq').ne',one_smul]

/-- Every nonzero direction in the actual finite polytope has positive
height and its normalized ray lies in the finite height-one section. -/
theorem normalize_nonzero_vertex_direction (s : Set E) (p : E) (L : E →L[ℝ] ℝ)
    (hL : ∀ z ∈ s \ {p}, 0 < L (z-p))
    (q : E) (hq : q ∈ convexHull ℝ s) (hqp : q ≠ p) :
    0 < L (q-p) ∧ (L (q-p))⁻¹ • (q-p) ∈ normalizedSection s p L := by
  have h := sub_mem_positiveCone_normalized s p L hL q hq
  rcases h with h | ⟨r,hr,z,hz,he⟩
  · exact (hqp (sub_eq_zero.mp h)).elim
  · rw [he,map_smul,smul_eq_mul,height_one_on_section s p L hL z hz,mul_one]
    refine ⟨hr,?_⟩
    simpa [smul_smul,hr.ne'] using hz

/-- For a finite generating set no closure is needed when recovering the
height-one section by its actual extreme points. -/
theorem normalizedSection_eq_convexHull_extremePoints {s : Set E} (hs : s.Finite)
    (p : E) (L : E →L[ℝ] ℝ) :
    convexHull ℝ ((normalizedSection s p L).extremePoints ℝ) =
      normalizedSection s p L := by
  let T := (fun z : E ↦ (L (z-p))⁻¹ • (z-p)) '' (s \ {p})
  have hf : T.Finite := (hs.sdiff (t := {p})).image _
  have he : ((convexHull ℝ T).extremePoints ℝ).Finite :=
    hf.subset extremePoints_convexHull_subset
  have h := closure_convexHull_extremePoints
    (hf.isCompact_convexHull ℝ) (convex_convexHull ℝ T)
  rw [(he.isCompact_convexHull ℝ).isClosed.closure_eq] at h
  exact h

end NativeDelzantVertexCone
