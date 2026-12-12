import CannasHarness.Chapter27ActualCPBookMomentSimplex

/-! The actual phase stabilizers of the original projective action,
using scalar equality of genuine nonzero homogeneous rays. Their
support is read from the proven original moment weights. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 4100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold BigOperators ContDiff
namespace CannasHarness.Smooth.Ch27CPBookPolytope
open Ch21HW16 Ch26HW20Hopf Ch26HW20NativeCP
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

variable (n : ℕ)
local notation "N" => Fin (n+1)
local notation "E" => EuclideanSpace ℂ N
local notation "P" => HW20NativeCP n
local notation "T" => (Fin n → Circle)
local notation "V" => (Fin n → ℝ)

/-- A nonzero original homogeneous vector has a nonzero coordinate. -/
theorem cpBookRay_nonempty_support (z : E) (hz : z ≠ 0) : ∃ i : N,z i ≠ 0 := by
  by_contra! h
  apply hz
  apply WithLp.ofLp_injective
  exact funext h

/-- Genuine fixedness of the ray is exactly equality of all phases on
its nonzero homogeneous coordinates, including the unit phase at zero. -/
theorem cpBookPhaseAction_fixes_ray_iff (g : T) (z : E) (hz : z ≠ 0) :
    (cpBookPhaseAction n).action g (hw20CPProjection n z) = hw20CPProjection n z ↔
      ∀ i j : N,z i ≠ 0 → z j ≠ 0 → cpBookPhaseEmbedding n g i = cpBookPhaseEmbedding n g j := by
  let q := cpBookPhaseEmbedding n g
  change (hw20OriginalCPTorusAction n).action q (hw20CPProjection n z) = hw20CPProjection n z ↔ _
  have hq : hw20TorusDiagonalLinear q z ≠ 0 := (hw20TorusLinearLift n).nonzero q z hz
  rw [hw20OriginalCPTorusAction_on_ray _ z hz,
    hw20CPProjection_eq_iff_scale _ _ hq hz]
  constructor
  · rintro ⟨a,_ha,he⟩ i j hi hj
    have h (k : N) (hk : z k ≠ 0) : a = (q k : ℂ) := by
      have hh := congrArg (fun v : E => v k) he
      change a * z k = hw20TorusDiagonalLinear q z k at hh
      rw [hw20TorusDiagonalLinear_apply] at hh
      exact mul_right_cancel₀ hk hh
    exact Subtype.ext ((h i hi).symm.trans (h j hj))
  · intro h
    obtain ⟨i,hi⟩ := cpBookRay_nonempty_support n z hz
    refine ⟨(q i : ℂ),(q i).coe_ne_zero,?_⟩
    apply WithLp.ofLp_injective
    funext j
    change (q i : ℂ) * z j = hw20TorusDiagonalLinear q z j
    rw [hw20TorusDiagonalLinear_apply]
    by_cases hj : z j = 0
    · rw [hj,mul_zero,mul_zero]
    · exact congrArg (fun a : Circle => (a : ℂ) * z j) (h i j hi hj)

/-- Every original homogeneous coordinate contributes its actual
normalized squared modulus, including the residual coordinate zero. -/
theorem cpBookMomentWeights_on_ray (z : E) (hz : z ≠ 0) (i : N) :
    cpBookMomentWeights n (cpBookMomentCoordinates n (hw20CPProjection n z)) i =
      Complex.normSq (z i) / bookSquareNorm z := by
  have hZ : 0 < bookSquareNorm z := pow_pos (norm_pos_iff.mpr hz) _
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [cpBookMomentWeights,Fin.cons_zero,cpBookMomentSum_formula n z hz]
    have hN : bookSquareNorm z =
        Complex.normSq (z 0) + ∑ j : Fin n, Complex.normSq (z j.succ) := by
      rw [bookSquareNorm_eq_coordinate_normSq,Fin.sum_univ_succ]
    field_simp [hZ.ne']
    linarith only [hN]
  · rw [cpBookMomentWeights,Fin.cons_succ,cpBookMomentCoordinates_formula n z hz]
    ring

/-- The actual stabilizer subgroup, not just the dimension
of an infinitesimal stabilizer. -/
def cpBookPhaseStabilizer (p : P) : Subgroup T where
  carrier := {g | (cpBookPhaseAction n).action g p = p}
  one_mem' := (cpBookPhaseAction n).one p
  mul_mem' := by
    intro a b ha hb
    change (cpBookPhaseAction n).action (a*b) p = p
    rw [(cpBookPhaseAction n).mul,show (cpBookPhaseAction n).action b p = p from hb,ha]
  inv_mem' := by
    intro a ha
    have h := (cpBookPhaseAction n).mul a⁻¹ a p
    rw [inv_mul_cancel,(cpBookPhaseAction n).one,show (cpBookPhaseAction n).action a p = p from ha] at h
    exact h.symm

theorem cpBookPhaseStabilizer_mem_iff_momentWeights (p : P) (g : T) :
    g ∈ cpBookPhaseStabilizer n p ↔ ∀ i j : N,
      0 < cpBookMomentWeights n (cpBookMomentCoordinates n p) i →
      0 < cpBookMomentWeights n (cpBookMomentCoordinates n p) j →
      cpBookPhaseEmbedding n g i = cpBookPhaseEmbedding n g j := by
  obtain ⟨z,hz,rfl⟩ := hw20CPProjection_exists_nonzero p
  have hZ : 0 < bookSquareNorm z := pow_pos (norm_pos_iff.mpr hz) _
  have hP (i : N) : 0 < cpBookMomentWeights n (cpBookMomentCoordinates n (hw20CPProjection n z)) i ↔
      z i ≠ 0 := by
    rw [cpBookMomentWeights_on_ray n z hz i,lt_div_iff₀ hZ,zero_mul,Complex.normSq_pos]
  change (cpBookPhaseAction n).action g (hw20CPProjection n z) = hw20CPProjection n z ↔ _
  rw [cpBookPhaseAction_fixes_ray_iff n g z hz]
  simp only [hP]

theorem cpBookPhaseEmbedding_separates (i j : N) (h : i ≠ j) :
    ∃ g : T, cpBookPhaseEmbedding n g i ≠ cpBookPhaseEmbedding n g j := by
  let a := Circle.exp Real.pi
  have ha : a ≠ 1 := Circle.exp_pi_ne_one
  by_cases hi : i = 0
  · subst i
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm h)
    refine ⟨fun _ => a,?_⟩
    rw [cpBookPhaseEmbedding_zero,cpBookPhaseEmbedding_succ]
    exact ha.symm
  · obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    by_cases hj : j = 0
    · subst j
      refine ⟨fun _ => a,?_⟩
      rw [cpBookPhaseEmbedding_succ,cpBookPhaseEmbedding_zero]
      exact ha
    · obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
      have hij : j ≠ i := fun hh => h (congrArg Fin.succ hh.symm)
      refine ⟨Pi.mulSingle i a,?_⟩
      rw [cpBookPhaseEmbedding_succ,cpBookPhaseEmbedding_succ,Pi.mulSingle_eq_same,
        Pi.mulSingle_eq_of_ne hij]
      exact ha

/-- The original homogeneous coordinate axes and their actual rays. -/
def cpBookAxisVector (i : N) : E := WithLp.toLp 2 (fun j : N => if j = i then (1:ℂ) else 0)
def cpBookAxisRay (i : N) : P := hw20CPProjection n (cpBookAxisVector n i)

theorem cpBookAxisVector_apply (i j : N) :
    cpBookAxisVector n i j = (if j = i then (1:ℂ) else 0) := rfl

theorem cpBookAxisVector_ne_zero (i : N) : cpBookAxisVector n i ≠ 0 := by
  intro h
  have he := congrArg (fun z : E => z i) h
  change cpBookAxisVector n i i = 0 at he
  simp [cpBookAxisVector_apply] at he

theorem cpBookAxisVector_normSq (i : N) : bookSquareNorm (cpBookAxisVector n i) = 1 := by
  rw [bookSquareNorm_eq_coordinate_normSq]
  have h (j : N) : Complex.normSq (cpBookAxisVector n i j) = (if j = i then (1:ℝ) else 0) := by
    by_cases he : j = i <;> simp [cpBookAxisVector_apply,he]
  simp [h]

theorem cpBookAxisRay_coordinates (i : N) :
    cpBookMomentCoordinates n (cpBookAxisRay n i) = cpBookSimplexVertex n i := by
  funext j
  rw [cpBookAxisRay,cpBookMomentCoordinates_formula n _ (cpBookAxisVector_ne_zero n i),
    cpBookAxisVector_normSq,div_one,cpBookAxisVector_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [cpBookSimplexVertex,Fin.succ_ne_zero]
  · by_cases h : j = k <;> simp [cpBookSimplexVertex,h]

/-- The actual full-torus fixed points are exactly the coordinate rays. -/
theorem cpBookPhaseAction_fullFixed_iff_axis (p : P) :
    (∀ g : T,(cpBookPhaseAction n).action g p = p) ↔ p ∈ Set.range (cpBookAxisRay n) := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := hw20CPProjection_exists_nonzero p
    obtain ⟨i,hi⟩ := cpBookRay_nonempty_support n z hz
    have hs (j : N) (hj : j ≠ i) : z j = 0 := by
      by_contra hzj
      obtain ⟨g,hg⟩ := cpBookPhaseEmbedding_separates n j i hj
      exact hg ((cpBookPhaseAction_fixes_ray_iff n g z hz).mp (h g) j i hzj hi)
    refine ⟨i,?_⟩
    change hw20CPProjection n (cpBookAxisVector n i) = hw20CPProjection n z
    symm
    apply (hw20CPProjection_eq_iff_scale _ _ hz (cpBookAxisVector_ne_zero n i)).mpr
    refine ⟨z i,hi,?_⟩
    apply WithLp.ofLp_injective
    funext j
    change z i * cpBookAxisVector n i j = z j
    by_cases hj : j = i
    · subst j
      simp [cpBookAxisVector_apply]
    · simp [cpBookAxisVector_apply,hj,hs j hj]
  · rintro ⟨i,rfl⟩ g
    change (cpBookPhaseAction n).action g (hw20CPProjection n (cpBookAxisVector n i)) =
      hw20CPProjection n (cpBookAxisVector n i)
    apply (cpBookPhaseAction_fixes_ray_iff n g _ (cpBookAxisVector_ne_zero n i)).mpr
    intro j k hj hk
    have hj' : j = i := by
      by_contra hn
      exact hj (by simp [cpBookAxisVector_apply,hn])
    have hk' : k = i := by
      by_contra hn
      exact hk (by simp [cpBookAxisVector_apply,hn])
    rw [hj',hk']

#print axioms cpBookPhaseAction_fixes_ray_iff
#print axioms cpBookMomentWeights_on_ray
#print axioms cpBookPhaseStabilizer_mem_iff_momentWeights
#print axioms cpBookAxisRay_coordinates
#print axioms cpBookPhaseAction_fullFixed_iff_axis
end CannasHarness.Smooth.Ch27CPBookPolytope
