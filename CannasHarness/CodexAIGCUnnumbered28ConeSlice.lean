import CannasHarness.CodexAIGCUnnumbered28ActiveCone
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact

/-!
# Cannas §28.1–28.3: a compact slice of the actual active cone

At a vertex the negative sum of the active facet rows is strictly positive
on nonzero feasible directions. Normalizing this function to one produces
a compact slice. This is an intermediate result: identifying its extreme
points with the actual edges, and generating the cone from them, remain
separate steps.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology
open Set

namespace CannasHarness.Delzant

variable {d n : ℕ}

/-- The finite set of active inequality indices in the given half-space presentation. -/
def ch28ActiveRows (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (p : Fin n → ℝ) :
    Finset (Fin d) := by
  classical
  exact Finset.univ.filter (fun i ↦ dualProjection v p i = bounds i)

@[simp] theorem ch28Mem_activeRows (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p : Fin n → ℝ) (i : Fin d) :
    i ∈ ch28ActiveRows v bounds p ↔ dualProjection v p i = bounds i := by
  classical
  simp [ch28ActiveRows]

/-- A linear positive functional on the pointed cone; the formula uses
the actual facet rows rather than an assumed separating functional. -/
def ch28ActiveHeight (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p u : Fin n → ℝ) : ℝ :=
  -(∑ i ∈ ch28ActiveRows v bounds p, dualProjection v u i)

private theorem ch28DualProjection_continuous (v : Fin d → Fin n → ℤ) (i : Fin d) :
    Continuous (fun u : Fin n → ℝ ↦ dualProjection v u i) := by
  unfold dualProjection
  fun_prop

theorem ch28ActiveDirectionCone_isClosed (v : Fin d → Fin n → ℤ)
    (bounds : Fin d → ℝ) (p : Fin n → ℝ) :
    IsClosed (ch28ActiveDirectionCone v bounds p) := by
  have hEq : ch28ActiveDirectionCone v bounds p =
      ⋂ i : Fin d, ⋂ (_h : dualProjection v p i = bounds i),
        {u : Fin n → ℝ | dualProjection v u i ≤ 0} := by
    ext u
    simp [ch28ActiveDirectionCone]
  rw [hEq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_le (ch28DualProjection_continuous v i) continuous_const

theorem ch28ActiveHeight_continuous (v : Fin d → Fin n → ℤ)
    (bounds : Fin d → ℝ) (p : Fin n → ℝ) :
    Continuous (ch28ActiveHeight v bounds p) := by
  change Continuous (fun u : Fin n → ℝ ↦
    -(∑ i ∈ ch28ActiveRows v bounds p, dualProjection v u i))
  exact (continuous_finset_sum _ (fun i _ ↦ ch28DualProjection_continuous v i)).neg

private theorem ch28DualProjection_smul' (v : Fin d → Fin n → ℤ)
    (c : ℝ) (u : Fin n → ℝ) (i : Fin d) :
    dualProjection v (c • u) i = c * dualProjection v u i := by
  simp only [dualProjection, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem ch28ActiveDirectionCone_smul (v : Fin d → Fin n → ℤ)
    (bounds : Fin d → ℝ) (p u : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hu : u ∈ ch28ActiveDirectionCone v bounds p) :
    c • u ∈ ch28ActiveDirectionCone v bounds p := by
  intro i hi
  rw [ch28DualProjection_smul']
  exact mul_nonpos_of_nonneg_of_nonpos hc (hu i hi)

theorem ch28ActiveHeight_smul (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p u : Fin n → ℝ) (c : ℝ) :
    ch28ActiveHeight v bounds p (c • u) = c * ch28ActiveHeight v bounds p u := by
  simp only [ch28ActiveHeight, ch28DualProjection_smul', mul_neg, Finset.mul_sum]

/-- Strict positivity off the origin uses the proven pointedness at an
actual extreme point. If the sum is zero, all active rows vanish and the
opposite direction also lies in the cone. -/
theorem ch28ActiveHeight_pos_of_mem (v : Fin d → Fin n → ℤ)
    (bounds : Fin d → ℝ) (p u : Fin n → ℝ)
    (hp : p ∈ (halfspacePolytope v bounds).extremePoints ℝ)
    (hu : u ∈ ch28ActiveDirectionCone v bounds p) (hne : u ≠ 0) :
    0 < ch28ActiveHeight v bounds p u := by
  have hle (i : Fin d) (hi : i ∈ ch28ActiveRows v bounds p) :
      dualProjection v u i ≤ 0 := hu i ((ch28Mem_activeRows v bounds p i).mp hi)
  have hs : (∑ i ∈ ch28ActiveRows v bounds p, dualProjection v u i) ≤ 0 :=
    Finset.sum_nonpos hle
  by_contra! h
  change -(∑ i ∈ ch28ActiveRows v bounds p, dualProjection v u i) ≤ 0 at h
  have h0 : (∑ i ∈ ch28ActiveRows v bounds p, dualProjection v u i) = 0 := by linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp h0
  have hneg : -u ∈ ch28ActiveDirectionCone v bounds p := by
    intro i hi
    have hi' := hz i ((ch28Mem_activeRows v bounds p i).mpr hi)
    have he : (-u : Fin n → ℝ) = (-1 : ℝ) • u := by simp
    rw [he, ch28DualProjection_smul', hi', mul_zero]
  exact hne (ch28ActiveDirectionCone_pointed v bounds p u hp hu hneg)

/-- Every nonzero direction can be uniquely rescaled to this cross-section.
The proof of compactness below suffices for the later Krein–Milman step. -/
def ch28ActiveHeightSlice (v : Fin d → Fin n → ℤ)
    (bounds : Fin d → ℝ) (p : Fin n → ℝ) : Set (Fin n → ℝ) :=
  ch28ActiveDirectionCone v bounds p ∩ {u | ch28ActiveHeight v bounds p u = 1}

private theorem ch28DualProjection_add' (v : Fin d → Fin n → ℤ)
    (u w : Fin n → ℝ) (i : Fin d) :
    dualProjection v (u + w) i = dualProjection v u i + dualProjection v w i := by
  simp only [dualProjection, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem ch28ActiveHeight_add (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (p u w : Fin n → ℝ) :
    ch28ActiveHeight v bounds p (u + w) =
      ch28ActiveHeight v bounds p u + ch28ActiveHeight v bounds p w := by
  simp only [ch28ActiveHeight, ch28DualProjection_add', Finset.sum_add_distrib, neg_add_rev]
  ac_rfl

theorem ch28ActiveHeightSlice_convex (v : Fin d → Fin n → ℤ)
    (bounds : Fin d → ℝ) (p : Fin n → ℝ) :
    Convex ℝ (ch28ActiveHeightSlice v bounds p) := by
  intro u hu w hw a b ha hb hab
  have hcu := ch28ActiveDirectionCone_smul v bounds p u a ha hu.1
  have hcw := ch28ActiveDirectionCone_smul v bounds p w b hb hw.1
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [ch28DualProjection_add']
    exact add_nonpos (hcu i hi) (hcw i hi)
  · change ch28ActiveHeight v bounds p (a • u + b • w) = 1
    have hu1 : ch28ActiveHeight v bounds p u = 1 := hu.2
    have hw1 : ch28ActiveHeight v bounds p w = 1 := hw.2
    rw [ch28ActiveHeight_add, ch28ActiveHeight_smul, ch28ActiveHeight_smul,
      hu1, hw1, mul_one, mul_one, hab]

/-- The unit-height slice is compact. On the unit sphere in the active
cone, height has a positive minimum, giving a uniform bound on the slice. -/
theorem ch28ActiveHeightSlice_isCompact (v : Fin d → Fin n → ℤ)
    (bounds : Fin d → ℝ) (p : Fin n → ℝ)
    (hp : p ∈ (halfspacePolytope v bounds).extremePoints ℝ) :
    IsCompact (ch28ActiveHeightSlice v bounds p) := by
  let C := ch28ActiveDirectionCone v bounds p
  let S := ch28ActiveHeightSlice v bounds p
  let ell := ch28ActiveHeight v bounds p
  have hCc : IsClosed C := ch28ActiveDirectionCone_isClosed v bounds p
  have hEll : Continuous ell := ch28ActiveHeight_continuous v bounds p
  have hSc : IsClosed S := hCc.inter (isClosed_eq hEll continuous_const)
  change IsCompact S
  by_cases hS : S.Nonempty
  · let K := Metric.sphere (0 : Fin n → ℝ) 1 ∩ C
    have hKc : IsCompact K := (isCompact_sphere _ _).inter_right hCc
    have normalized (u : Fin n → ℝ) (hu : u ∈ S) :
        0 < ‖u‖ ∧ (‖u‖⁻¹ • u) ∈ K := by
      have hut : ell u = 1 := hu.2
      have hne : u ≠ 0 := by
        intro H
        rw [H] at hut
        have he : ell 0 = 0 := by simp [ell, ch28ActiveHeight, dualProjection]
        linarith
      have hn := norm_pos_iff.mpr hne
      refine ⟨hn, ?_, ch28ActiveDirectionCone_smul v bounds p u ‖u‖⁻¹ (inv_nonneg.mpr hn.le) hu.1⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le),
        inv_mul_cancel₀ hn.ne']
    obtain ⟨u₀, hu₀⟩ := hS
    have hK : K.Nonempty := ⟨_, (normalized u₀ hu₀).2⟩
    obtain ⟨x,hx,hxmin⟩ := hKc.exists_isMinOn hK hEll.continuousOn
    have hx_ne : x ≠ 0 := by
      have he := mem_sphere_zero_iff_norm.mp hx.1
      intro H
      rw [H, norm_zero] at he
      norm_num at he
    have hxp : 0 < ell x := ch28ActiveHeight_pos_of_mem v bounds p x hp hx.2 hx_ne
    apply (isCompact_closedBall (0 : Fin n → ℝ) (ell x)⁻¹).of_isClosed_subset hSc
    intro u hu
    obtain ⟨hn, hk⟩ := normalized u hu
    have hbound := hxmin hk
    have hu1 : ell u = 1 := hu.2
    change ell x ≤ ch28ActiveHeight v bounds p (‖u‖⁻¹ • u) at hbound
    rw [ch28ActiveHeight_smul, show ch28ActiveHeight v bounds p u = 1 from hu1, mul_one] at hbound
    exact mem_closedBall_zero_iff.mpr ((le_inv_comm₀ hxp hn).mp hbound)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact isCompact_empty

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch28ActiveHeight_pos_of_mem
#print axioms CannasHarness.Delzant.ch28ActiveHeightSlice_isCompact

#print axioms CannasHarness.Delzant.ch28ActiveHeightSlice_convex
