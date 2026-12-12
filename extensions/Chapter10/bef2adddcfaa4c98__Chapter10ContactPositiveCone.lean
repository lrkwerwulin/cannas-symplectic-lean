import CannasHarness.Chapter10NativeCotangentFormBridge
import CannasHarness.CodexAIGCUnnumbered10
import Mathlib.Analysis.Convex.Basic

/-!
# The actual positive annihilator cone of a contact coorientation

Cannas §10.1 print58/PDF66:b002. A coorientation is the original
locally coherent positive ray in the genuine quotient T_pM/H_p.
Its positive annihilating covectors form a convex fibrewise cone.
Membership itself forces nonzero covectors and the exact original kernel.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch10ContactPositiveCone
open Ch10NativeCotangentFormBridge
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)

/-- Positive linear covectors annihilating the genuine distribution. -/
def positiveCone (H : ContactStructure E M) (O : ContactCoorientation H) (p : M) :
    Set (CotangentFiber E M p) :=
  {a | (∀ v ∈ H.hyperplanes p, a v = 0) ∧
    ∀ v : TangentSpace IE p, (H.hyperplanes p).mkQ v ∈ O.positive p → 0 < a v}

theorem positiveCone_convex (H : ContactStructure E M) (O : ContactCoorientation H) (p : M) :
    Convex ℝ (positiveCone H O p) := by
  intro f hf g hg a b ha hb hab
  refine ⟨?_,?_⟩
  · intro v hv
    change a*f v+b*g v=0
    rw [hf.1 v hv,hg.1 v hv]
    ring
  · intro v hv
    have hfpos := hf.2 v hv
    have hgpos := hg.2 v hv
    change 0 < a*f v+b*g v
    have hpos : 0 < a ∨ 0 < b := by
      by_contra h
      push Not at h
      linarith only [h.1,h.2,hab]
    rcases hpos with hpos | hpos
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos hfpos) (mul_nonneg hb hgpos.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hfpos.le) (mul_pos hpos hgpos)

private theorem exists_normalized_covector (a : E →L[ℝ] ℝ) (ha : a ≠ 0) :
    ∃ u : E, a u = 1 := by
  by_contra! h
  apply ha
  ext v
  change a v = 0
  by_contra hv
  exact h ((a v)⁻¹ • v) (by simp [hv])

/-- Strict positivity on the chosen normal ray and annihilation of H
force the full original nonzero-kernel condition, not a weaker inequality. -/
theorem positiveCone_nonzero_kernel (H : ContactStructure E M) (O : ContactCoorientation H)
    (p : M) {a : CotangentFiber E M p} (ha : a ∈ positiveCone H O p) :
    a ≠ 0 ∧ ∀ v : TangentSpace IE p, v ∈ H.hyperplanes p ↔ a v = 0 := by
  obtain ⟨U,hU,hp,α,hα,hpos⟩ := O.locally_positive p
  have ha0 : (show E →L[ℝ] ℝ from covectorOf α p) ≠ 0 :=
    (covectorOf_ne_zero_iff α p).mpr (hα.2 p hp).1
  obtain ⟨u,hu⟩ := exists_normalized_covector (show E →L[ℝ] ℝ from covectorOf α p) ha0
  have hu1 : Form.eval₁ α p (show TangentSpace IE p from u) = 1 :=
    (covectorOf_eval α p u).symm.trans hu
  have hclass : (H.hyperplanes p).mkQ (show TangentSpace IE p from u) ∈ O.positive p :=
    (hpos p hp u).mpr (by rw [hu1]; norm_num)
  have hau : 0 < a (show TangentSpace IE p from u) := ha.2 u hclass
  refine ⟨?_,?_⟩
  · intro hz
    have : (0 : ℝ) < 0 := by simpa only [hz,zero_apply] using hau
    exact (lt_irrefl (0 : ℝ)) this
  · intro v
    refine ⟨fun hv => ha.1 v hv,?_⟩
    intro hv
    have hw : v - (covectorOf α p v) • (show TangentSpace IE p from u) ∈ H.hyperplanes p := by
      apply ((hα.2 p hp).2 _).mpr
      rw [← covectorOf_eval,map_sub,map_smul]
      change covectorOf α p v - covectorOf α p v * covectorOf α p u = 0
      have huNative : covectorOf α p (show TangentSpace IE p from u) = 1 := hu
      exact (congrArg (fun r : ℝ => covectorOf α p v - covectorOf α p v * r) huNative).trans (by ring)
    have hwA := ha.1 _ hw
    rw [map_sub,map_smul] at hwA
    change a v - covectorOf α p v * a u = 0 at hwA
    rw [hv] at hwA
    have hz : covectorOf α p v * a u = 0 := by linarith only [hwA]
    have hz' : covectorOf α p v = 0 := (mul_eq_zero.mp hz).resolve_right (ne_of_gt hau)
    exact ((hα.2 p hp).2 v).mpr ((covectorOf_eval α p v).symm.trans hz')

/-- The covector of each locally positive original defining form is
an actual section of the positive annihilator cone. -/
theorem local_defining_mem_positiveCone (H : ContactStructure E M) (O : ContactCoorientation H)
    (U : Set M) (α : Form E M 1) (hα : IsDefiningFormOn H.hyperplanes α U)
    (hpos : ∀ p ∈ U, ∀ v : TangentSpace IE p,
      (H.hyperplanes p).mkQ v ∈ O.positive p ↔ 0 < Form.eval₁ α p v)
    {p : M} (hp : p ∈ U) : covectorOf α p ∈ positiveCone H O p := by
  refine ⟨?_,?_⟩
  · intro v hv
    exact (covectorOf_eval α p v).trans (((hα.2 p hp).2 v).mp hv)
  · intro v hv
    rw [covectorOf_eval]
    exact (hpos p hp v).mp hv

/-- A global defining covector descends to the genuine quotient line. -/
def quotientCovector (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsDefiningFormOn H.hyperplanes α univ) (p : M) :
    ContactNormalFiber H p →ₗ[ℝ] ℝ :=
  (H.hyperplanes p).liftQ (covectorOf α p).toLinearMap (by
    intro v hv
    change covectorOf α p v = 0
    exact (covectorOf_eval α p v).trans (((hα.2 p (mem_univ p)).2 v).mp hv))

/-- A genuine global defining form produces exactly the original
locally coherent ray model of quotient-line coorientation. -/
def coorientationOfGlobal (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsDefiningFormOn H.hyperplanes α univ) : ContactCoorientation H where
  positive p := {q | 0 < quotientCovector H α hα p q}
  locally_positive p := by
    refine ⟨univ,isOpen_univ,mem_univ p,α,hα,?_⟩
    intro q _ v
    change 0 < covectorOf α q v ↔ 0 < Form.eval₁ α q v
    rw [covectorOf_eval]

/-- Every global defining form of an actual contact distribution is
itself contact by the original all-local-forms contact condition. -/
theorem isContactForm_of_global_defining (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsDefiningFormOn H.hyperplanes α univ) : α.IsContactForm := by
  refine ⟨?_,?_⟩
  · intro p
    simpa only [preimage_univ,inter_univ] using hα.1 p
  · intro p
    refine ⟨(hα.2 p (mem_univ p)).1,?_⟩
    intro u hu hrad
    apply H.contact univ α isOpen_univ hα p (mem_univ p) u
      (((hα.2 p (mem_univ p)).2 u).mpr hu)
    intro v hv
    exact hrad v (((hα.2 p (mem_univ p)).2 v).mp hv)

#print axioms positiveCone_convex
#print axioms positiveCone_nonzero_kernel
#print axioms coorientationOfGlobal
end CannasHarness.Smooth.Ch10ContactPositiveCone
